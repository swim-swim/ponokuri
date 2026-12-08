// ポンおくり：スマホの画面のネット越しの道(docs/protocol.md §3〜5・§8)。
// 引き合わせのサーバー(WebSocket)で PC と知り合い、pair の鍵の HMAC でお互いを確かめてから、
// WebRTC のデータの通り道(ラベル ponokuri)でファイルをやりとりする。
// 直接つながらないとき(answer のあと 6 秒で開かない・ICE が failed)は、引き合わせのサーバーの中継の道(§8)に切り替え、
// 向きごとの鍵の AES-256-GCM のかたまりで同じ §5 のメッセージを流す(サーバーは中身を読めない)。
// 画面(DOM)には触らない。画面は web/phone.html。node のテストからも読めるよう、globalThis.PonRTC に置く。
//
//   PonRTC.sign(secret, kind, nonce, sdp) → Promise<MAC>
//   PonRTC.relayKeys(secret, nonceP, nonceC) → Promise<{p2c, c2p}>   §8 の鍵(32 バイトの Uint8Array)
//   PonRTC.seal(key, seq, kind, body) → Promise<Uint8Array>          §8 のかたまり(key は AES-GCM の CryptoKey)
//   PonRTC.open(key, seq, frame) → Promise<{kind, body}>             開けなければ reject
//   PonRTC.connect({ pair: {room, secret}, config: {signal, ice}, on: {state, outbox} }) → session
//     session.sendFile(file, onProgress(sentBytes)) → Promise<{name}>   1 件ずつ順に送る
//     session.get(id, onProgress(got, total)) → Promise<File>
//     session.sendText(text) → Promise<void>   2 万字(length)・JSON 131072 バイトまで。長すぎれば code fail(message は §6 の言葉)
//     session.close()
//   on.text({text, auto})：PC が出したテキスト(§5)
//   on.state(s)：connecting | lan | inet6 | inet4 | relay | pcOffline | failed | auth | version
//     (lan・inet6・inet4・relay は PC の info の path。relay は §8 の中継の上)
//   失敗の Error は code を持つ：closed(つながっていない・切れた)・fail(PC が断った。message は PC の日本語)・aborted・size・read
//
// room・secret・SDP・sid・鍵・nonce・中身は記録(console)に出さない。
(() => {
  "use strict";

  const CHUNK = 32768;              // §5 のかけら 1 つの上限
  const HIGH = 4 * 1024 * 1024;     // bufferedAmount がこれを超えたら止める
  const LOW = 1024 * 1024;          // bufferedAmountLowThreshold
  const MAX_JSON = 60000;           // 文字のメッセージ 1 つの上限(バイト)
  const MAX_TEXT_JSON = 131072;     // ただし text だけは 131072 バイトまで(§5)
  const MAX_TEXT = 20000;           // text の長さの上限(JS の length)
  const CONNECT_MS = 15000;         // §4 の 6：つながらないまま 15 秒で failed
  const GATHER_MS = 3000;           // §4 の 3：候補集めを待つ上限
  const PING_MS = 60000;            // §3：60 秒ごとに ping
  const MERGE_BYTES = 8 * 1024 * 1024; // 受け取り中のかけらを Blob にまとめる大きさ(JS のメモリを空ける)
  const RELAY_AFTER_MS = 6000;      // §4 の 7：answer のあと、これだけ待っても開かなければ中継へ
  const RELAY_INFO_MS = 12000;      // §8：relay を送ってから info が来るまでの上限
  const RELAY_PING_MS = 30000;      // §8：0x04 を送る間隔
  const RELAY_IDLE_MS = 75000;      // §8：これだけ何も来なければ、切れたものとする
  const RELAY_ACK = 1024 * 1024;    // §8：前の 0x03 から、これだけ受け取るたびに 0x03
  const F_TEXT = 0x01, F_CHUNK = 0x02, F_ACK = 0x03, F_PING = 0x04; // §8 のかたまりの種類

  const MSG_SIZE = "ファイルの大きさが合いません";
  const MSG_READ = "読み出せませんでした";
  const MSG_LONG = "長すぎます（2 万字まで）";

  const enc = new TextEncoder();
  const dec = new TextDecoder();

  function fromB64url(s) {
    if (typeof s !== "string" || !/^[A-Za-z0-9_-]*$/.test(s) || s.length % 4 === 1) throw new Error("PonRTC: bad base64url");
    const bin = atob(s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4));
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function toB64url(bytes) {
    let bin = "";
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
  }

  function nonce() {
    const b = new Uint8Array(16);
    crypto.getRandomValues(b);
    return toB64url(b);
  }

  function secretBytes(secret) {
    const raw = fromB64url(secret);
    if (secret.length !== 43 || raw.length !== 32) throw new Error("PonRTC: secret is not 32 bytes of base64url");
    return raw;
  }

  // MAC = base64url(HMAC-SHA256(secret の 32 バイト, "ponokuri/v1/" + kind + "\n" + 相手の nonce + "\n" + SDP))
  async function sign(secret, kind, peerNonce, sdp) {
    const raw = secretBytes(secret);
    const key = await crypto.subtle.importKey("raw", raw, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
    const mac = await crypto.subtle.sign("HMAC", key, enc.encode("ponokuri/v1/" + kind + "\n" + peerNonce + "\n" + sdp));
    return toB64url(new Uint8Array(mac));
  }

  // §8 の鍵:K = HKDF-SHA256(IKM = pair の鍵 32 バイト, salt = nonceP ‖ nonceC, info, 32 バイト)。
  // p2c は PC → スマホ(スマホが開ける)、c2p はスマホ → PC(スマホが閉じる)。
  async function relayKeys(secret, nonceP, nonceC) {
    const ikm = secretBytes(secret);
    const np = fromB64url(nonceP), nc = fromB64url(nonceC);
    if (np.length !== 16 || nc.length !== 16) throw new Error("PonRTC: nonce is not 16 bytes of base64url");
    const salt = new Uint8Array(32);
    salt.set(np);
    salt.set(nc, 16);
    const base = await crypto.subtle.importKey("raw", ikm, "HKDF", false, ["deriveBits"]);
    const derive = async (info) =>
      new Uint8Array(await crypto.subtle.deriveBits({ name: "HKDF", hash: "SHA-256", salt, info: enc.encode(info) }, base, 256));
    return { p2c: await derive("ponokuri/v1/relay p2c"), c2p: await derive("ponokuri/v1/relay c2p") };
  }

  // iv は送らない:先頭 4 バイトが 0、残り 8 バイトが向きごとの番号(big endian)。番号は Number で、2^53 を超えれば使わない
  function relayIV(seq) {
    if (!Number.isSafeInteger(seq) || seq < 0) throw new Error("PonRTC: relay counter out of range");
    const iv = new Uint8Array(12);
    const v = new DataView(iv.buffer);
    v.setUint32(4, Math.floor(seq / 4294967296));
    v.setUint32(8, seq >>> 0);
    return iv;
  }

  // かたまり = AES-256-GCM(K, iv, 種類 1 バイト ‖ 本体) の結果(暗号文 ‖ 16 バイトのタグ)。追加データなし
  async function sealFrame(key, seq, kind, body) {
    const pt = new Uint8Array(1 + body.length);
    pt[0] = kind;
    pt.set(body, 1);
    return new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv: relayIV(seq) }, key, pt));
  }

  // 開けない(タグが合わない・番号がずれた)・種類のバイトもない → reject
  async function openFrame(key, seq, frame) {
    const pt = new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: relayIV(seq) }, key, frame));
    if (!pt.length) throw new Error("PonRTC: empty relay frame");
    return { kind: pt[0], body: pt.subarray(1) };
  }

  function be64(n) {
    const b = new Uint8Array(8);
    const v = new DataView(b.buffer);
    v.setUint32(0, Math.floor(n / 4294967296));
    v.setUint32(4, n >>> 0);
    return b;
  }

  function readBe64(b) {
    const v = new DataView(b.buffer, b.byteOffset, 8);
    return v.getUint32(0) * 4294967296 + v.getUint32(4);
  }

  // 時間が一定の比べ方(長さの違いは早く分かってよい)
  function same(a, b) {
    if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) return false;
    let d = 0;
    for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i);
    return d === 0;
  }

  function err(code, message) {
    const e = new Error(message || code);
    e.code = code;
    return e;
  }

  function connect(opts) {
    const pair = opts.pair, config = opts.config, on = opts.on || {};
    const signalURL = String(config.signal).replace(/\/+$/, "") + "/v1/room/" + encodeURIComponent(pair.room) + "?role=phone";
    const iceServers = Array.isArray(config.ice) ? config.ice : [];

    let closed = false;     // close() のあと
    let state = "";
    let gen = 0;            // つなぎ直すたびに増える。古い WebSocket・PeerConnection の知らせを捨てるため
    let ws = null, welcomed = false, pingTimer = 0, deadline = 0;
    let peer = null, dc = null, ready = false;
    let nonceP = "", nonceC = "", offered = false, answered = false;
    let remoteSet = false, directTimer = 0; // answer を setRemoteDescription した・6 秒の時計(§4 の 7)
    let relay = null;       // §8 の中継の道(切り替えたあと)
    let link = null;        // §5 のメッセージを流す道(データの通り道か中継)。使えるときだけ(ready のとき)
    let infoSeen = false;   // いまの道で info が来た

    let upChain = Promise.resolve(); // sendFile を 1 件ずつ
    let upload = null;               // 送っている 1 件 {id, settle(err, name)}
    const gets = new Map();          // id → {promise, resolve, reject, onProgress}
    let incoming = null;             // 受け取り中の 1 件
    let lowWaiters = [];

    function emit(name, arg) {
      if (closed || typeof on[name] !== "function") return;
      try {
        on[name](arg);
      } catch (e) {
        setTimeout(() => { throw e; }); // 画面の不具合で、やりとりを止めない
      }
    }

    function setState(s) {
      if (state === s) return;
      state = s;
      emit("state", s);
    }

    function armDeadline() {
      clearTimeout(deadline);
      deadline = setTimeout(() => { if (!ready) giveUp("failed"); }, CONNECT_MS);
    }

    function sendSignal(obj) {
      if (ws && ws.readyState === 1) ws.send(JSON.stringify(obj));
    }

    function closeWS() {
      clearInterval(pingTimer);
      pingTimer = 0;
      if (ws) {
        ws.onopen = ws.onmessage = ws.onclose = ws.onerror = null;
        try { ws.close(); } catch (_) {}
      }
      ws = null;
      welcomed = false;
    }

    // データの通り道と PeerConnection を閉じる。以後の知らせは捨てる。
    function closeDirect() {
      clearTimeout(directTimer);
      if (dc) {
        dc.onopen = dc.onclose = dc.onmessage = dc.onbufferedamountlow = dc.onerror = null;
        try { dc.close(); } catch (_) {}
      }
      if (peer) {
        peer.onconnectionstatechange = peer.oniceconnectionstatechange = peer.onicegatheringstatechange = peer.onicecandidate = null;
        try { peer.close(); } catch (_) {}
      }
      dc = null;
      peer = null;
    }

    // 通り道(直接・中継)を閉じ、送り・受け取りの途中のものを closed で終える。
    function closePeer() {
      const wasReady = ready;
      ready = false;
      link = null;
      closeDirect();
      closeRelay();
      offered = answered = remoteSet = infoSeen = false;
      failTransfers(err("closed", "つながりません"));
      return wasReady;
    }

    function failTransfers(e) {
      if (upload) upload.settle(e);
      gets.forEach((g) => g.reject(e));
      gets.clear();
      incoming = null;
      wakeSenders();
    }

    // もう自動ではつながない(failed・auth・version)。もう一度は connect をし直す(新しい WebSocket)。
    function giveUp(s) {
      clearTimeout(deadline);
      gen++;
      closePeer();
      closeWS();
      setState(s);
    }

    // 新しい WebSocket から始める(最初・通り道が切れたとき)
    function start() {
      if (closed) return;
      const my = ++gen;
      closePeer();
      closeWS();
      setState("connecting");
      armDeadline();
      let sock;
      try {
        sock = new WebSocket(signalURL);
      } catch (_) {
        giveUp("failed");
        return;
      }
      ws = sock;
      sock.onopen = () => {
        if (my !== gen) return;
        pingTimer = setInterval(() => { if (ws && ws.readyState === 1) ws.send("ping"); }, PING_MS);
      };
      sock.onmessage = (ev) => { if (my === gen) onSignal(ev.data); };
      sock.onerror = () => {}; // 続いて onclose が来る
      sock.onclose = () => { if (my === gen) onSignalClosed(); };
    }

    function onSignalClosed() {
      const hadWelcome = welcomed;
      closeWS();
      if (ready) return;                     // 通り道はサーバーなしでも動く。切れたら onPeerLost でつなぎ直す
      if (hadWelcome && state === "pcOffline") { start(); return; } // PC を待っていた:もう一度入り直す
      giveUp("failed");
    }

    function sendHello() {
      closePeer();
      nonceP = nonce();
      nonceC = "";
      sendSignal({ t: "hello", v: 1, n: nonceP });
    }

    function pcOffline() {
      clearTimeout(deadline);
      closePeer();
      setState("pcOffline");
    }

    function onSignal(text) {
      if (typeof text !== "string" || text === "pong") return;
      let m;
      try { m = JSON.parse(text); } catch (_) { return; }
      if (!m || typeof m !== "object") return;
      switch (m.t) {
        case "welcome":
          welcomed = true;
          if (m.pc) sendHello();
          else pcOffline();
          break;
        case "pc":
          if (!m.online) {
            pcOffline();
          } else if (!ready) {               // つながっていれば、そのまま使い続ける
            setState("connecting");
            armDeadline();
            sendHello();
          }
          break;
        case "challenge":
          onChallenge(m);
          break;
        case "answer":
          onAnswer(m);
          break;
        case "bye":
          giveUp(m.why === "version" ? "version" : "auth");
          break;
        // err(rate・bad)は 15 秒の期限に任せる
      }
    }

    function onChallenge(m) {
      if (!nonceP || nonceC || peer) return;
      if (m.v !== 1) { giveUp("version"); return; }
      if (typeof m.n !== "string" || !/^[A-Za-z0-9_-]{22}$/.test(m.n)) return;
      nonceC = m.n;
      makeOffer(gen).catch(() => giveUp("failed"));
    }

    async function makeOffer(my) {
      const pc = new RTCPeerConnection({ iceServers });
      peer = pc;
      const ch = pc.createDataChannel("ponokuri", { ordered: true });
      wireChannel(ch, pc);
      pc.onconnectionstatechange = pc.oniceconnectionstatechange = () => {
        if (pc === peer && (pc.connectionState === "failed" || pc.iceConnectionState === "failed")) onDirectLost();
      };
      const offer = await pc.createOffer();
      await pc.setLocalDescription(offer);
      await gathered(pc);
      if (my !== gen || pc !== peer) return;
      const sdp = pc.localDescription.sdp;
      const mac = await sign(pair.secret, "offer", nonceC, sdp);
      if (my !== gen || pc !== peer) return;
      offered = true;
      sendSignal({ t: "offer", sdp, mac });
    }

    // 候補集めが終わるまで待つ(最大 3 秒。集まった分だけで送る)
    function gathered(pc) {
      if (pc.iceGatheringState === "complete") return Promise.resolve();
      return new Promise((resolve) => {
        const t = setTimeout(done, GATHER_MS);
        function done() {
          clearTimeout(t);
          pc.onicegatheringstatechange = null;
          pc.onicecandidate = null;
          resolve();
        }
        pc.onicegatheringstatechange = () => { if (pc.iceGatheringState === "complete") done(); };
        pc.onicecandidate = (ev) => { if (!ev.candidate) done(); };
      });
    }

    async function onAnswer(m) {
      const pc = peer, my = gen;
      if (!pc || !offered || answered || typeof m.sdp !== "string") return;
      answered = true;
      let want;
      try {
        want = await sign(pair.secret, "answer", nonceP, m.sdp);
      } catch (_) {
        giveUp("failed");
        return;
      }
      if (my !== gen || pc !== peer) return;
      if (!same(want, m.mac)) { giveUp("auth"); return; } // §4 の 5:鍵が違う PC(か、古い QR)
      try {
        await pc.setRemoteDescription({ type: "answer", sdp: m.sdp });
      } catch (_) {
        if (my === gen) giveUp("failed");
        return;
      }
      if (my !== gen || pc !== peer || ready) return;
      // §4 の 6 の 15 秒は answer まで。ここからは 6 秒で開かなければ中継へ(§4 の 7)
      remoteSet = true;
      clearTimeout(deadline);
      directTimer = setTimeout(() => { if (pc === peer && !ready) toRelay(); }, RELAY_AFTER_MS);
    }

    function wireChannel(ch, pc) {
      dc = ch;
      ch.binaryType = "arraybuffer";
      ch.bufferedAmountLowThreshold = LOW;
      ch.onopen = () => {
        if (ch !== dc) return;
        ready = true;
        link = channelLink(ch, pc);
        clearTimeout(deadline);
        clearTimeout(directTimer);
      };
      ch.onclose = () => { if (ch === dc && pc === peer) onDirectLost(); };
      ch.onmessage = (ev) => { if (ch === dc) onData(ev.data); };
      ch.onbufferedamountlow = wakeSenders;
    }

    // 通り道が切れた・つながらなかった
    function onPeerLost() {
      if (closed) return;
      const wasReady = closePeer();
      if (wasReady) start();     // 使えていた:新しい WebSocket でつなぎ直す(15 秒の期限つき)
      else giveUp("failed");     // つなぐ途中で失敗した(この回線では無理)
    }

    // データの通り道が切れた・ICE が failed。answer のあとで、まだ開いていなければ中継へ(§4 の 7)
    function onDirectLost() {
      if (!ready && remoteSet) toRelay();
      else onPeerLost();
    }

    // ---- 道(link):§5 のメッセージはデータの通り道でも中継でも同じ処理で、送り方だけが違う ----
    //   text(s)  文字のメッセージを 1 つ送る(待たない)。送れなければ投げる
    //   chunk(b) かけら(ArrayBuffer)を 1 つ送る。送る前に full() を見て待つのは送る側(sendOne)
    //   full()   かけらを止めるとき(データの通り道:bufferedAmount > 4 MiB、中継:送った − 受け取り済み > 4 MiB)
    //   queued() まだ送り出していない量(進み具合用)
    //   maxMsg() 相手が受け取れる 1 つのメッセージの大きさ(分からなければ 0)

    function channelLink(ch, pc) {
      return {
        text: (s) => ch.send(s),
        chunk: (b) => ch.send(b),
        full: () => ch.bufferedAmount > HIGH,
        queued: () => ch.bufferedAmount,
        maxMsg: () => (pc.sctp ? pc.sctp.maxMessageSize : 0),
      };
    }

    // ---- 通り道のメッセージ ----

    function sendJSON(obj) {
      const s = JSON.stringify(obj);
      if (enc.encode(s).length > MAX_JSON) throw err("fail", "送り方が正しくありません");
      if (!link) throw err("closed", "つながりません");
      link.text(s);
    }

    function onData(data) {
      if (typeof data !== "string") { onChunk(data); return; }
      let m;
      try { m = JSON.parse(data); } catch (_) { return; }
      if (!m || typeof m !== "object") return;
      switch (m.t) {
        case "info":
          infoSeen = true;
          clearTimeout(deadline); // 中継:relay から info までの 12 秒(§8)
          setState(m.path === "lan" || m.path === "inet6" || m.path === "relay" ? m.path : "inet4");
          break;
        case "outbox":
          emit("outbox", Array.isArray(m.items) ? m.items : []);
          break;
        case "text":
          if (typeof m.text === "string") emit("text", { text: m.text, auto: m.auto === true });
          break;
        case "file":
          onFileStart(m);
          break;
        case "end":
          onFileEnd(m.id);
          break;
        case "abort":
          if (incoming && incoming.id === m.id) {
            incoming = null;
            endGet(m.id, err("aborted", MSG_READ));
          }
          break;
        case "saved":
          if (upload && upload.id === m.id) upload.settle(null, typeof m.name === "string" ? m.name : "");
          break;
        case "fail":
          if (upload && upload.id === m.id) upload.settle(err("fail", String(m.error || "")));
          else if (gets.has(m.id)) {
            if (incoming && incoming.id === m.id) incoming = null;
            endGet(m.id, err("fail", String(m.error || "")));
          }
          break;
      }
    }

    // ---- PC → スマホ(get) ----

    function get(id, onProgress) {
      const g0 = gets.get(id);
      if (g0) { g0.onProgress = onProgress; return g0.promise; }
      if (!ready) return Promise.reject(err("closed", "つながりません"));
      const g = { onProgress };
      g.promise = new Promise((resolve, reject) => { g.resolve = resolve; g.reject = reject; });
      gets.set(id, g);
      try {
        sendJSON({ t: "get", id });
      } catch (e) {
        gets.delete(id);
        g.reject(e);
      }
      return g.promise;
    }

    function endGet(id, e, file) {
      const g = gets.get(id);
      if (!g) return;
      gets.delete(id);
      if (e) g.reject(e);
      else g.resolve(file);
    }

    function onFileStart(m) {
      if (incoming && !incoming.skip) endGet(incoming.id, err("size", MSG_SIZE)); // 前のものが end なしで終わった
      const size = Number(m.size);
      const ok = gets.has(m.id) && Number.isSafeInteger(size) && size >= 0;
      incoming = {
        id: m.id, size, got: 0, skip: !ok,
        name: typeof m.name === "string" && m.name ? m.name : "file",
        type: typeof m.type === "string" ? m.type : "",
        parts: [], partBytes: 0, blobs: [],
      };
      if (!ok && gets.has(m.id)) endGet(m.id, err("size", MSG_SIZE));
    }

    function onChunk(data) {
      const f = incoming;
      if (!f || f.skip) return;
      const n = data.byteLength !== undefined ? data.byteLength : data.size;
      if (f.got + n > f.size) {
        f.skip = true; // この id の end まで捨てる
        f.parts = f.blobs = [];
        replyFail(f.id, MSG_SIZE);
        endGet(f.id, err("size", MSG_SIZE));
        return;
      }
      f.got += n;
      f.parts.push(data);
      f.partBytes += n;
      if (f.partBytes >= MERGE_BYTES) {
        f.blobs.push(new Blob(f.parts));
        f.parts = [];
        f.partBytes = 0;
      }
      const g = gets.get(f.id);
      if (g && typeof g.onProgress === "function") g.onProgress(f.got, f.size);
    }

    function onFileEnd(id) {
      const f = incoming;
      if (!f || f.id !== id) return;
      incoming = null;
      if (f.skip) return;
      if (f.got !== f.size) {
        replyFail(id, MSG_SIZE);
        endGet(id, err("size", MSG_SIZE));
        return;
      }
      const file = new File(f.blobs.concat(f.parts), f.name, { type: f.type, lastModified: Date.now() });
      try { sendJSON({ t: "saved", id, name: f.name }); } catch (_) {}
      endGet(id, null, file);
    }

    function replyFail(id, why) {
      try { sendJSON({ t: "fail", id, error: why }); } catch (_) {}
    }

    // ---- スマホ → PC(sendFile) ----

    function wakeSenders() {
      const w = lowWaiters;
      lowWaiters = [];
      w.forEach((f) => f());
    }

    function bufferLow() {
      return new Promise((resolve) => {
        const t = setTimeout(done, 1000); // 知らせを取りこぼしても止まらないよう、1 秒ごとに見直す
        function done() { clearTimeout(t); resolve(); }
        lowWaiters.push(done);
      });
    }

    function sendFile(file, onProgress) {
      const p = upChain.then(() => sendOne(file, onProgress));
      upChain = p.then(() => {}, () => {});
      return p;
    }

    async function sendOne(file, onProgress) {
      if (!link) throw err("closed", "つながりません");
      const l = link;
      const id = "u" + nonce();
      let result, settled = false;
      const done = new Promise((resolve, reject) => {
        result = { resolve, reject };
      });
      upload = {
        id,
        settle(e, name) {
          if (settled) return;
          settled = true;
          upload = null;
          wakeSenders();
          if (e) result.reject(e);
          else result.resolve({ name });
        },
      };
      const me = upload;
      try {
        sendJSON({ t: "file", id, name: file.name, size: file.size, mtime: file.lastModified || 0, type: file.type || "" });
        for (let off = 0; off < file.size && !settled;) {
          while (!settled && l.full()) await bufferLow();
          if (settled) break;
          let buf;
          try {
            buf = await file.slice(off, off + CHUNK).arrayBuffer();
          } catch (_) {
            if (!settled) {
              try { sendJSON({ t: "abort", id }); } catch (_) {}
              me.settle(err("read", MSG_READ));
            }
            break;
          }
          if (settled) break;
          l.chunk(buf);
          off += buf.byteLength;
          if (typeof onProgress === "function") onProgress(Math.max(0, off - l.queued()));
        }
        if (!settled) sendJSON({ t: "end", id });
      } catch (e) {
        me.settle(e && e.code ? e : err("closed", "つながりません"));
      }
      return done;
    }

    // ---- テキスト(両方向) ----

    // 長すぎる(2 万字・JSON 131072 バイト・相手の受けられる大きさを超える)ときは fail と §6 の言葉。
    function sendText(text) {
      try {
        if (typeof text !== "string" || text.length > MAX_TEXT) throw err("fail", MSG_LONG);
        const s = JSON.stringify({ t: "text", text, auto: false });
        const bytes = enc.encode(s).length;
        const max = link ? link.maxMsg() : 0;
        if (bytes > MAX_TEXT_JSON || (max > 0 && Number.isFinite(max) && bytes > max)) throw err("fail", MSG_LONG);
        if (!link) throw err("closed", "つながりません");
        try {
          link.text(s);
        } catch (_) {
          throw err("closed", "つながりません");
        }
        return Promise.resolve();
      } catch (e) {
        return Promise.reject(e);
      }
    }

    // ---- 中継(§8) ----
    // 切り替えはスマホが決める:PeerConnection を閉じ、引き合わせのサーバーで relay を送り、中継の道に role=phone で入る。
    // ready のあとはバイナリのかたまりだけ。暗号は非同期なので、送り・受け取りをそれぞれ 1 列に並べて、番号と順番を合わせる。
    // 引き合わせの WebSocket は開けたままにする(スマホが部屋から出ると、PC はそのスマホを閉じる)。

    function toRelay() {
      if (relay || closed) return;
      closeDirect();
      clearTimeout(deadline);
      deadline = setTimeout(() => giveUp("failed"), RELAY_INFO_MS); // info で止まる(onData)
      const sid = nonce();
      sendSignal({ t: "relay", sid });
      openRelay(sid);
    }

    function openRelay(sid) {
      const r = {
        ws: null, up: false,       // up:{"t":"ready"} が来た
        out: null, inn: null,      // K(c2p)・K(p2c) の CryptoKey
        outSeq: 0, inSeq: 0,       // 向きごとの番号
        sent: 0, acked: 0,         // 送った 0x01・0x02 の本体の合計と、相手の受け取り済み
        got: 0, ackedOut: 0,       // 受け取った 0x01・0x02 の本体の合計と、前に 0x03 で知らせた値
        pending: 0,                // 暗号にして送り出す前の量
        sendQ: null, recvQ: null,  // 送り・受け取りの列
        ping: 0, idle: 0,
      };
      relay = r;
      const aes = (raw, use) => crypto.subtle.importKey("raw", raw, "AES-GCM", false, [use]);
      // 鍵が作れなければ out・inn が null のまま → 最初のかたまりで失敗する
      r.sendQ = r.recvQ = relayKeys(pair.secret, nonceP, nonceC)
        .then((k) => Promise.all([aes(k.c2p, "encrypt"), aes(k.p2c, "decrypt")]))
        .then(([out, inn]) => { r.out = out; r.inn = inn; }, () => {});
      let sock;
      try {
        sock = new WebSocket(String(config.signal).replace(/\/+$/, "") + "/v1/relay/" + encodeURIComponent(pair.room) + "/" + sid + "?role=phone");
      } catch (_) {
        giveUp("failed");
        return;
      }
      r.ws = sock;
      sock.binaryType = "arraybuffer";
      sock.onopen = () => { if (r === relay) sock.send("ping"); }; // wrangler dev のため 1 回(本番でも害はない)。pong は捨てる
      sock.onmessage = (ev) => { if (r === relay) onRelayMessage(r, ev.data); };
      sock.onerror = () => {}; // 続いて onclose が来る
      // 閉じる前に届いて、まだ開けている途中のかたまり(saved・info など)を処理し終えてから、閉じたことにする
      sock.onclose = () => { if (r === relay) r.recvQ.then(() => { if (r === relay) relayLost(false); }); };
    }

    function closeRelay() {
      const r = relay;
      if (!r) return;
      relay = null;
      clearInterval(r.ping);
      clearTimeout(r.idle);
      if (r.ws) {
        r.ws.onopen = r.ws.onmessage = r.ws.onclose = r.ws.onerror = null;
        try { r.ws.close(); } catch (_) {}
      }
    }

    // 開けない・知らない種類・ready の前後の決まりに合わない(fatal)、info の前に閉じた・75 秒の無音 → failed。
    // info のあと(使えていた)で閉じた・75 秒の無音 → データの通り道が切れたときと同じく、新しい WebSocket でつなぎ直す。
    function relayLost(fatal) {
      if (closed) return;
      if (!fatal && infoSeen) start();
      else giveUp("failed");
    }

    function onRelayMessage(r, data) {
      if (r.up) heard(r);
      if (typeof data === "string") {
        if (data === "pong") return;
        if (!r.up && isReady(data)) relayReady(r);
        else relayLost(true);
        return;
      }
      if (!r.up) { relayLost(true); return; }
      const seq = r.inSeq++;
      r.recvQ = r.recvQ
        .then(() => openFrame(r.inn, seq, data))
        .then((f) => { if (r === relay) onRelayFrame(r, f.kind, f.body); })
        .catch(() => { if (r === relay) relayLost(true); });
    }

    function isReady(text) {
      try {
        const m = JSON.parse(text);
        return !!m && m.t === "ready";
      } catch (_) {
        return false;
      }
    }

    function relayReady(r) {
      r.up = true;
      ready = true;
      link = relayLink(r);
      r.ping = setInterval(() => { try { relaySend(r, F_PING, new Uint8Array(0)); } catch (_) {} }, RELAY_PING_MS);
      heard(r);
    }

    // 何か来たら(かたまり・pong)、75 秒の時計をはじめから。鳴ったら、閉じたときと同じ扱い
    function heard(r) {
      clearTimeout(r.idle);
      r.idle = setTimeout(() => { if (r === relay) relayLost(false); }, RELAY_IDLE_MS);
    }

    function onRelayFrame(r, kind, body) {
      if (kind === F_TEXT || kind === F_CHUNK) {
        onData(kind === F_TEXT ? dec.decode(body) : body.slice().buffer);
        if (r !== relay) return;
        // §5 の処理に渡し終えてから数え、1 MiB ごとに受け取り済みを知らせる(最後の端数には出さない)
        r.got += body.length;
        if (r.got - r.ackedOut >= RELAY_ACK) {
          r.ackedOut = r.got;
          try { relaySend(r, F_ACK, be64(r.got)); } catch (_) {}
        }
      } else if (kind === F_ACK && body.length === 8) {
        r.acked = Math.max(r.acked, Math.min(readBe64(body), r.sent)); // 送った分より多くは数えない
        wakeSenders();
      } else if (kind !== F_PING || body.length) {
        relayLost(true);
      }
    }

    // かたまりを 1 つ送る。番号は呼んだ順に決め、暗号にしたものを同じ順で送り出す。
    function relaySend(r, kind, body) {
      if (r !== relay || !r.up || r.ws.readyState !== 1) throw err("closed", "つながりません");
      const seq = r.outSeq++;
      if (kind === F_TEXT || kind === F_CHUNK) r.sent += body.length;
      r.pending += body.length;
      r.sendQ = r.sendQ
        .then(() => sealFrame(r.out, seq, kind, body))
        .then((frame) => {
          r.pending -= body.length;
          if (r === relay && r.ws.readyState === 1) r.ws.send(frame);
        })
        .catch(() => { if (r === relay) relayLost(true); });
    }

    function relayLink(r) {
      return {
        text: (s) => relaySend(r, F_TEXT, enc.encode(s)),
        chunk: (b) => relaySend(r, F_CHUNK, new Uint8Array(b)),
        full: () => r.sent - r.acked > HIGH,
        queued: () => r.pending + r.ws.bufferedAmount,
        maxMsg: () => 0, // text のかたまり(131072 + 17 バイト)は中継の 1 つの上限 140000 に入る
      };
    }

    function close() {
      if (closed) return;
      clearTimeout(deadline);
      gen++;
      closePeer();
      closeWS();
      closed = true;
    }

    Promise.resolve().then(start); // 呼んだ側が session を受け取ってから知らせる
    return { sendFile, get, sendText, close };
  }

  globalThis.PonRTC = { sign, connect, relayKeys, seal: sealFrame, open: openFrame };
})();
