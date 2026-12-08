// ポンおくり：スマホの画面のネット越しの道(docs/protocol.md §3〜5)。
// 引き合わせのサーバー(WebSocket)で PC と知り合い、pair の鍵の HMAC でお互いを確かめてから、
// WebRTC のデータの通り道(ラベル ponokuri)でファイルをやりとりする。
// 画面(DOM)には触らない。画面は web/phone.html。node のテストからも読めるよう、globalThis.PonRTC に置く。
//
//   PonRTC.sign(secret, kind, nonce, sdp) → Promise<MAC>
//   PonRTC.connect({ pair: {room, secret}, config: {signal, ice}, on: {state, outbox} }) → session
//     session.sendFile(file, onProgress(sentBytes)) → Promise<{name}>   1 件ずつ順に送る
//     session.get(id, onProgress(got, total)) → Promise<File>
//     session.sendText(text) → Promise<void>   2 万字(length)・JSON 131072 バイトまで。長すぎれば code fail(message は §6 の言葉)
//     session.close()
//   on.text({text, auto})：PC が出したテキスト(§5)
//   on.state(s)：connecting | lan | inet6 | inet4 | pcOffline | failed | auth | version
//   失敗の Error は code を持つ：closed(つながっていない・切れた)・fail(PC が断った。message は PC の日本語)・aborted・size・read
//
// room・secret・SDP は記録(console)に出さない。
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

  const MSG_SIZE = "ファイルの大きさが合いません";
  const MSG_READ = "読み出せませんでした";
  const MSG_LONG = "長すぎます（2 万字まで）";

  const enc = new TextEncoder();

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

  // MAC = base64url(HMAC-SHA256(secret の 32 バイト, "ponokuri/v1/" + kind + "\n" + 相手の nonce + "\n" + SDP))
  async function sign(secret, kind, peerNonce, sdp) {
    const raw = fromB64url(secret);
    if (secret.length !== 43 || raw.length !== 32) throw new Error("PonRTC: secret is not 32 bytes of base64url");
    const key = await crypto.subtle.importKey("raw", raw, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
    const mac = await crypto.subtle.sign("HMAC", key, enc.encode("ponokuri/v1/" + kind + "\n" + peerNonce + "\n" + sdp));
    return toB64url(new Uint8Array(mac));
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

    // 通り道と PeerConnection を閉じ、送り・受け取りの途中のものを closed で終える。
    function closePeer() {
      const wasReady = ready;
      ready = false;
      if (dc) {
        dc.onopen = dc.onclose = dc.onmessage = dc.onbufferedamountlow = dc.onerror = null;
        try { dc.close(); } catch (_) {}
      }
      if (peer) {
        peer.onconnectionstatechange = peer.onicegatheringstatechange = peer.onicecandidate = null;
        try { peer.close(); } catch (_) {}
      }
      dc = null;
      peer = null;
      offered = answered = false;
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
      pc.onconnectionstatechange = () => {
        if (pc === peer && pc.connectionState === "failed") onPeerLost();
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
      }
    }

    function wireChannel(ch, pc) {
      dc = ch;
      ch.binaryType = "arraybuffer";
      ch.bufferedAmountLowThreshold = LOW;
      ch.onopen = () => {
        if (ch !== dc) return;
        ready = true;
        clearTimeout(deadline);
      };
      ch.onclose = () => { if (ch === dc && pc === peer) onPeerLost(); };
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

    // ---- 通り道のメッセージ ----

    function sendJSON(obj) {
      const s = JSON.stringify(obj);
      if (enc.encode(s).length > MAX_JSON) throw err("fail", "送り方が正しくありません");
      if (!dc || !ready) throw err("closed", "つながりません");
      dc.send(s);
    }

    function onData(data) {
      if (typeof data !== "string") { onChunk(data); return; }
      let m;
      try { m = JSON.parse(data); } catch (_) { return; }
      if (!m || typeof m !== "object") return;
      switch (m.t) {
        case "info":
          setState(m.path === "lan" || m.path === "inet6" ? m.path : "inet4");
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
      if (!ready || !dc) throw err("closed", "つながりません");
      const ch = dc;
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
          while (!settled && ch.bufferedAmount > HIGH) await bufferLow();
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
          ch.send(buf);
          off += buf.byteLength;
          if (typeof onProgress === "function") onProgress(Math.max(0, off - ch.bufferedAmount));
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
        const max = peer && peer.sctp ? peer.sctp.maxMessageSize : 0;
        if (bytes > MAX_TEXT_JSON || (max > 0 && Number.isFinite(max) && bytes > max)) throw err("fail", MSG_LONG);
        if (!dc || !ready) throw err("closed", "つながりません");
        try {
          dc.send(s);
        } catch (_) {
          throw err("closed", "つながりません");
        }
        return Promise.resolve();
      } catch (e) {
        return Promise.reject(e);
      }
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

  globalThis.PonRTC = { sign, connect };
})();
