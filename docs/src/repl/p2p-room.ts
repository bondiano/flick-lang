import { PeerTransport } from "./peer-transport.ts";
import type { RoomClient } from "./room-transport.ts";

export const P2P_ORIGIN = "https://0.peerjs.com";
const endpoint = "wss://0.peerjs.com/peerjs";
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });
const validKey = (v: unknown): v is string => typeof v === "string" && /^[A-Za-z0-9_-]{32}$/.test(v);
type Callbacks = Parameters<RoomClient["start"]>[0];
type Kind = "OFFER" | "ANSWER";
interface Member {
  connection: string;
  transport: PeerTransport;
  timer: ReturnType<typeof setTimeout>;
  active: boolean;
  answering: boolean;
}

function routeId() {
  return Array.from(crypto.getRandomValues(new Uint8Array(16)), byte => byte.toString(16).padStart(2, "0")).join("");
}
function encode(bytes: Uint8Array) {
  return btoa(Array.from(bytes, c => String.fromCharCode(c)).join("")).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}
function decode(text: string) {
  return Uint8Array.from(atob(text.replaceAll("-", "+").replaceAll("_", "/")), c => c.charCodeAt(0));
}
function context(type: Kind, src: string, dst: string, connection: string) {
  return encoder.encode(["flick-classroom/1", type, src, dst, connection].join("/"));
}

// PeerServer routes opaque OFFER and ANSWER payloads. Only holders of the
// invitation can authenticate the SDP and its DTLS fingerprint for this link.
export async function openP2pRoom(origin: string, invitation: { id: string; invite: string } | undefined,
  signal: AbortSignal): Promise<RoomClient> {
  signal.throwIfAborted();
  if (origin !== P2P_ORIGIN || typeof WebSocket === "undefined" || !globalThis.crypto?.subtle) {
    throw new Error("room-unreachable");
  }
  if (typeof RTCPeerConnection === "undefined") throw new Error("room-no-route");
  if (invitation && (!validKey(invitation.id) || !validKey(invitation.invite))) throw new Error("room-denied");

  const self = routeId();
  const id = invitation?.id ?? self;
  const invite = invitation?.invite ?? encode(crypto.getRandomValues(new Uint8Array(24)));
  const key = await crypto.subtle.digest("SHA-256", decode(invite));
  const aes = await crypto.subtle.importKey("raw", key, "AES-GCM", false, ["encrypt", "decrypt"]);
  const url = endpoint + "?key=peerjs&id=" + self + "&token=" + routeId();
  const members = new Map<string, Member>();
  const registration = Promise.withResolvers<void>();
  let socket: WebSocket | undefined;
  let heartbeat: ReturnType<typeof setInterval> | undefined;
  let deadline: ReturnType<typeof setTimeout> | undefined;
  let reconnect: ReturnType<typeof setTimeout> | undefined;
  let reconnectDelay = 500;
  let registered = false;
  let closed = false;
  let verifying = 0;
  let callbacks: Callbacks | undefined;

  function unplug() {
    clearTimeout(deadline);
    clearInterval(heartbeat);
    if (!socket) return;
    socket.onclose = socket.onmessage = socket.onerror = null;
    socket.close();
    socket = undefined;
  }
  function close() {
    if (closed) return;
    closed = true;
    signal.removeEventListener("abort", cancel);
    unplug();
    clearTimeout(reconnect);
    for (const member of members.values()) {
      clearTimeout(member.timer);
      member.transport.close();
    }
    members.clear();
  }
  function fail(reason: string) {
    if (closed) return;
    close();
    if (!registered) registration.reject(new Error(reason));
    else callbacks?.close(reason);
  }
  function cancel() {
    close();
    if (!registered) registration.reject(signal.reason);
  }
  function drop(peer: string, entry: Member, why: string) {
    if (members.get(peer) !== entry) return;
    members.delete(peer);
    clearTimeout(entry.timer);
    entry.transport.close();
    if (invitation) fail(why);
    else if (entry.active) callbacks?.leave(peer, why);
  }
  function member(peer: string, connection: string): Member {
    const name = invitation ? "host" : peer;
    const transport = new PeerTransport({
      open() {
        if (members.get(peer) !== entry) return;
        clearTimeout(entry.timer);
        entry.active = true;
        if (invitation) unplug(); // established guests need no broker
        callbacks!.join(name, {
          send: text => transport.send(text),
          close: () => drop(peer, entry, "room-gone"),
        });
      },
      message(text) { if (entry.active && members.get(peer) === entry) callbacks!.data(name, text); },
      close() { drop(peer, entry, entry.active ? "room-gone" : "room-no-route"); },
    }, { confirmOpen: true });
    const timer = setTimeout(() => drop(peer, entry, "room-no-route"), 40_000);
    const entry = { connection, transport, timer, active: false, answering: false };
    members.set(peer, entry);
    return entry;
  }

  async function transmit(type: Kind, dst: string, connection: string, code: string) {
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const data = await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: context(type, self, dst, connection) },
      aes, encoder.encode(code));
    if (closed || socket?.readyState !== 1) throw new Error("room-unreachable");
    // PeerJS Cloud validates the standard signaling envelope and preserves SDP
    // attributes in both directions. The private attribute holds the sealed SDP.
    const sdp = "v=0\r\ns=Flick\r\na=x-flick-room:" + encode(iv) + "." + encode(new Uint8Array(data)) + "\r\n";
    socket.send(JSON.stringify({ type, dst, payload: { connectionId: connection, type: "data", label: "flick",
      reliable: true, serialization: "raw", sdp: { type: type.toLowerCase(), sdp } } }));
  }

  async function route(raw: string) {
    if (closed || raw.length > 100_000) return;
    let msg;
    try { msg = JSON.parse(raw); } catch { return; }
    if (!msg || typeof msg !== "object") return;
    if (msg.type === "OPEN") {
      clearTimeout(deadline);
      registered = true;
      reconnectDelay = 500;
      registration.resolve();
      return;
    }
    if (msg.type === "ID-TAKEN" || msg.type === "INVALID-KEY" || msg.type === "ERROR") {
      offline();
      return;
    }
    if (!callbacks) return;
    const peer = msg.src;
    const existing = members.get(peer);
    if (msg.type === "EXPIRE" && invitation && peer === id && existing && !existing.active) return fail("room-gone");
    if (!validKey(peer) || peer === self || msg.dst !== self || verifying >= 64) return;
    const type: Kind = invitation ? "ANSWER" : "OFFER";
    const p = msg.payload;
    if (msg.type !== type || !validKey(p?.connectionId) || p.sdp?.type !== type.toLowerCase()
      || typeof p.sdp.sdp !== "string") return;
    const sealed = /^v=0\r\ns=Flick\r\na=x-flick-room:([A-Za-z0-9_-]{16})\.([A-Za-z0-9_-]{22,90000})\r\n$/.exec(p.sdp.sdp);
    if (!sealed) return;
    if (invitation ? (peer !== id || existing?.connection !== p.connectionId || existing?.answering) : !!existing) return;
    let code: string;
    verifying++;
    try {
      const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv: decode(sealed[1]!),
        additionalData: context(type, peer, self, p.connectionId) }, aes, decode(sealed[2]!));
      code = decoder.decode(plain);
    } catch { return; } finally { verifying--; }
    if (closed || (invitation ? members.get(peer) !== existing || existing?.answering : members.has(peer))) return;
    if (!invitation && members.size >= 32) {
      await transmit("ANSWER", peer, p.connectionId, "room-full").catch(() => {});
      return;
    }
    if (invitation && code === "room-full") return fail("room-full");
    const entry = existing ?? member(peer, p.connectionId);
    entry.answering = true;
    try {
      if (invitation) await entry.transport.accept(code);
      else {
        const answer = await entry.transport.answer(code);
        if (members.get(peer) === entry) await transmit("ANSWER", peer, entry.connection, answer);
      }
    } catch { drop(peer, entry, "room-no-route"); }
  }

  function offline() {
    unplug();
    if (closed) return;
    if (!registered || invitation) return fail("room-unreachable");
    // The host keeps its original route and broker registration token on
    // reconnect. Current guests keep using their live data channels meanwhile.
    clearTimeout(reconnect);
    reconnect = setTimeout(connect, reconnectDelay);
    reconnectDelay = Math.min(8000, reconnectDelay * 2);
  }
  function connect() {
    if (closed) return;
    try { socket = new WebSocket(url); } catch { offline(); return; }
    deadline = setTimeout(offline, 12_000);
    socket.onmessage = e => { if (typeof e.data === "string") void route(e.data); };
    socket.onclose = socket.onerror = offline;
    heartbeat = setInterval(() => {
      if (socket?.readyState === 1) socket.send(JSON.stringify({ type: "HEARTBEAT" }));
    }, 5000);
  }
  signal.addEventListener("abort", cancel, { once: true });
  if (signal.aborted) cancel();
  else connect();
  await registration.promise;
  return { id, invite, close, start(handlers) {
    if (closed || callbacks) throw new Error("room-gone");
    callbacks = handlers;
    if (invitation) {
      const entry = member(id, routeId());
      void entry.transport.offer().then(offer => {
        if (members.get(id) === entry) return transmit("OFFER", id, entry.connection, offer);
      }).catch(() => drop(id, entry, "room-no-route"));
    }
  } };
}
