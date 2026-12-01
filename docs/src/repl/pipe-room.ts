import { RoomChannel } from "./room-channel.ts";
import type { RoomClient } from "./room-transport.ts";
import { openPipeLink } from "./pipe-link.ts";
import {
  createPipeIdentity, makeAdmissionKeys, makePeerKeys, newPipeSecret, PIPE_ORIGIN,
  readPipe, writePipe, type PipeKeys, type PipeRoomInfo,
} from "./pipe-wire.ts";

const CAPACITY = 32;
const HANDSHAKE_MS = 30_000;
const PUBLIC_KEY = /^[A-Za-z0-9_-]{87}$/;
const CHALLENGE = /^[A-Za-z0-9_-]{32}$/;
const detail = (e: unknown) => e instanceof Error ? e.message : "";

function delay(ms: number, signal: AbortSignal) {
  signal.throwIfAborted();
  return new Promise<void>((resolve, reject) => {
    const timer = setTimeout(() => {
      signal.removeEventListener("abort", cancel);
      resolve();
    }, ms);
    function cancel() { clearTimeout(timer); reject(signal.reason); }
    signal.addEventListener("abort", cancel, { once: true });
  });
}

async function sendWithRetry(keys: PipeKeys, label: string, text: string, signal: AbortSignal) {
  let backoff = 60;
  let failures = 0;
  for (;;) {
    try { return await writePipe(keys, label, text, signal); }
    catch (error) {
      signal.throwIfAborted();
      if (detail(error) !== "pipe-busy" && (detail(error) !== "pipe-unreachable" || ++failures >= 3)) throw error;
      await delay(backoff * (0.5 + Math.random()), signal);
      backoff = Math.min(800, backoff * 2);
    }
  }
}

// A reply authenticated by the peer proves delivery even when the relay loses
// the POST receipt. Stop the redundant send and read when either path fails.
async function exchange(out: PipeKeys, label: string, text: string, incoming: PipeKeys,
  reply: string, signal: AbortSignal) {
  const operation = new AbortController();
  const step = AbortSignal.any([operation.signal, signal]);
  try {
    const sent = sendWithRetry(out, label, text, step);
    const received = readPipe(incoming, reply, step, 256);
    return await Promise.race([received, sent.then(() => received)]);
  } finally { operation.abort(); }
}

export async function openPipeRoom(origin: string, invitation: PipeRoomInfo | undefined,
  signal: AbortSignal): Promise<RoomClient> {
  if (origin !== PIPE_ORIGIN || !globalThis.crypto?.subtle) throw new Error("room-unreachable");
  signal.throwIfAborted();
  if (invitation && (!PUBLIC_KEY.test(invitation.id) || !CHALLENGE.test(invitation.invite))) throw new Error("room-gone");
  try {
    const response = await fetch(origin + "/version", { credentials: "omit", referrerPolicy: "no-referrer",
      cache: "no-store", redirect: "error", signal: AbortSignal.any([signal, AbortSignal.timeout(8000)]) });
    void response.body?.cancel().catch(() => {});
    if (!response.ok) throw new Error();
  } catch {
    signal.throwIfAborted();
    throw new Error("room-unreachable");
  }
  const own = await createPipeIdentity();
  const room = invitation ?? { id: own.publicKey, invite: newPipeSecret() };
  const admission = await makeAdmissionKeys(room).catch(() => { throw new Error("room-gone"); });
  signal.throwIfAborted();
  const life = new AbortController();
  const members = new Map<string, () => void>();
  const pending = new Set<string>();
  const rejecting = new Set<string>();
  let callbacks: Parameters<RoomClient["start"]>[0] | undefined;
  let closed = false;

  function close() {
    if (closed) return;
    closed = true;
    signal.removeEventListener("abort", close);
    for (const disconnect of members.values()) disconnect();
    life.abort();
  }

  function fail(reason: string) {
    if (closed) return;
    close();
    callbacks?.close(reason);
  }

  function attach(peer: string, keys: PipeKeys) {
    if (closed || members.has(peer)) return;
    function detach(notify: boolean, reason?: string) {
      if (!members.delete(peer)) return;
      channel.close();
      link.close(notify);
      if (reason && invitation) fail(reason);
      else if (reason) callbacks?.leave(peer, reason);
      else if (invitation) close();
    }
    const channel: RoomChannel = new RoomChannel(!invitation, frame => link.send(frame),
      text => callbacks!.data(peer, text), () => detach(true, "room-unreachable"));
    const link = openPipeLink(keys, !invitation, life.signal, {
      data: frame => channel.receive(frame),
      close: reason => {
        if (reason === "room-unreachable") channel.relayUnavailable();
        else detach(false, reason);
      },
    });
    const disconnect = () => detach(true);
    members.set(peer, disconnect);
    callbacks!.join(peer, { send: text => channel.send(text), close: disconnect });
    if (members.has(peer)) channel.start();
  }

  // A holder of the invitation can submit a public key. Only the two owners
  // of the ECDH keys can read the challenge, confirm it and open a data link.
  async function accept(guest: string, full: boolean) {
    const deadline = AbortSignal.any([life.signal, AbortSignal.timeout(HANDSHAKE_MS)]);
    const keys = await makePeerKeys(own, guest, room, guest);
    if (full) return writePipe(keys, "welcome", "room-full", deadline);
    const challenge = newPipeSecret();
    if (await exchange(keys, "welcome", challenge, keys, "confirm", deadline) !== challenge) return;
    pending.delete(guest);
    attach(guest, keys);
    // Confirmation proves the guest owns its key. A lost final HTTP receipt
    // must not tear down the link the guest may already be using.
    await sendWithRetry(keys, "ready", challenge, deadline);
  }

  async function listen() {
    let backoff = 250;
    while (!closed) {
      const idle = AbortSignal.timeout(55_000);
      try {
        const guest = await readPipe(admission, "join", AbortSignal.any([idle, life.signal]), 2048);
        backoff = 250;
        if (!PUBLIC_KEY.test(guest) || guest === room.id || members.has(guest) ||
          pending.has(guest) || rejecting.has(guest)) continue;
        const full = members.size + pending.size >= CAPACITY;
        if (full && rejecting.size >= 8) continue;
        const group = full ? rejecting : pending;
        group.add(guest);
        void accept(guest, full).catch(() => {}).finally(() => group.delete(guest));
      } catch (error) {
        if (closed) return;
        if (idle.aborted || detail(error) === "pipe-invalid") {
          backoff = 250;
          continue;
        }
        // Admission is independent of every established guest connection.
        await delay(backoff * (0.75 + Math.random() * 0.5), life.signal);
        backoff = Math.min(5000, backoff * 2);
      }
    }
  }

  async function join() {
    const timeout = AbortSignal.timeout(HANDSHAKE_MS);
    const deadline = AbortSignal.any([life.signal, timeout]);
    let found = false;
    try {
      const keys = await makePeerKeys(own, room.id, room, own.publicKey);
      const challenge = await exchange(admission, "join", own.publicKey, keys, "welcome", deadline);
      if (challenge === "room-full") return fail("room-full");
      if (!CHALLENGE.test(challenge)) return fail("room-unreachable");
      found = true;
      const ready = await exchange(keys, "confirm", challenge, keys, "ready", deadline);
      if (ready !== challenge) return fail("room-unreachable");
      attach("host", keys);
    } catch (error) {
      fail((timeout.aborted && !found) || detail(error) === "pipe-invalid" ? "room-gone" : "room-unreachable");
    }
  }

  signal.addEventListener("abort", close, { once: true });
  return { id: room.id, invite: room.invite, close, start(handlers) {
    if (closed || callbacks) throw new Error("room-gone");
    callbacks = handlers;
    if (invitation) void join();
    else void listen().catch(() => fail("room-unreachable"));
  } };
}
