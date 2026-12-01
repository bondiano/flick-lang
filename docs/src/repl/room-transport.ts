import { RoomChannel } from "./room-channel.ts";
import { roomServerOrigin } from "./room-invite.ts";

// The host owns the VM. The room service carries ordered text frames between
// the host and each guest when their browsers cannot reach each other directly.
const MAX_MESSAGE = 1024 * 1024;
const encoder = new TextEncoder();
const key = (value: unknown): value is string =>
  typeof value === "string" && /^[A-Za-z0-9_-]{1,256}$/.test(value);

interface Link {
  send(text: string): void;
  close(): void;
}

interface Callbacks {
  join(peer: string, link: Link): void;
  data(peer: string, text: string): void;
  leave(peer: string, reason: string): void;
  close(reason: string): void;
}

export interface RoomClient {
  readonly id: string;
  readonly invite: string;
  start(callbacks: Callbacks): void;
  close(): void;
}

interface RoomEvent {
  id: number;
  kind: "join" | "leave" | "data";
  peer: string;
  data?: string;
}

class RoomError extends Error {}

function roomsUrl(origin: string): string {
  const accepted = roomServerOrigin(origin, globalThis.location?.href ?? "http://localhost/");
  if (!accepted) throw new RoomError("room-unreachable");
  return accepted + "/flick-rooms/v1/rooms";
}

async function request(url: string, method: string, token: string | undefined, signal: AbortSignal,
  body?: string): Promise<Response> {
  const headers = new Headers();
  if (token) headers.set("Authorization", "Bearer " + token);
  if (body !== undefined) headers.set("Content-Type", "application/json");
  const response = await fetch(url, {
    method, headers, body, credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
    cache: "no-store", keepalive: method === "DELETE", signal: AbortSignal.any([signal, AbortSignal.timeout(35_000)]),
  });
  if (response.ok) return response;
  const detail = await response.json().catch(() => undefined);
  const known = ["room-full", "room-gone", "room-denied", "peer-gone", "queue-full", "poll-busy"];
  if (known.includes(detail?.error)) throw new RoomError(detail.error);
  if (response.status === 401 || response.status === 403) throw new RoomError("room-denied");
  if (response.status === 404 || response.status === 410) throw new RoomError("room-gone");
  if (response.status >= 400 && response.status < 500 && response.status !== 429) {
    throw new RoomError("room-unreachable");
  }
  throw new Error("room-unreachable");
}

function delay(ms: number, signal: AbortSignal): Promise<void> {
  signal.throwIfAborted();
  return new Promise((resolve, reject) => {
    const abort = () => { clearTimeout(timer); reject(signal.reason); };
    const timer = setTimeout(() => { signal.removeEventListener("abort", abort); resolve(); }, ms);
    signal.addEventListener("abort", abort, { once: true });
  });
}

// Only poll and sequenced sends are safe to replay after a lost response.
async function retry<T>(signal: AbortSignal, action: () => Promise<T>): Promise<T> {
  for (let attempt = 0; ; attempt++) {
    signal.throwIfAborted();
    try { return await action(); } catch (error) {
      const temporary = !(error instanceof RoomError) || error.message === "queue-full" || error.message === "poll-busy";
      if (!temporary || attempt === 7) throw error;
      await delay(Math.min(250 * 2 ** attempt, 4000), signal);
    }
  }
}

function reason(error: unknown): string {
  if (error instanceof RoomError && ["room-full", "room-gone", "room-denied"].includes(error.message)) {
    return error.message;
  }
  if (error instanceof RoomError && error.message === "peer-gone") return "room-gone";
  return "room-unreachable";
}

export async function openClassroom(origin: string, invitation: { id: string; invite: string } | undefined,
  signal: AbortSignal): Promise<RoomClient> {
  const rooms = roomsUrl(origin);
  if (invitation && (!key(invitation.id) || !key(invitation.invite))) throw new Error("room-denied");
  signal.throwIfAborted();
  let result;
  try {
    const url = invitation ? rooms + "/" + invitation.id + "/join" : rooms;
    const response = await request(url, "POST", invitation?.invite, signal);
    result = await response.json();
  } catch (error) {
    signal.throwIfAborted();
    throw new Error(reason(error));
  }

  const id = invitation ? invitation.id : result?.id;
  const invite = invitation ? invitation.invite : result?.invite;
  if (!key(id) || !key(invite) || !key(result?.token) || (invitation && !key(result?.peer))) {
    throw new Error("room-unreachable");
  }
  const token: string = result.token;
  const base = rooms + "/" + id;
  const life = new AbortController();
  const links = new Map<string, RoomChannel>();
  let callbacks: Callbacks | undefined;
  let outbound = Promise.resolve();
  let seq = 0;
  let queuedBytes = 0;
  let queuedFrames = 0;
  const remove = (path: string) => {
    void request(base + path, "DELETE", token, AbortSignal.timeout(5000)).catch(() => {});
  };
  function close() {
    if (life.signal.aborted) return;
    life.abort();
    signal.removeEventListener("abort", close);
    for (const channel of links.values()) channel.close();
    links.clear();
    remove("/member");
  }
  function failed(error: unknown) {
    if (life.signal.aborted) return;
    close();
    callbacks?.close(reason(error));
  }
  function leave(peer: string) {
    links.get(peer)?.close();
    if (links.delete(peer)) callbacks?.leave(peer, "room-gone");
  }
  function join(peer: string) {
    if (links.has(peer)) return;
    function disconnect() {
      if (links.get(peer) !== channel) return;
      channel.close();
      links.delete(peer);
      if (invitation) close();
      else remove("/peers/" + peer);
    }
    const channel: RoomChannel = new RoomChannel(!invitation, relay, data => callbacks!.data(peer, data), () => {
      disconnect();
      if (invitation) callbacks!.close("room-unreachable");
      else callbacks!.leave(peer, "room-unreachable");
    });
    function relay(data: string) {
      if (links.get(peer) !== channel || data.length > MAX_MESSAGE) throw new Error("room-unreachable");
      const size = encoder.encode(data).length;
      if (size > MAX_MESSAGE || queuedBytes + size > 40 * MAX_MESSAGE || queuedFrames >= 4096) {
        throw new Error("room-unreachable");
      }
      queuedBytes += size;
      queuedFrames++;
      outbound = outbound.then(async () => {
        try {
          if (links.get(peer) !== channel) return;
          const body = JSON.stringify({ to: peer, seq: ++seq, data });
          const send = () => request(base + "/send", "POST", token, life.signal, body);
          try {
            await retry(life.signal, send);
          } catch (error) {
            if (invitation || !(error instanceof RoomError) || error.message !== "queue-full") throw error;
            // A stalled guest must not hold up the whole class. Retire that
            // guest, then let the service acknowledge this same sequence.
            await retry(life.signal, () => request(base + "/peers/" + peer, "DELETE", token, life.signal));
            await retry(life.signal, send);
          }
        } catch (error) {
          // The service consumes this sequence even if the recipient just left.
          if (error instanceof RoomError && error.message === "peer-gone" && !invitation) leave(peer);
          else failed(error);
        } finally {
          queuedBytes -= size;
          queuedFrames--;
        }
      });
    }
    links.set(peer, channel);
    callbacks!.join(peer, { send: text => channel.send(text), close: disconnect });
    channel.start();
  }
  async function poll() {
    let cursor = 0;
    while (!life.signal.aborted) {
      const { events } = await retry(life.signal, async () => {
        const response = await request(base + "/poll?after=" + cursor, "GET", token, life.signal);
        return response.json();
      });
      if (!Array.isArray(events) || events.length > 64) throw new RoomError("room-unreachable");
      for (const event of events as RoomEvent[]) {
        if (life.signal.aborted) return;
        if (event?.id !== cursor + 1 || !key(event.peer)) throw new RoomError("room-unreachable");
        if (event.kind === "join" && !invitation) join(event.peer);
        else if (event.kind === "leave" && !invitation) leave(event.peer);
        else if (event.kind === "data" && typeof event.data === "string" && event.data.length <= MAX_MESSAGE) {
          links.get(event.peer)?.receive(event.data);
        } else throw new RoomError("room-unreachable");
        cursor = event.id;
      }
    }
  }
  signal.addEventListener("abort", close, { once: true });
  if (signal.aborted) { close(); signal.throwIfAborted(); }
  return { id, invite, close, start(handlers) {
    if (callbacks || life.signal.aborted) throw new Error("room-gone");
    callbacks = handlers;
    if (invitation) join("host");
    void poll().catch(failed);
  } };
}
