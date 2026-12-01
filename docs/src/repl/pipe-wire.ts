import { PIPE_ORIGIN } from "./room-invite.ts";

export { PIPE_ORIGIN };

export interface PipeRoomInfo { id: string; invite: string }
export interface PipeIdentity { publicKey: string; privateKey: CryptoKey }
export interface PipeKeys {
  url(label: string): Promise<string>;
  seal(label: string, text: string): Promise<Uint8Array<ArrayBuffer>>;
  open(label: string, bytes: Uint8Array<ArrayBuffer>): Promise<string>;
}

const limit = 7 * 1024 * 1024;
const ivLength = 12;
const overhead = ivLength + 16;
const receiptLimit = 2048;
const success = "[INFO] All receiver(s) was/were received successfully.";
const version = "flick-classroom-pipe/1";
const ecdh = { name: "ECDH", namedCurve: "P-256" };
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

function encodeKey(bytes: Uint8Array): string {
  return btoa(String.fromCharCode(...bytes)).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}

function decodeKey(text: string, publicKey: boolean): Uint8Array<ArrayBuffer> {
  const size = publicKey ? 87 : 32;
  if (typeof text !== "string" || text.length !== size || !/^[A-Za-z0-9_-]+$/.test(text)) throw new Error("pipe-invalid");
  const bytes = Uint8Array.from(atob(text.replaceAll("-", "+").replaceAll("_", "/")), c => c.charCodeAt(0));
  if (encodeKey(bytes) !== text || (publicKey && bytes[0] !== 4)) throw new Error("pipe-invalid");
  return bytes;
}

export const newPipeSecret = (): string => encodeKey(crypto.getRandomValues(new Uint8Array(24)));

export async function createPipeIdentity(): Promise<PipeIdentity> {
  const keys = await crypto.subtle.generateKey(ecdh, false, ["deriveBits"]);
  const raw = await crypto.subtle.exportKey("raw", keys.publicKey);
  return { publicKey: encodeKey(new Uint8Array(raw)), privateKey: keys.privateKey };
}

// A distinct HKDF context separates the admission mailbox from each host/guest
// pair. Encryption and mailbox addressing derive independent nonextractable keys.
async function derive(secret: Uint8Array<ArrayBuffer>, salt: Uint8Array<ArrayBuffer>, context: string): Promise<PipeKeys> {
  const material = await crypto.subtle.importKey("raw", secret, "HKDF", false, ["deriveKey"]);
  const params = (purpose: string) => ({
    name: "HKDF", hash: "SHA-256", salt, info: encoder.encode(version + "/" + context + "/" + purpose),
  });
  const [cipher, routes] = await Promise.all([
    crypto.subtle.deriveKey(params("cipher"), material, { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]),
    crypto.subtle.deriveKey(params("routes"), material, { name: "HMAC", hash: "SHA-256", length: 256 }, false, ["sign"]),
  ]);
  return {
    async url(label) {
      const digest = await crypto.subtle.sign("HMAC", routes, encoder.encode(label));
      return PIPE_ORIGIN + "/flick-repl-v1/" + encodeKey(new Uint8Array(digest));
    },
    async seal(label, text) {
      if (text.length > limit - overhead) throw new Error("pipe-invalid");
      const plain = encoder.encode(text);
      if (plain.length > limit - overhead) throw new Error("pipe-invalid");
      const iv = crypto.getRandomValues(new Uint8Array(ivLength));
      const data = await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: encoder.encode(label) }, cipher, plain);
      const packet = new Uint8Array(iv.length + data.byteLength);
      packet.set(iv);
      packet.set(new Uint8Array(data), iv.length);
      return packet;
    },
    async open(label, bytes) {
      if (bytes.length < overhead || bytes.length > limit) throw new Error("pipe-invalid");
      try {
        const iv = bytes.subarray(0, ivLength);
        const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv, additionalData: encoder.encode(label) },
          cipher, bytes.subarray(ivLength));
        return decoder.decode(plain);
      } catch {
        throw new Error("pipe-invalid");
      }
    },
  };
}

export async function makeAdmissionKeys(room: PipeRoomInfo): Promise<PipeKeys> {
  return derive(decodeKey(room.invite, false), decodeKey(room.id, true), "admission");
}

export async function makePeerKeys(own: PipeIdentity, remotePublic: string, room: PipeRoomInfo,
  guestPublic: string): Promise<PipeKeys> {
  if (room.id === guestPublic || !(own.publicKey === room.id && remotePublic === guestPublic
    || own.publicKey === guestPublic && remotePublic === room.id)) throw new Error("pipe-invalid");
  try {
    const remote = await crypto.subtle.importKey("raw", decodeKey(remotePublic, true), ecdh, false, []);
    const secret = await crypto.subtle.deriveBits({ name: "ECDH", public: remote }, own.privateKey, 256);
    return await derive(new Uint8Array(secret), decodeKey(room.invite, false), "peer/" + room.id + "/" + guestPublic);
  } catch {
    throw new Error("pipe-invalid");
  }
}

async function boundedBody(response: Response, maxBytes: number): Promise<Uint8Array<ArrayBuffer>> {
  if (!response.body) return new Uint8Array();
  const reader = response.body.getReader();
  try {
    if (Number(response.headers.get("content-length")) > maxBytes) throw new Error("pipe-invalid");
    let bytes = new Uint8Array(0);
    let used = 0;
    for (;;) {
      const { value, done } = await reader.read();
      if (done) return bytes.subarray(0, used);
      const needed = used + value.length;
      if (needed > maxBytes) throw new Error("pipe-invalid");
      if (needed > bytes.length) {
        const next = new Uint8Array(Math.min(maxBytes, Math.max(256, bytes.length * 2, needed)));
        next.set(bytes);
        bytes = next;
      }
      bytes.set(value, used);
      used = needed;
    }
  } catch (error) {
    void reader.cancel().catch(() => {});
    throw error;
  } finally {
    reader.releaseLock();
  }
}

async function request(url: string, signal: AbortSignal, maxBytes: number, body?: Uint8Array<ArrayBuffer>) {
  signal.throwIfAborted();
  try {
    const res = await fetch(url, { method: body ? "POST" : "GET", body, signal, credentials: "omit",
      cache: "no-store", referrerPolicy: "no-referrer", redirect: "error" });
    if (res.ok) return await boundedBody(res, maxBytes);
    if (res.status !== 400) {
      void res.body?.cancel().catch(() => {});
      if (res.status === 409 || res.status === 429) throw new Error("pipe-busy");
    } else {
      // Piping v1.12 uses 400 for a second reader/writer on an occupied path.
      const errorBody = await boundedBody(res, receiptLimit).catch(() => new Uint8Array());
      signal.throwIfAborted();
      if (/established already|Another sender has been connected|number of receivers has reached limits/
        .test(decoder.decode(errorBody))) throw new Error("pipe-busy");
    }
  } catch (error) {
    signal.throwIfAborted();
    if (error instanceof Error && (error.message === "pipe-busy" || error.message === "pipe-invalid")) throw error;
  }
  throw new Error("pipe-unreachable");
}

export async function readPipe(keys: PipeKeys, label: string, signal: AbortSignal, maxBytes = limit): Promise<string> {
  signal.throwIfAborted();
  if (!Number.isSafeInteger(maxBytes) || maxBytes <= 0) throw new Error("pipe-invalid");
  const bytes = await request(await keys.url(label), signal, Math.min(maxBytes, limit));
  signal.throwIfAborted();
  const plain = await keys.open(label, bytes);
  signal.throwIfAborted();
  return plain;
}

export async function writePipe(keys: PipeKeys, label: string, text: string, signal: AbortSignal): Promise<void> {
  signal.throwIfAborted();
  const [url, sealed] = await Promise.all([keys.url(label), keys.seal(label, text)]);
  const receipt = new TextDecoder().decode(await request(url, signal, receiptLimit, sealed)).trimEnd();
  signal.throwIfAborted();
  if (receipt.split("\n").at(-1) !== success || receipt.includes("[ERROR]")) throw new Error("pipe-unreachable");
}
