// One manually paired WebRTC data channel. Only the two participants exchange SDP.
const PROTOCOL = "flick-repl/1";
const CODE_PREFIX = PROTOCOL + ".";
const READY = PROTOCOL + "/ready";
const MAX_CODE = 64 * 1024;
const MAX_MESSAGE = 1024 * 1024;
const PACKET = 16 * 1024;
const NO_DIRECT_ROUTE = "no-direct-route";
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

type Kind = "offer" | "answer";
interface Signal {
  type: Kind;
  id: string;
  sdp: string;
  confirmOpen?: boolean;
}

interface Callbacks {
  open(): void;
  message(text: string): void;
  close(reason: string): void;
}

function readCode(code: string, type: Kind): Signal {
  const invalid = new Error("Invalid Flick REPL " + type + " code.");
  if (code.length > MAX_CODE) throw invalid;
  const text = code.trim();
  if (!text.startsWith(CODE_PREFIX)) throw invalid;
  let value: Partial<Signal> | null;
  try {
    const binary = atob(text.slice(CODE_PREFIX.length).replaceAll("-", "+").replaceAll("_", "/"));
    value = JSON.parse(decoder.decode(Uint8Array.from(binary, c => c.charCodeAt(0))));
  } catch {
    throw invalid;
  }
  if (value?.type !== type || typeof value.id !== "string" || !/^[0-9a-f]{32}$/.test(value.id)
    || typeof value.sdp !== "string") throw invalid;
  const media = value.sdp.match(/^m=[^\r\n]*/gm);
  if (media?.length !== 1 || !media[0]!.startsWith("m=application ")) throw invalid;
  return { type, id: value.id, sdp: value.sdp, confirmOpen: value.confirmOpen === true };
}

function writeCode(signal: Signal): string {
  const bytes = encoder.encode(JSON.stringify(signal));
  const binary = Array.from(bytes, c => String.fromCharCode(c)).join("");
  const code = CODE_PREFIX + btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
  if (code.length > MAX_CODE) throw new Error("The connection code exceeds 64 KiB.");
  return code;
}

export class PeerTransport {
  private readonly callbacks: Callbacks;
  private readonly life = new AbortController();
  private pc?: RTCPeerConnection;
  private channel?: RTCDataChannel;
  private offerId?: string;
  private accepting = false;
  private opened = false;
  private confirmOpen: boolean;
  private timer?: ReturnType<typeof setTimeout>;
  private incoming?: Uint8Array;
  private received = 0;

  constructor(callbacks: Callbacks, { confirmOpen = false }: { confirmOpen?: boolean } = {}) {
    this.callbacks = callbacks;
    this.confirmOpen = confirmOpen;
  }

  private deadline(ms: number, reason: string): void {
    clearTimeout(this.timer);
    this.timer = setTimeout(() => this.fail(reason), ms);
  }

  private start(): RTCPeerConnection {
    if (this.pc || this.life.signal.aborted) throw new Error("This invitation is no longer available.");
    if (typeof RTCPeerConnection === "undefined") throw new Error("WebRTC is unavailable in this browser.");
    const pc = new RTCPeerConnection({ iceServers: [{ urls: "stun:stun.cloudflare.com:3478" }] });
    this.pc = pc;
    pc.addEventListener("datachannel", event => this.attach(event.channel), { signal: this.life.signal });
    this.deadline(180_000, "The connection invitation expired.");
    pc.addEventListener("connectionstatechange", () => {
      if (pc.connectionState === "failed" || pc.connectionState === "closed") {
        this.fail(this.disconnectReason());
      } else if (pc.connectionState === "disconnected") {
        this.deadline(15_000, this.disconnectReason());
      } else if (pc.connectionState === "connected" && this.opened) {
        clearTimeout(this.timer);
      }
    }, { signal: this.life.signal });
    return pc;
  }

  // A browser may abandon a pending SDP operation when the connection closes.
  private async whileOpen<T>(operation: Promise<T>): Promise<T> {
    const signal = this.life.signal;
    const { promise, reject } = Promise.withResolvers<never>();
    const cancel = () => reject(new Error("The connection was closed."));
    signal.addEventListener("abort", cancel, { once: true });
    if (signal.aborted) cancel();
    try {
      return await Promise.race([operation, promise]);
    } finally {
      signal.removeEventListener("abort", cancel);
    }
  }

  private async localCode(pc: RTCPeerConnection, type: Kind, id: string): Promise<string> {
    // Implicit local description creates the offer/answer for the current signaling state.
    await pc.setLocalDescription();
    if (pc.iceGatheringState !== "complete") {
      const { promise, resolve } = Promise.withResolvers<void>();
      const gathered = () => { if (pc.iceGatheringState === "complete") resolve(); };
      pc.addEventListener("icegatheringstatechange", gathered);
      // A blocked STUN server must still allow the available LAN candidates to pair.
      const timeout = setTimeout(resolve, 5_000);
      try {
        await this.whileOpen(promise);
      } finally {
        clearTimeout(timeout);
        pc.removeEventListener("icegatheringstatechange", gathered);
      }
    }
    const sdp = pc.localDescription?.sdp;
    if (!sdp || !/^a=candidate:/m.test(sdp)) throw new Error(NO_DIRECT_ROUTE);
    return writeCode({ type, id, sdp, ...(this.confirmOpen && { confirmOpen: true }) });
  }

  async offer(): Promise<string> {
    const pc = this.start();
    try {
      const id = Array.from(crypto.getRandomValues(new Uint8Array(16)), n => n.toString(16).padStart(2, "0")).join("");
      this.offerId = id;
      this.attach(pc.createDataChannel(PROTOCOL, { ordered: true }));
      return await this.whileOpen(this.localCode(pc, "offer", id));
    } catch (error) {
      this.close();
      throw error;
    }
  }

  async answer(code: string): Promise<string> {
    const offer = readCode(code, "offer");
    const pc = this.start();
    this.confirmOpen &&= offer.confirmOpen === true;
    try {
      await this.whileOpen(pc.setRemoteDescription(offer));
      return await this.whileOpen(this.localCode(pc, "answer", offer.id));
    } catch (error) {
      this.close();
      throw error;
    }
  }

  async accept(code: string): Promise<void> {
    const answer = readCode(code, "answer");
    const pc = this.pc;
    if (!pc || !this.offerId || this.accepting || pc.signalingState !== "have-local-offer") {
      throw new Error("Create an invitation before accepting an answer.");
    }
    if (answer.id !== this.offerId) throw new Error("This answer belongs to a different invitation.");
    this.confirmOpen &&= answer.confirmOpen === true;
    this.accepting = true;
    try {
      await this.whileOpen(pc.setRemoteDescription(answer));
      if (!this.life.signal.aborted && !this.opened) {
        this.deadline(30_000, NO_DIRECT_ROUTE);
      }
    } finally {
      this.accepting = false;
    }
  }

  private attach(channel: RTCDataChannel): void {
    if (this.channel || channel.label !== PROTOCOL || !channel.ordered
      || channel.maxPacketLifeTime !== null || channel.maxRetransmits !== null) {
      channel.close();
      return;
    }
    this.channel = channel;
    channel.binaryType = "arraybuffer";
    const options = { signal: this.life.signal };
    const announce = () => {
      if (this.opened) return;
      this.opened = true;
      clearTimeout(this.timer);
      this.callbacks.open();
    };
    // A native channel can send before its peer can receive. The later opener's
    // marker reaches the earlier opener, whose reply precedes any session data.
    const sendReady = () => {
      try { channel.send(READY); return true; }
      catch { this.fail("Sending the peer message failed."); return false; }
    };
    let advertised = false;
    const open = () => {
      if (!this.confirmOpen) announce();
      else if (!advertised && !this.opened) {
        advertised = true;
        sendReady();
      }
    };
    channel.addEventListener("open", open, options);
    channel.addEventListener("close", () => this.fail(this.disconnectReason()), options);
    channel.addEventListener("error", () => this.fail(this.disconnectReason()), options);
    channel.addEventListener("message", e => {
      if (this.confirmOpen && e.data === READY) {
        if (!this.opened && sendReady()) announce();
        return;
      }
      let text: string | undefined;
      try {
        if (this.confirmOpen && !this.opened) throw new Error("peer not ready");
        text = this.receive(e.data);
      } catch {
        this.fail("Invalid message from the peer.");
        return;
      }
      if (text !== undefined) this.callbacks.message(text);
    }, options);
    if (channel.readyState === "open") open();
  }

  // The first four bytes give the UTF-8 byte length. Subsequent ordered packets
  // fill that one bounded allocation, including when a Unicode character spans packets.
  private receive(data: unknown): string | undefined {
    if (!(data instanceof ArrayBuffer) || !data.byteLength || data.byteLength > PACKET) throw new Error("packet");
    let payload = new Uint8Array(data);
    if (!this.incoming) {
      const size = new DataView(data).getUint32(0);
      if (size > MAX_MESSAGE) throw new Error("length");
      this.incoming = new Uint8Array(size);
      this.received = 0;
      payload = payload.subarray(4);
    }
    this.incoming.set(payload, this.received);
    this.received += payload.length;
    if (this.received !== this.incoming.length) return undefined;
    const text = decoder.decode(this.incoming);
    this.incoming = undefined;
    return text;
  }

  send(text: string): void {
    const channel = this.channel;
    if (channel?.readyState !== "open" || (this.confirmOpen && !this.opened)) throw new Error("The peer is not connected.");
    if (text.length > MAX_MESSAGE) throw new Error("Peer messages are limited to 1 MiB.");
    const payload = encoder.encode(text);
    if (payload.length > MAX_MESSAGE) throw new Error("Peer messages are limited to 1 MiB.");
    if (channel.bufferedAmount + payload.length + 4 > 2 * (MAX_MESSAGE + 4)) {
      throw new Error("The peer send buffer is full.");
    }
    const packetSize = Math.min(PACKET, this.pc?.sctp?.maxMessageSize || PACKET);
    if (packetSize < 4) throw new Error("The peer's data channel packet limit is too small.");
    const frame = new Uint8Array(4 + payload.length);
    new DataView(frame.buffer).setUint32(0, payload.length);
    frame.set(payload, 4);
    try {
      for (let at = 0; at < frame.length; at += packetSize) channel.send(frame.subarray(at, at + packetSize));
    } catch (error) {
      this.fail("Sending the peer message failed.");
      throw error;
    }
  }

  private disconnectReason(): string {
    return this.opened ? "The peer disconnected." : NO_DIRECT_ROUTE;
  }

  private fail(reason: string): void {
    if (this.life.signal.aborted) return;
    this.close();
    this.callbacks.close(reason);
  }

  close(): void {
    this.life.abort();
    clearTimeout(this.timer);
    this.channel?.close();
    this.pc?.close();
    this.incoming = undefined;
  }
}
