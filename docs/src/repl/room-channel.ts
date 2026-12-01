import { PeerTransport } from "./peer-transport.ts";

type Direct = Pick<PeerTransport, "offer" | "answer" | "accept" | "send" | "close">;
type DirectFactory = (callbacks: ConstructorParameters<typeof PeerTransport>[0]) => Direct;
const MAX_FRAME = 1024 * 1024;
const encoder = new TextEncoder();

// Both routes share one sequence in each direction. The receiver acknowledges
// contiguous direct frames; unacknowledged frames replay in order over HTTPS.
export class RoomChannel {
  private direct?: Direct;
  private ready = false;
  private relayAvailable = true;
  private closed = false;
  private sent = 0;
  private received = 0;
  private readonly pending = new Map<number, string>();
  private pendingSize = 0;
  private timer?: ReturnType<typeof setTimeout>;
  private signalStarted = false;
  private readonly hosting: boolean;
  private readonly relay: (frame: string) => void;
  private readonly deliver: (data: string) => void;
  private readonly failure: () => void;

  constructor(hosting: boolean, relay: (frame: string) => void, deliver: (data: string) => void,
    failure: () => void, factory?: DirectFactory) {
    this.hosting = hosting;
    this.relay = relay;
    this.deliver = deliver;
    this.failure = failure;
    if (!factory && typeof RTCPeerConnection === "undefined") return;
    this.direct = (factory ?? (handlers => new PeerTransport(handlers)))({
      open: () => { if (!this.closed && this.direct) this.ready = true; },
      close: () => this.fallback(),
      message: frame => this.read(frame, true),
    });
  }

  start() {
    if (this.hosting && this.direct) this.signal("o", this.direct.offer());
  }

  private signal(prefix: string, operation: Promise<string>) {
    void operation.then(code => {
      if (this.direct && !this.closed) this.relay(prefix + code);
    }).catch(() => this.fallback());
  }

  receive(frame: string) { this.read(frame, false); }

  relayUnavailable() {
    this.relayAvailable = false;
    if (!this.closed && !this.ready) this.failWithoutRelay();
  }

  private failWithoutRelay() {
    this.close();
    this.failure();
  }

  private read(frame: string, direct: boolean) {
    if (this.closed || (direct && !this.direct)) return;
    const type = frame[0];
    if (!direct && (type === "o" || type === "s")) {
      if (!this.direct || this.signalStarted || (type === "s") !== this.hosting) return;
      this.signalStarted = true;
      if (type === "o") this.signal("s", this.direct.answer(frame.slice(1)));
      else void this.direct.accept(frame.slice(1)).catch(() => this.fallback());
      return;
    }
    const header = /^(d|a)([1-9]\d{0,15})\n/.exec(frame);
    const seq = Number(header?.[2]);
    if (!header || !Number.isSafeInteger(seq)) return this.failure();
    if (header[1] === "a") {
      const confirmed = this.pending.get(seq);
      if (direct && confirmed !== undefined) {
        this.pending.delete(seq);
        this.pendingSize -= confirmed.length;
        if (!this.pending.size) clearTimeout(this.timer);
      }
      return;
    }
    if (seq > this.received + 1) {
      // A direct frame can overtake an older frame in a pending HTTPS poll.
      // Drop it without acknowledgement; the sender will replay via the room.
      if (!direct) this.failure();
      return;
    }
    if (seq === this.received + 1) {
      this.received = seq;
      this.deliver(frame.slice(header[0].length));
    }
    if (direct && this.direct) {
      try { this.direct.send("a" + seq + "\n"); } catch { this.fallback(); }
    }
  }

  send(data: string) {
    if (this.closed) throw new Error("room-gone");
    const seq = this.sent + 1;
    const frame = "d" + seq + "\n" + data;
    if (frame.length > MAX_FRAME || encoder.encode(frame).length > MAX_FRAME) throw new Error("room-unreachable");
    this.sent = seq;
    if (this.pending.size >= 32 || this.pendingSize + frame.length > MAX_FRAME) this.fallback();
    if (!this.ready || !this.direct) {
      if (!this.relayAvailable) throw new Error("room-unreachable");
      this.relay(frame);
      return;
    }
    this.pending.set(seq, frame);
    this.pendingSize += frame.length;
    if (this.pending.size === 1) this.timer = setTimeout(() => this.fallback(), 2500);
    try { this.direct.send(frame); } catch { this.fallback(); }
  }

  private fallback() {
    if (!this.direct || this.closed) return;
    if (!this.relayAvailable) return this.failWithoutRelay();
    const direct = this.direct;
    this.direct = undefined;
    this.ready = false;
    direct.close();
    clearTimeout(this.timer);
    try {
      for (const frame of this.pending.values()) this.relay(frame);
    } catch { this.failure(); }
    this.pending.clear();
    this.pendingSize = 0;
  }

  close() {
    this.closed = true;
    clearTimeout(this.timer);
    this.direct?.close();
    this.direct = undefined;
    this.pending.clear();
  }
}
