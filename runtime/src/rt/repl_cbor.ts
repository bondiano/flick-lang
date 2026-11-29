// Self-contained RFC 8949 CBOR codec and 4-byte length-prefixed framing for
// the Flick REPL stdio session protocol (`flick:backend/session@0.1.0`).

export const PROTOCOL_VERSION = 1;
export const MAX_FRAME_BYTES = 64 * 1024 * 1024;

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });

class ByteWriter {
  private buf: Uint8Array = new Uint8Array(256);
  private len = 0;

  private ensure(extra: number): void {
    const need = this.len + extra;
    if (need <= this.buf.length) return;
    let next = this.buf.length * 2;
    while (next < need) next *= 2;
    const grown = new Uint8Array(next);
    grown.set(this.buf.subarray(0, this.len));
    this.buf = grown;
  }

  pushByte(b: number): void {
    this.ensure(1);
    this.buf[this.len++] = b & 0xff;
  }

  pushBytes(bytes: Uint8Array): void {
    this.ensure(bytes.length);
    this.buf.set(bytes, this.len);
    this.len += bytes.length;
  }

  pushTypeAndUint(major: number, n: number | bigint): void {
    const hi = (major & 0x07) << 5;
    if (typeof n === "number") {
      if (n < 24) {
        this.pushByte(hi | n);
      } else if (n <= 0xff) {
        this.ensure(2);
        this.buf[this.len++] = hi | 24;
        this.buf[this.len++] = n;
      } else if (n <= 0xffff) {
        this.ensure(3);
        this.buf[this.len++] = hi | 25;
        this.buf[this.len++] = (n >>> 8) & 0xff;
        this.buf[this.len++] = n & 0xff;
      } else if (n <= 0xffff_ffff) {
        this.ensure(5);
        this.buf[this.len++] = hi | 26;
        const view = new DataView(this.buf.buffer, this.buf.byteOffset + this.len, 4);
        view.setUint32(0, n, false);
        this.len += 4;
      } else {
        this.pushTypeAndUint(major, BigInt(n));
      }
      return;
    }
    if (n < 24n) {
      this.pushByte(hi | Number(n));
    } else if (n <= 0xffn) {
      this.pushTypeAndUint(major, Number(n));
    } else if (n <= 0xffffn) {
      this.pushTypeAndUint(major, Number(n));
    } else if (n <= 0xffff_ffffn) {
      this.pushTypeAndUint(major, Number(n));
    } else {
      this.ensure(9);
      this.buf[this.len++] = hi | 27;
      const view = new DataView(this.buf.buffer, this.buf.byteOffset + this.len, 8);
      view.setBigUint64(0, n, false);
      this.len += 8;
    }
  }

  pushFloat64(n: number): void {
    this.ensure(9);
    this.buf[this.len++] = 0xfb;
    const view = new DataView(this.buf.buffer, this.buf.byteOffset + this.len, 8);
    view.setFloat64(0, n, false);
    this.len += 8;
  }

  finish(): Uint8Array {
    return this.buf.slice(0, this.len);
  }
}

const writeValue = (out: ByteWriter, value: unknown): void => {
  if (value === null || value === undefined) {
    out.pushByte(0xf6);
    return;
  }
  if (typeof value === "boolean") {
    out.pushByte(value ? 0xf5 : 0xf4);
    return;
  }
  if (typeof value === "number") {
    if (Number.isInteger(value) && Number.isSafeInteger(value) && !Object.is(value, -0)) {
      if (value >= 0) out.pushTypeAndUint(0, value);
      else out.pushTypeAndUint(1, -1 - value);
    } else {
      out.pushFloat64(value);
    }
    return;
  }
  if (typeof value === "bigint") {
    if (value >= 0n) out.pushTypeAndUint(0, value);
    else out.pushTypeAndUint(1, -1n - value);
    return;
  }
  if (typeof value === "string") {
    const bytes = encoder.encode(value);
    out.pushTypeAndUint(3, bytes.length);
    out.pushBytes(bytes);
    return;
  }
  if (value instanceof Uint8Array) {
    out.pushTypeAndUint(2, value.length);
    out.pushBytes(value);
    return;
  }
  if (Array.isArray(value)) {
    out.pushTypeAndUint(4, value.length);
    for (const item of value) writeValue(out, item);
    return;
  }
  if (typeof value === "object") {
    const entries = Object.entries(value).filter(([, v]) => v !== undefined);
    out.pushTypeAndUint(5, entries.length);
    for (const [k, v] of entries) {
      writeValue(out, k);
      writeValue(out, v);
    }
    return;
  }
  throw new TypeError(`unsupported CBOR value type: ${typeof value}`);
};

/** Encodes a JavaScript value as RFC 8949 CBOR bytes. */
export const encodeCbor = (value: unknown): Uint8Array => {
  const writer = new ByteWriter();
  writeValue(writer, value);
  return writer.finish();
};

class ByteReader {
  private readonly bytes: Uint8Array;
  private readonly view: DataView;
  private offset = 0;

  constructor(bytes: Uint8Array) {
    this.bytes = bytes;
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }

  private need(n: number): void {
    if (this.offset + n > this.bytes.length) throw new RangeError("truncated CBOR input");
  }

  peekByte(): number {
    this.need(1);
    return this.bytes[this.offset] ?? 0;
  }

  readByte(): number {
    this.need(1);
    return this.bytes[this.offset++] ?? 0;
  }

  readArg(ai: number): number | bigint {
    if (ai < 24) return ai;
    if (ai === 24) return this.readByte();
    if (ai === 25) {
      this.need(2);
      const v = this.view.getUint16(this.offset, false);
      this.offset += 2;
      return v;
    }
    if (ai === 26) {
      this.need(4);
      const v = this.view.getUint32(this.offset, false);
      this.offset += 4;
      return v;
    }
    if (ai === 27) {
      this.need(8);
      const v = this.view.getBigUint64(this.offset, false);
      this.offset += 8;
      return v <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(v) : v;
    }
    throw new RangeError(`unsupported CBOR additional info ${ai}`);
  }

  readSlice(n: number): Uint8Array {
    this.need(n);
    const slice = this.bytes.subarray(this.offset, this.offset + n);
    this.offset += n;
    return slice;
  }

  readFloat32(): number {
    this.need(4);
    const v = this.view.getFloat32(this.offset, false);
    this.offset += 4;
    return v;
  }

  readFloat64(): number {
    this.need(8);
    const v = this.view.getFloat64(this.offset, false);
    this.offset += 8;
    return v;
  }
}

const decodeFloat16 = (bits: number): number => {
  const sign = bits & 0x8000 ? -1 : 1;
  const exp = (bits >>> 10) & 0x1f;
  const frac = bits & 0x3ff;
  if (exp === 0) return sign * Math.pow(2, -14) * (frac / 1024);
  if (exp === 31) return frac === 0 ? sign * Infinity : NaN;
  return sign * Math.pow(2, exp - 15) * (1 + frac / 1024);
};

const readValue = (r: ByteReader): unknown => {
  const initial = r.readByte();
  const major = initial >>> 5;
  const ai = initial & 0x1f;
  switch (major) {
    case 0:
      return r.readArg(ai);
    case 1: {
      const n = r.readArg(ai);
      return typeof n === "bigint" ? -1n - n : -1 - n;
    }
    case 2: {
      if (ai === 31) {
        const chunks: Array<Uint8Array> = [];
        let total = 0;
        while (r.peekByte() !== 0xff) {
          const part = readValue(r);
          if (!(part instanceof Uint8Array)) throw new TypeError("non-bytes in indefinite byte string");
          chunks.push(part);
          total += part.length;
        }
        r.readByte();
        const out = new Uint8Array(total);
        let at = 0;
        for (const c of chunks) {
          out.set(c, at);
          at += c.length;
        }
        return out;
      }
      return new Uint8Array(r.readSlice(Number(r.readArg(ai))));
    }
    case 3: {
      if (ai === 31) {
        let out = "";
        while (r.peekByte() !== 0xff) {
          const part = readValue(r);
          if (typeof part !== "string") throw new TypeError("non-text in indefinite text string");
          out += part;
        }
        r.readByte();
        return out;
      }
      return decoder.decode(r.readSlice(Number(r.readArg(ai))));
    }
    case 4: {
      const out: Array<unknown> = [];
      if (ai === 31) {
        while (r.peekByte() !== 0xff) out.push(readValue(r));
        r.readByte();
      } else {
        const count = Number(r.readArg(ai));
        for (let i = 0; i < count; i++) out.push(readValue(r));
      }
      return out;
    }
    case 5: {
      const out: Record<string, unknown> = {};
      if (ai === 31) {
        while (r.peekByte() !== 0xff) {
          const k = String(readValue(r));
          out[k] = readValue(r);
        }
        r.readByte();
      } else {
        const count = Number(r.readArg(ai));
        for (let i = 0; i < count; i++) {
          const k = String(readValue(r));
          out[k] = readValue(r);
        }
      }
      return out;
    }
    case 6: {
      r.readArg(ai);
      return readValue(r);
    }
    case 7: {
      if (ai === 20) return false;
      if (ai === 21) return true;
      if (ai === 22) return null;
      if (ai === 23) return undefined;
      if (ai === 25) return decodeFloat16(Number(r.readArg(25)));
      if (ai === 26) return r.readFloat32();
      if (ai === 27) return r.readFloat64();
      throw new RangeError(`unsupported CBOR simple/float value ${ai}`);
    }
    default:
      throw new RangeError(`invalid CBOR major type ${major}`);
  }
};

/** Decodes one CBOR value from `bytes`. */
export const decodeCbor = (bytes: Uint8Array): unknown => readValue(new ByteReader(bytes));

/** Encodes `message` as a 4-byte big-endian length-prefixed CBOR frame. */
export const encodeFrame = (message: unknown): Uint8Array => {
  const payload = encodeCbor(message);
  if (payload.length === 0 || payload.length > MAX_FRAME_BYTES) {
    throw new RangeError(`invalid session frame length ${payload.length}`);
  }
  const frame = new Uint8Array(4 + payload.length);
  const view = new DataView(frame.buffer);
  view.setUint32(0, payload.length, false);
  frame.set(payload, 4);
  return frame;
};

/** Incremental decoder for length-prefixed CBOR frames arriving over a stream. */
export class FrameReader {
  private buffer: Uint8Array = new Uint8Array(0);

  push(chunk: Uint8Array): Array<unknown> {
    const merged = new Uint8Array(this.buffer.length + chunk.length);
    merged.set(this.buffer);
    merged.set(chunk, this.buffer.length);
    this.buffer = merged;

    const frames: Array<unknown> = [];
    let offset = 0;
    while (this.buffer.length - offset >= 4) {
      const view = new DataView(this.buffer.buffer, this.buffer.byteOffset + offset, 4);
      const len = view.getUint32(0, false);
      if (len === 0 || len > MAX_FRAME_BYTES) {
        throw new RangeError(`invalid incoming session frame length ${len}`);
      }
      if (this.buffer.length - offset < 4 + len) break;
      const payload = this.buffer.subarray(offset + 4, offset + 4 + len);
      frames.push(decodeCbor(payload));
      offset += 4 + len;
    }
    if (offset > 0) this.buffer = this.buffer.slice(offset);
    return frames;
  }
}
