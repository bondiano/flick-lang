import { item } from "../internal.ts";
import { err, none, ok, some, type Option, type Result } from "./data.ts";
import { usage } from "../usage.ts";

const emptyData = /*#__PURE__*/ new Uint8Array(0);
const utf8Encoder = /*#__PURE__*/ new TextEncoder();
const utf8Decoder = /*#__PURE__*/ new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

const hostView = (value: unknown): Uint8Array | DataView => {
  // by name and not by `instanceof`: an array of another realm is one too
  const name = ArrayBuffer.isView(value) ? Object.prototype.toString.call(value) : "";
  if (name !== "[object Uint8Array]" && name !== "[object DataView]") throw new TypeError("`Bytes` come from a `Uint8Array` or a `DataView`");
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- its name says which it is
  return value as Uint8Array | DataView;
};

/** Packed storage owned by the runtime. A slice may share that storage. */
class PackedBytes {
  #data = emptyData;

  static readonly empty = /*#__PURE__*/ new PackedBytes();

  /** Storage made here from a list or a text. */
  static #copied(data: Uint8Array<ArrayBuffer>): PackedBytes {
    if (data.length > 0) usage.blocks += 1;
    usage.copies += 1;
    return PackedBytes.#owned(data);
  }

  /** Takes ownership of storage allocated by this module. */
  static #owned(data: Uint8Array<ArrayBuffer>): PackedBytes {
    if (data.length === 0) return PackedBytes.empty;
    const value = new PackedBytes();
    value.#data = data;
    return value;
  }

  static length(this: void, value: PackedBytes): number {
    return value.#data.length;
  }

  static get(this: void, index: number, value: PackedBytes): Option<number> {
    const byte = value.#data[index];
    return byte === undefined ? none : some(byte);
  }

  static slice(this: void, start: number, end: number, value: PackedBytes): Option<PackedBytes> {
    if (!Number.isInteger(start) || !Number.isInteger(end) || start < 0 || start > end || end > value.#data.length) {
      return none;
    }
    if (start === end) return some(PackedBytes.empty);
    usage.views += 1;
    return some(PackedBytes.#owned(value.#data.subarray(start, end)));
  }

  static fromList(this: void, list: ReadonlyArray<number>): Result<PackedBytes, readonly [number, number]> {
    const data = new Uint8Array(list.length);
    for (let index = 0; index < data.length; index++) {
      const byte = item(list, index);
      if (!Number.isInteger(byte) || byte < 0 || byte > 255) return err([index, byte]);
      data[index] = byte;
    }
    return ok(PackedBytes.#copied(data));
  }

  static toList(this: void, value: PackedBytes): Array<number> {
    usage.copies += 1;
    return Array.from(value.#data);
  }

  static encodeUtf8(this: void, text: string): PackedBytes {
    return PackedBytes.#copied(utf8Encoder.encode(text));
  }

  static decodeUtf8(this: void, value: PackedBytes): Option<string> {
    usage.copies += 1;
    try { return some(utf8Decoder.decode(value.#data)); }
    catch { return none; }
  }

  static encodeBase64Url(this: void, value: PackedBytes): string {
    const data = value.#data;
    usage.copies += 1;
    // Bound the number of arguments to fromCharCode for large byte strings.
    const chunkSize = 8192;
    let binary = "";
    for (let offset = 0; offset < data.length; offset += chunkSize) {
      binary += String.fromCharCode(...data.subarray(offset, offset + chunkSize));
    }
    return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
  }

  static decodeBase64Url(this: void, text: string): Option<PackedBytes> {
    if (!/^[\w-]*={0,2}$/.test(text) || text.length % 4 === 1) return none;
    try {
      const binary = atob(text.replaceAll("-", "+").replaceAll("_", "/"));
      return some(PackedBytes.#copied(Uint8Array.from(binary, (char) => char.charCodeAt(0))));
    } catch { return none; }
  }

  /** The bytes in an array of the host's own, over no other byte. */
  static toHost(this: void, value: PackedBytes): Uint8Array<ArrayBuffer> {
    usage.copies += 1;
    return value.#data.slice();
  }

  /** The visible bytes of what a host gave, which may write to its own later. */
  static fromHost(this: void, value: unknown): PackedBytes {
    const view = hostView(value);
    let data: Uint8Array<ArrayBuffer>;
    try {
      // both throw for a view whose buffer is detached or no longer reaches
      // its end, where a length of 0 would pass for no bytes
      data = new Uint8Array("getUint8" in view ? new Uint8Array(view.buffer, view.byteOffset, view.byteLength) : view);
    } catch {
      throw new TypeError("the bytes of the host are gone: their buffer was detached or cut off");
    }
    return PackedBytes.#copied(data);
  }

  static equalConstantTime(this: void, left: PackedBytes, right: PackedBytes): boolean {
    const a = left.#data;
    const b = right.#data;
    if (a.length !== b.length) return false;
    let difference = 0;
    for (let index = 0; index < a.length; index++) {
      difference |= (a[index] ?? 0) ^ (b[index] ?? 0);
    }
    return difference === 0;
  }

  ["~effect/Equal"](other: unknown): boolean {
    return other instanceof PackedBytes && PackedBytes.equalConstantTime(this, other);
  }

  ["~effect/Hash"](): number {
    return this.#data.length;
  }
}

export const bytesEmpty = PackedBytes.empty;
export const bytesLength = PackedBytes.length;
export const bytesGet = PackedBytes.get;
export const bytesSlice = PackedBytes.slice;
export const bytesFromList = PackedBytes.fromList;
export const bytesToList = PackedBytes.toList;
export const bytesEncodeUtf8 = PackedBytes.encodeUtf8;
export const bytesDecodeUtf8 = PackedBytes.decodeUtf8;
export const bytesEncodeBase64Url = PackedBytes.encodeBase64Url;
export const bytesDecodeBase64Url = PackedBytes.decodeBase64Url;
export const bytesEqualConstantTime = PackedBytes.equalConstantTime;
export const bytesToHost = PackedBytes.toHost;
export const bytesFromHost = PackedBytes.fromHost;
