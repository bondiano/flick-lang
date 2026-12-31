// `Js.Buffer`: an `ArrayBuffer` whose one owner is the program. The value is
// the buffer itself, and only a loan makes a view of it.
import { ArenaBuffer } from "./Arena.ts";
import { bytesFromHost, bytesToHost } from "./bytes.ts";
import { type Loan, MOVED, loanView } from "./host_loan.ts";
import { usage } from "../usage.ts";

type Bytes = Parameters<typeof bytesToHost>[0];

/** What memory is handed to: a `Worker`, a `MessagePort` or a worker's own scope. */
interface Port {
  readonly postMessage: (message: unknown, transfer: ReadonlyArray<ArrayBuffer>) => void;
}

export const jsBufferMake = (size: number): ArrayBuffer => {
  // the constructor drops a fraction
  if (!Number.isSafeInteger(size) || size < 0) throw new RangeError(`a buffer cannot have ${size} bytes`);
  const buffer = new ArrayBuffer(size);
  usage.blocks += 1;
  return buffer;
};
export const jsBufferLength = (buffer: ArrayBuffer): number => buffer.byteLength;
export const jsBufferCopy = (buffer: ArrayBuffer): ArrayBuffer => {
  usage.blocks += 1;
  usage.copies += 1;
  return buffer.slice(0);
};
export const jsBufferOfBytes = (bytes: Bytes): ArrayBuffer => {
  // the copy itself is counted there
  usage.blocks += 1;
  return bytesToHost(bytes).buffer;
};
export const jsBufferToBytes = (buffer: ArrayBuffer): Bytes => bytesFromHost(new Uint8Array(buffer));
export const jsBufferCopyRange = (loan: Loan): Bytes => bytesFromHost(loanView(loan));

/** The elements of `slot` from `start`, as many as `buffer` has bytes. */
const partOf = (buffer: ArrayBuffer, slot: ArenaBuffer, start: number): Uint8Array | undefined => {
  const count = buffer.byteLength;
  if (!Number.isSafeInteger(start) || start < 0 || start + count > slot.count) return undefined;
  if (count === 0) return new Uint8Array(0);
  const items = slot.at(start);
  const first = slot.first + start;
  return items instanceof Uint8Array ? items.subarray(first, first + count) : undefined;
};

const copy = (from: Uint8Array | undefined, to: Uint8Array | undefined): boolean => {
  if (from === undefined || to === undefined) return false;
  to.set(from);
  usage.copies += 1;
  return true;
};

export const jsBufferCopyFrom = (buffer: ArrayBuffer, slot: ArenaBuffer, start: number): boolean =>
  copy(partOf(buffer, slot, start), new Uint8Array(buffer));
export const jsBufferCopyTo = (buffer: ArrayBuffer, slot: ArenaBuffer, start: number): boolean =>
  copy(new Uint8Array(buffer), partOf(buffer, slot, start));

/** Lends all of `buffer` to `body`. */
export const jsBufferLend = <A>(buffer: ArrayBuffer, body: (slot: ArenaBuffer) => A): A => {
  usage.views += 1;
  const result = body(new ArenaBuffer(new Uint8Array(buffer), 0, buffer.byteLength));
  if (buffer.detached) throw new Error(MOVED);
  return result;
};

const isBuffer = (value: unknown): value is ArrayBuffer =>
  // by name: a buffer of another realm is one too
  Object.prototype.toString.call(value) === "[object ArrayBuffer]";

/** The memory of `value` in a buffer nobody else has, or a throw that leaves the host's as it was. */
export const jsBufferAdopt = (value: unknown): ArrayBuffer => {
  const view = ArrayBuffer.isView(value) ? value : undefined;
  const buffer: unknown = view === undefined ? value : view.buffer;
  if (!isBuffer(buffer)) throw new TypeError("only an `ArrayBuffer`, or a view of one, can change its owner");
  if (buffer.detached) throw new TypeError("the `ArrayBuffer` has been detached already");
  if (view !== undefined && view.byteLength !== buffer.byteLength) {
    throw new TypeError(`the view has ${view.byteLength} of the ${buffer.byteLength} bytes of its buffer`);
  }
  try {
    return buffer.transferToFixedLength();
  } catch (cause) {
    throw new TypeError("the host does not move this memory", { cause });
  }
};

/** Posts the memory of `buffer`, or gives it back with why the host refused. */
export const jsBufferTransfer = (port: unknown, buffer: ArrayBuffer): readonly [unknown, ArrayBuffer] | null => {
  try {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- a value without the method throws here
    (port as Port).postMessage(buffer, [buffer]);
    return null;
  } catch (error) {
    // a host that took the memory and then failed has left nothing to give back
    if (buffer.detached) throw error;
    return [error, buffer];
  }
};
