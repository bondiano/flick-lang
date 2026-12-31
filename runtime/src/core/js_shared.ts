// `Js.Shared`: `Int` cells that the workers of a host have at once. `Atomics` on
// 32-bit cells are lock-free on every host, and all agents see them in one order.
type Cells = Int32Array<SharedArrayBuffer>;

/** What a message is sent to: a `Worker`, a `MessagePort` or a worker's own scope. */
interface Port {
  readonly postMessage: (message: unknown) => void;
}

/** The brand of `value`, which a value of another realm has too. */
const brand = (value: unknown): string => Object.prototype.toString.call(value);
const isShared = (value: unknown): value is SharedArrayBuffer => brand(value) === "[object SharedArrayBuffer]";

export const jsSharedMake = (count: number): Cells => {
  if (typeof SharedArrayBuffer === "undefined") {
    throw new Error(
      "this host has no shared memory; a browser gives it to a page served with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`",
    );
  }
  if (!Number.isSafeInteger(count) || count < 0) throw new RangeError(`there cannot be ${count} cells`);
  return new Int32Array(new SharedArrayBuffer(count * Int32Array.BYTES_PER_ELEMENT));
};

export const jsSharedAdopt = (value: unknown): Cells => {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the brand says so
  const view = brand(value) === "[object Int32Array]" ? (value as Int32Array) : undefined;
  const memory: unknown = view === undefined ? value : view.buffer;
  if (!isShared(memory)) {
    throw new TypeError("only a `SharedArrayBuffer`, or an `Int32Array` over one, has cells that workers share");
  }
  // a length of its own: memory that grows later has no more cells here
  const count = view === undefined ? memory.byteLength / Int32Array.BYTES_PER_ELEMENT : view.length;
  if (!Number.isInteger(count)) throw new TypeError(`${memory.byteLength} bytes are no whole number of cells`);
  return new Int32Array(memory, view?.byteOffset ?? 0, count);
};

export const jsSharedPost = (port: unknown, cells: Cells): void => {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion, unicorn/require-post-message-target-origin -- a value without the method throws here, and only a window has an origin
  (port as Port).postMessage(cells);
};

export const jsSharedSize = (cells: Cells): number => cells.length;
export const jsSharedLoad = (cells: Cells, index: number): number => Atomics.load(cells, index);
export const jsSharedStore = (cells: Cells, index: number, value: number): void => {
  Atomics.store(cells, index, value);
};
export const jsSharedSwap = (cells: Cells, index: number, value: number): number =>
  Atomics.exchange(cells, index, value);
export const jsSharedFetchAdd = (cells: Cells, index: number, delta: number): number =>
  Atomics.add(cells, index, delta);
export const jsSharedCompareExchange = (
  cells: Cells,
  index: number,
  expected: number,
  desired: number,
): number => Atomics.compareExchange(cells, index, expected, desired);
