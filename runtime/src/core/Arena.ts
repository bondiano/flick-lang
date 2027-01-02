// A scoped storage owner and nonowning indexed views. Host mirrors clear
// their strong storage edges deterministically; counted reclamation is
// checked independently by flick-model, not by host garbage collection.
import { item } from "../internal.ts";
import { err, none, ok, type Option, type Result, some } from "./data.ts";
import { opened, took, usage } from "../usage.ts";

export class Arena {
  #slots: Array<unknown> | undefined = [];

  /** Runtime diagnostic, not a Flick binding or a dereference API. */
  get liveSlots(): number {
    return this.#slots?.length ?? 0;
  }

  allocate(value: unknown): ArenaValue {
    const slots = this.#slots;
    if (slots === undefined) throw new Error("arena is closed");
    const index = slots.length;
    slots.push(value);
    return new ArenaValue(this, index);
  }

  read(index: number): unknown {
    const slots = this.#slots;
    if (slots === undefined) throw new Error("arena is closed");
    if (!Number.isSafeInteger(index) || index < 0 || index >= slots.length) throw new Error("invalid arena value");
    return slots[index];
  }

  close(): void {
    this.#slots = undefined;
  }
}

/** Holds metadata, never a direct strong edge to the stored value. */
export class ArenaValue {
  readonly #arena: Arena;
  readonly #index: number;

  constructor(arena: Arena, index: number) {
    this.#arena = arena;
    this.#index = index;
  }

  read(): unknown {
    return this.#arena.read(this.#index);
  }
}

export const arenaAlloc = (arena: Arena, value: unknown): ArenaValue => arena.allocate(value);
export const arenaGet = (value: ArenaValue): unknown => value.read();

/** The bytes each request of a budgeted arena charges for its slot record. */
export const SLOT_BYTES = 16;
// An ArrayBuffer starts on at least an 8-byte boundary.
const BASE_ALIGNMENT = 8;

/** One view of the whole block of an arena, for all its elements of a type. */
export type Items = Uint8Array | Uint16Array | Uint32Array | Int32Array | BigInt64Array | Float32Array | Float64Array;
// By the element codes of `Arena.Element`: u8 u16 u32 i32 i64 f32 f64.
const VIEWS = [Uint8Array, Uint16Array, Uint32Array, Int32Array, BigInt64Array, Float32Array, Float64Array];

/** The width of the elements of `spec` and the alignment it asks for, if they are valid. */
export const layoutOf = (spec: number): { readonly width: number; readonly align: number } | undefined => {
  const align = Math.floor(spec / 8);
  const width = VIEWS[spec % 8]?.BYTES_PER_ELEMENT;
  return width === undefined || align < width || (align & (align - 1)) !== 0 ? undefined : { width, align };
};

const wide = (value: unknown): bigint => {
  if (typeof value !== "bigint") throw new TypeError("an arena element of 64 bits is a bigint");
  return value;
};
const narrow = (value: unknown): number => {
  if (typeof value !== "number") throw new TypeError("an arena element is a number");
  return value;
};

/** Sets the elements `from` until `to` of `items`, each to `value`. */
export const fillItems = (items: Items, value: unknown, from: number, to: number): void => {
  if (items instanceof BigInt64Array) items.fill(wide(value), from, to);
  else items.fill(narrow(value), from, to);
};

/** What an arena takes its block from when it closes. */
export interface Placed {
  retire(): void;
}

/**
 * An arena whose requests draw from one block reserved at creation. A refused
 * request changes nothing: not the block, the slots or the remaining budget.
 */
export class PlacedArena extends Arena {
  #block: ArrayBuffer | undefined;
  readonly #views: Array<Items | undefined> = [];
  #placed: Array<Placed> = [];
  readonly budget: number;
  /** The end of the payload in the block, padding included. */
  offset = 0;
  requests = 0;

  constructor(block: ArrayBuffer) {
    super();
    this.#block = block;
    this.budget = block.byteLength;
    usage.blocks += 1;
    opened(this.budget);
  }

  get remaining(): number {
    return this.budget - this.offset - SLOT_BYTES * this.requests;
  }

  /** Gives the payload until `offset` to `requests` more requests. */
  take(offset: number, requests: number): void {
    const before = this.remaining;
    this.offset = offset;
    this.requests += requests;
    took(before - this.remaining);
  }

  /** The first byte at or after the payload that is a multiple of `align`. */
  start(align: number): number {
    return this.offset + ((align - (this.offset % align)) % align);
  }

  place(value: unknown): Result<ArenaValue, unknown> {
    if (this.remaining < SLOT_BYTES) return err(value);
    const view = this.allocate(value);
    this.take(this.offset, 1);
    return ok(view);
  }

  buffer(spec: number, count: number, fill: unknown): Option<ArenaBuffer> {
    const layout = layoutOf(spec);
    if (layout === undefined || !Number.isSafeInteger(count) || count < 0) return none;
    const start = this.start(layout.align);
    const bytes = count * layout.width;
    if (start - this.offset + bytes + SLOT_BYTES > this.remaining) return none;
    const items = this.view(spec);
    const first = start / layout.width;
    fillItems(items, fill, first, first + count);
    this.take(start + bytes, 1);
    const buffer = new ArenaBuffer(items, first, count);
    this.adopt(buffer);
    return some(buffer);
  }

  /** The view of the block for the elements of `spec`, made once. */
  view(spec: number): Items {
    if (this.#block === undefined) throw new Error("arena is closed");
    const code = spec % 8;
    const made = this.#views[code];
    if (made !== undefined) return made;
    const View = item(VIEWS, code);
    usage.views += 1;
    return (this.#views[code] = new View(this.#block, 0, Math.floor(this.budget / View.BYTES_PER_ELEMENT)));
  }

  /** Has `placed` give up its storage when the arena closes. */
  adopt(placed: Placed): void {
    this.#placed.push(placed);
  }

  override close(): void {
    super.close();
    if (this.#block !== undefined) {
      opened(-this.budget);
      took(this.remaining - this.budget);
    }
    this.#block = undefined;
    this.#views.length = 0;
    for (const placed of this.#placed) placed.retire();
    this.#placed = [];
  }
}

/**
 * Fixed-width elements in the block of a placed arena. Release code reads and
 * writes `items[first + i]` in place, with an index the program checked.
 */
export class ArenaBuffer implements Placed {
  /** The arena's view, until the storage goes back to the arena or its pool. */
  items: Items | undefined;
  readonly first: number;
  readonly count: number;

  constructor(items: Items, first: number, count: number) {
    this.items = items;
    this.first = first;
    this.count = count;
  }

  retire(): void {
    this.items = undefined;
  }

  /** The view, to use at `index`. */
  at(index: number): Items {
    if (this.items === undefined) throw new Error("the storage of the buffer is closed or was returned");
    if (!Number.isSafeInteger(index) || index < 0 || index >= this.count) throw new Error("arena buffer index out of range");
    return this.items;
  }
}

/** Reserves `bytes` of ordinary memory, or none when the host refuses. */
export const reserveBlock = (code: number, bytes: number): ArrayBuffer | undefined => {
  if (code !== 0 || !Number.isSafeInteger(bytes) || bytes < 1) return undefined;
  try {
    return new ArrayBuffer(bytes);
  } catch {
    return undefined;
  }
};

const LOCATIONS = ["", "WebAssembly linear memory", "internal RAM", "external RAM", "read-only flash"];
export const arenaSupport = (code: number): string =>
  code === 0 ? "" : `JavaScript has no allocator for ${LOCATIONS[code] ?? "this location"}`;
export const arenaRemaining = (arena: PlacedArena): number => arena.remaining;
export const arenaOffset = (arena: PlacedArena): number => arena.offset;
export const arenaPlace = (arena: PlacedArena, value: unknown): Result<ArenaValue, unknown> => arena.place(value);
export const arenaBufferIn = (arena: PlacedArena, spec: number, count: number, fill: unknown): Option<ArenaBuffer> =>
  arena.buffer(spec, count, fill);
export const arenaCapacity = (buffer: ArenaBuffer): number => buffer.count;
export const arenaRead = (buffer: ArenaBuffer, index: number): unknown => buffer.at(index)[buffer.first + index];
export const arenaWrite = (buffer: ArenaBuffer, index: number, value: unknown): void => {
  const items = buffer.at(index);
  if (items instanceof BigInt64Array) items[buffer.first + index] = wide(value);
  else items[buffer.first + index] = narrow(value);
};
export const arenaElements = (buffer: ArenaBuffer): Array<unknown> => {
  const out: Array<unknown> = [];
  usage.copies += 1;
  for (let i = 0; i < buffer.count; i++) out.push(arenaRead(buffer, i));
  return out;
};
export const arenaAlignment = (buffer: ArenaBuffer): number => {
  const start = buffer.first * (buffer.items?.BYTES_PER_ELEMENT ?? 0);
  const low = start & -start;
  return start === 0 || low > BASE_ALIGNMENT ? BASE_ALIGNMENT : low;
};
