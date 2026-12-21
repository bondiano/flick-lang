// A scoped storage owner and nonowning indexed views. Host mirrors clear
// their strong storage edges deterministically; counted reclamation is
// checked independently by flick-model, not by host garbage collection.
import { err, none, ok, type Option, type Result, some } from "./data.ts";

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
// Element codes of `Arena.Element`: u8 u16 u32 i32 i64 f32 f64.
export const WIDTHS = [1, 2, 4, 4, 8, 4, 8];

/**
 * An arena whose requests draw from one block reserved at creation. A refused
 * request changes nothing: not the block, the slots or the remaining budget.
 */
export class PlacedArena extends Arena {
  #block: DataView | undefined;
  readonly budget: number;
  /** The end of the payload in the block, padding included. */
  offset = 0;
  requests = 0;

  constructor(block: ArrayBuffer) {
    super();
    this.#block = new DataView(block);
    this.budget = block.byteLength;
  }

  get remaining(): number {
    return this.budget - this.offset - SLOT_BYTES * this.requests;
  }

  place(value: unknown): Result<ArenaValue, unknown> {
    if (this.remaining < SLOT_BYTES) return err(value);
    const view = this.allocate(value);
    this.requests += 1;
    return ok(view);
  }

  buffer(spec: number, count: number, fill: unknown): Option<ArenaBuffer> {
    const align = Math.floor(spec / 8);
    const code = spec % 8;
    const width = WIDTHS[code];
    if (width === undefined || align < width || (align & (align - 1)) !== 0 || !Number.isSafeInteger(count) || count < 0) return none;
    const start = this.offset + ((align - (this.offset % align)) % align);
    const bytes = count * width;
    if (start - this.offset + bytes + SLOT_BYTES > this.remaining) return none;
    this.offset = start + bytes;
    this.requests += 1;
    const buffer = new ArenaBuffer(this, start, count, code);
    for (let i = 0; i < count; i++) buffer.write(i, fill);
    return some(buffer);
  }

  /** The block, while the arena is open. */
  block(): DataView {
    if (this.#block === undefined) throw new Error("arena is closed");
    return this.#block;
  }

  override close(): void {
    super.close();
    this.#block = undefined;
  }
}

/** Fixed-width elements in a placed arena's block, little-endian on every target. */
export class ArenaBuffer {
  readonly arena: PlacedArena;
  readonly start: number;
  readonly count: number;
  readonly code: number;

  constructor(arena: PlacedArena, start: number, count: number, code: number) {
    this.arena = arena;
    this.start = start;
    this.count = count;
    this.code = code;
  }

  #at(index: number): number {
    if (!Number.isSafeInteger(index) || index < 0 || index >= this.count) throw new Error("arena buffer index out of range");
    return this.start + index * (WIDTHS[this.code] ?? 0);
  }

  read(index: number): unknown {
    const block = this.arena.block();
    const at = this.#at(index);
    switch (this.code) {
      case 0: return block.getUint8(at);
      case 1: return block.getUint16(at, true);
      case 2: return block.getUint32(at, true);
      case 3: return block.getInt32(at, true);
      case 4: return block.getBigInt64(at, true);
      case 5: return block.getFloat32(at, true);
      default: return block.getFloat64(at, true);
    }
  }

  write(index: number, value: unknown): void {
    const block = this.arena.block();
    const at = this.#at(index);
    if (typeof value === "bigint") return block.setBigInt64(at, value, true);
    if (typeof value !== "number") throw new TypeError("an arena element is a number");
    switch (this.code) {
      case 0: return block.setUint8(at, value);
      case 1: return block.setUint16(at, value, true);
      case 2: return block.setUint32(at, value, true);
      case 3: return block.setInt32(at, value, true);
      case 5: return block.setFloat32(at, value, true);
      default: return block.setFloat64(at, value, true);
    }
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
export const arenaRead = (buffer: ArenaBuffer, index: number): unknown => buffer.read(index);
export const arenaWrite = (buffer: ArenaBuffer, index: number, value: unknown): void => buffer.write(index, value);
export const arenaElements = (buffer: ArenaBuffer): Array<unknown> => {
  const out: Array<unknown> = [];
  for (let i = 0; i < buffer.count; i++) out.push(buffer.read(i));
  return out;
};
export const arenaAlignment = (buffer: ArenaBuffer): number => {
  const low = buffer.start & -buffer.start;
  return buffer.start === 0 || low > BASE_ALIGNMENT ? BASE_ALIGNMENT : low;
};
