// A fixed set of equal buffers in a placed arena, lent one at a time. A lease
// is the slot's buffer itself. Each slot records the owner holding it, so that
// owner's close returns every slot it still holds.
import { item } from "../internal.ts";
import { type ArenaBuffer, PlacedArena, SLOT_BYTES, WIDTHS } from "./Arena.ts";
import { none, type Option, some } from "./data.ts";

const pools = /*#__PURE__*/ new WeakMap<ArenaBuffer, BufferPool>();

// Zero the exact byte range, including all bytes of i64 and floating-point elements.
const zero = (slot: ArenaBuffer): void => {
  const block = slot.arena.block();
  new Uint8Array(block.buffer, block.byteOffset + slot.start, slot.count * item(WIDTHS, slot.code)).fill(0);
};

export class BufferPool {
  readonly slots: ReadonlyArray<ArenaBuffer>;
  readonly #holders: Array<object | undefined>;
  readonly #zeroOnReturn: Array<boolean> = [];
  #free: number;

  constructor(slots: ReadonlyArray<ArenaBuffer>) {
    this.slots = slots;
    this.#holders = slots.map(() => undefined);
    this.#free = slots.length;
    for (const slot of slots) pools.set(slot, this);
  }

  get free(): number {
    return this.#free;
  }

  /** The first free slot, now held by `holder`. */
  acquire(holder: object, zeroed = false): Option<ArenaBuffer> {
    const i = this.#free === 0 ? -1 : this.#holders.indexOf(undefined);
    const slot = this.slots[i];
    if (slot === undefined) return none;
    if (zeroed) {
      zero(slot);
      this.#zeroOnReturn[i] = true;
    }
    this.#holders[i] = holder;
    this.#free -= 1;
    return some(slot);
  }

  release(slot: ArenaBuffer): void {
    const i = this.slots.indexOf(slot);
    if (i < 0 || this.#holders[i] === undefined) throw new Error("the lease is not held");
    this.#returnSlot(i);
  }

  #returnSlot(i: number): void {
    if (this.#zeroOnReturn[i]) {
      zero(item(this.slots, i));
      this.#zeroOnReturn[i] = false;
    }
    this.#holders[i] = undefined;
    this.#free += 1;
  }

  /** Returns every slot `holder` still holds. */
  reclaim(holder: object): void {
    for (let i = 0; i < this.#holders.length; i++) {
      if (this.#holders[i] !== holder) continue;
      this.#returnSlot(i);
    }
  }
}

/**
 * The slots `shape` names in `arena`, after a slot record for the pool: the
 * pair of the elements of a slot and the number of slots. Either every slot
 * fits what remains of the budget or nothing changes.
 */
export const bufferPoolMake = (arena: PlacedArena, spec: number, shape: readonly [number, number], fill: unknown): Option<BufferPool> => {
  const [elements, count] = shape;
  const align = Math.floor(spec / 8);
  const width = WIDTHS[spec % 8];
  if (width === undefined || align < width || (align & (align - 1)) !== 0) return none;
  if (!Number.isSafeInteger(elements) || elements < 0 || !Number.isSafeInteger(count) || count < 1) return none;
  let at = arena.offset;
  let cost = SLOT_BYTES;
  for (let k = 0; k < count; k++) {
    const pad = (align - (at % align)) % align;
    at += pad + elements * width;
    cost += pad + elements * width + SLOT_BYTES;
  }
  if (cost > arena.remaining) return none;
  arena.requests += 1;
  const slots: Array<ArenaBuffer> = [];
  for (let k = 0; k < count; k++) {
    const slot = arena.buffer(spec, elements, fill);
    if (slot._tag === "None") throw new Error("a checked pool slot did not fit");
    slots.push(slot.value);
  }
  return some(new BufferPool(slots));
};

export const bufferPoolFree = (pool: BufferPool): number => pool.free;

export const bufferPoolRelease = (lease: ArenaBuffer): void => {
  const pool = pools.get(lease);
  if (pool === undefined) throw new Error("the lease belongs to no pool");
  pool.release(lease);
};

/**
 * The storage of a `Static.area`: a pool of one slot of `count` elements set
 * to `fill`, in a block no owner retires. A module is evaluated once per
 * runtime instance, before `main`.
 */
export const staticArea = (spec: number, count: number, fill: unknown): BufferPool => {
  // the pool's record, then its slot's record and elements
  const bytes = 2 * SLOT_BYTES + count * (WIDTHS[spec % 8] ?? 0);
  const pool = bufferPoolMake(new PlacedArena(new ArrayBuffer(bytes)), spec, [count, 1], fill);
  if (pool._tag === "None") throw new Error("a checked static area did not fit");
  return pool.value;
};
