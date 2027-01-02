// A fixed set of equal buffers in a placed arena, lent one at a time. Each
// lease is an object of its own over the one view of the block, so a lease
// that was returned gives no right to the slot when the slot is lent again.
import { item } from "../internal.ts";
import { ArenaBuffer, type Items, type Placed, PlacedArena, SLOT_BYTES, fillItems, layoutOf } from "./Arena.ts";
import { none, type Option, some } from "./data.ts";
import { usage } from "../usage.ts";

class Lease extends ArenaBuffer {
  readonly pool: BufferPool;
  readonly slot: number;
  /** The owner whose close returns the slot. */
  readonly holder: object;
  readonly zeroOnReturn: boolean;

  constructor(items: Items, first: number, count: number, pool: BufferPool, slot: number, holder: object, zeroOnReturn: boolean) {
    super(items, first, count);
    this.pool = pool;
    this.slot = slot;
    this.holder = holder;
    this.zeroOnReturn = zeroOnReturn;
  }

  /** Clears every byte of its elements. */
  zero(items: Items): void {
    fillItems(items, items instanceof BigInt64Array ? 0n : 0, this.first, this.first + this.count);
  }
}

export class BufferPool implements Placed {
  #items: Items | undefined;
  // The first element of slot 0 and the elements from one slot to the next.
  readonly #first: number;
  readonly #stride: number;
  readonly #count: number;
  readonly #leases: Array<Lease | undefined> = [];
  // A bit for each free slot.
  readonly #vacant: Array<number> = [];
  readonly #slots: number;
  #free: number;
  #borrower: object | undefined;

  constructor(items: Items, first: number, stride: number, count: number, slots: number) {
    this.#items = items;
    this.#first = first;
    this.#stride = stride;
    this.#count = count;
    this.#slots = this.#free = slots;
    for (let i = 0; i < slots; i++) {
      this.#leases.push(undefined);
      this.#vacant[i >> 5] = (this.#vacant[i >> 5] ?? 0) | (1 << (i & 31));
    }
  }

  get free(): number {
    return this.#free;
  }

  /** Whether the last lease went to `holder`, which has not closed since. */
  lendsTo(holder: object): boolean {
    return this.#borrower === holder;
  }

  /** The first free slot, now held by `holder`. */
  acquire(holder: object, zeroed = false): Option<ArenaBuffer> {
    if (this.#free === 0) return none;
    const items = this.#items;
    if (items === undefined) throw new Error("the arena of the pool is closed");
    let word = 0;
    while (item(this.#vacant, word) === 0) word += 1;
    const bits = item(this.#vacant, word);
    const slot = word * 32 + 31 - Math.clz32(bits & -bits);
    const lease = new Lease(items, this.#first + slot * this.#stride, this.#count, this, slot, holder, zeroed);
    usage.leases += 1;
    if (zeroed) lease.zero(items);
    this.#vacant[word] = bits & (bits - 1);
    this.#leases[slot] = lease;
    this.#free -= 1;
    this.#borrower = holder;
    return some(lease);
  }

  release(lease: Lease): void {
    const { items, slot } = lease;
    if (this.#leases[slot] !== lease || items === undefined) throw new Error("the lease is not held");
    if (lease.zeroOnReturn) lease.zero(items);
    lease.retire();
    this.#leases[slot] = undefined;
    this.#vacant[slot >> 5] = item(this.#vacant, slot >> 5) | (1 << (slot & 31));
    this.#free += 1;
  }

  /** Returns every slot `holder` still holds, when it closes. */
  reclaim(holder: object): void {
    if (this.#borrower === holder) this.#borrower = undefined;
    for (let i = 0; this.#free < this.#slots && i < this.#slots; i++) {
      const lease = this.#leases[i];
      if (lease?.holder === holder) this.release(lease);
    }
  }

  retire(): void {
    for (const lease of this.#leases) lease?.retire();
    this.#items = undefined;
    this.#leases.length = 0;
    this.#free = this.#slots;
  }
}

/**
 * The slots `shape` names in `arena`, after a slot record for the pool: the
 * pair of the elements of a slot and the number of slots. Either every slot
 * fits what remains of the budget or nothing changes.
 */
export const bufferPoolMake = (arena: PlacedArena, spec: number, shape: readonly [number, number], fill: unknown): Option<BufferPool> => {
  const [elements, count] = shape;
  const layout = layoutOf(spec);
  if (layout === undefined || !Number.isSafeInteger(elements) || elements < 0 || !Number.isSafeInteger(count) || count < 1) return none;
  const { width, align } = layout;
  const start = arena.start(align);
  const payload = elements * width;
  const stride = Math.ceil(payload / align) * align;
  // the last slot has no padding after it
  const end = start + (count - 1) * stride + payload;
  if (end - arena.offset + (count + 1) * SLOT_BYTES > arena.remaining) return none;
  const items = arena.view(spec);
  const first = start / width;
  for (let k = 0; k < count; k++) {
    const at = first + (k * stride) / width;
    fillItems(items, fill, at, at + elements);
  }
  arena.take(end, count + 1);
  const pool = new BufferPool(items, first, stride / width, elements, count);
  arena.adopt(pool);
  return some(pool);
};

export const bufferPoolFree = (pool: BufferPool): number => pool.free;

export const bufferPoolRelease = (lease: ArenaBuffer): void => {
  if (!(lease instanceof Lease)) throw new Error("the lease belongs to no pool");
  lease.pool.release(lease);
};

/**
 * The storage of a `Static.area`: a pool of one slot of `count` elements set
 * to `fill`, in a block no owner retires. A module is evaluated once per
 * runtime instance, before `main`.
 */
export const staticArea = (spec: number, count: number, fill: unknown): BufferPool => {
  // the pool's record, then its slot's record and elements
  const bytes = 2 * SLOT_BYTES + count * (layoutOf(spec)?.width ?? 0);
  const { open, buffers, taken, used } = usage;
  const arenas = { open, buffers, taken, used };
  const pool = bufferPoolMake(new PlacedArena(new ArrayBuffer(bytes)), spec, [count, 1], fill);
  if (pool._tag === "None") throw new Error("a checked static area did not fit");
  // the block counts as an area, not as an arena of the program
  Object.assign(usage, arenas);
  usage.static += bytes;
  return pool.value;
};
