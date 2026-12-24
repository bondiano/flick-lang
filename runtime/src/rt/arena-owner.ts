// Arena storage belongs to an opaque owner and retires after its finalizers.
// Both runtime adapters use the same lifecycle; allocation stays independently
// removable from programs that never make an arena.
import { Arena, type ArenaBuffer, PlacedArena, reserveBlock } from "../core/Arena.ts";
import type { BufferPool } from "../core/BufferPool.ts";
import { none, type Option, some } from "../core/data.ts";
import { currentCtx } from "./fiber.ts";
import { arenaOwnerHooks } from "./owner.ts";

const storage = /*#__PURE__*/ new WeakMap<object, Array<Arena> | null>();
// The pools each owner holds leases of, registered once per pool.
const leased = /*#__PURE__*/ new WeakMap<object, Set<BufferPool>>();

const retired = (o: object): boolean => "arenas" in o && o.arenas === 2;

export const arenasClosed = (owner: object): boolean => storage.get(owner) === null || retired(owner);

export const closeArenas = (owner: object): void => {
  const pools = leased.get(owner);
  leased.delete(owner);
  if (pools) for (const pool of pools) pool.reclaim(owner);
  const arenas = storage.get(owner);
  storage.set(owner, null);
  if (arenas) for (const arena of arenas) arena.close();
};

arenaOwnerHooks.close = closeArenas;

export const ownedArena = (owner: object, block?: ArrayBuffer): Arena => {
  let arenas = storage.get(owner);
  if (arenas === null || retired(owner)) throw new Error("arena owner is closed");
  if (arenas === undefined) storage.set(owner, (arenas = []));
  const arena = block === undefined ? new Arena() : new PlacedArena(block);
  arenas.push(arena);
  return arena;
};

/** A budgeted arena of `owner`, or none when the block cannot be reserved. */
export const ownedPlacedArena = (owner: object, code: number, bytes: number): Option<Arena> => {
  if (arenasClosed(owner)) throw new Error("arena owner is closed");
  const block = reserveBlock(code, bytes);
  return block === undefined ? none : some(ownedArena(owner, block));
};

/** `Arena.make ()`: allocation belongs to the compiler-selected owner. */
export const arenaMake = (): Arena => {
  const owner = currentCtx().owner;
  if (owner === undefined) throw new Error("arena requires a scope owner");
  const arena = ownedArena(owner);
  owner.arenas = 1;
  return arena;
};

/** `Arena.make_in`: the block belongs to the compiler-selected owner too. */
export const arenaMakeIn = (code: number, bytes: number): Option<Arena> => {
  const owner = currentCtx().owner;
  if (owner === undefined) throw new Error("arena requires a scope owner");
  const arena = ownedPlacedArena(owner, code, bytes);
  if (arena._tag === "Some") owner.arenas = 1;
  return arena;
};

/** A free slot of `pool` held by `owner` until it is released or `owner` closes. */
export const ownedLease = (owner: object, pool: BufferPool, zeroed = false): Option<ArenaBuffer> => {
  if (arenasClosed(owner)) throw new Error("arena owner is closed");
  const lease = pool.acquire(owner, zeroed);
  if (lease._tag === "Some") {
    let pools = leased.get(owner);
    if (pools === undefined) leased.set(owner, (pools = new Set()));
    pools.add(pool);
  }
  return lease;
};

/** `BufferPool.acquire`: the lease belongs to the compiler-selected owner. */
const acquire = (pool: BufferPool, zeroed: boolean): Option<ArenaBuffer> => {
  const owner = currentCtx().owner;
  if (owner === undefined) throw new Error("a lease requires a scope owner");
  const lease = ownedLease(owner, pool, zeroed);
  owner.arenas = 1;
  return lease;
};

export const bufferPoolAcquire = (pool: BufferPool): Option<ArenaBuffer> => acquire(pool, false);
export const bufferPoolAcquireZeroed = (pool: BufferPool): Option<ArenaBuffer> => acquire(pool, true);
