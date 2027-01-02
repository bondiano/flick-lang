/* oxlint-disable require-yield, typescript/no-unsafe-type-assertion -- the compiler's generator protocol returns unknown */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ArenaBuffer, PlacedArena, arenaElements, arenaRead, arenaWrite } from "../src/core/Arena.ts";
import { type BufferPool, bufferPoolFree, bufferPoolMake, bufferPoolRelease, staticArea } from "../src/core/BufferPool.ts";
import { type Option } from "../src/core/data.ts";
import { arenaMakeIn, bufferPoolAcquire, bufferPoolAcquireZeroed } from "../src/rt/arena-owner.ts";
import { type Run, fiberSpawn, interrupt, raise, yieldNow } from "../src/rt/kernel.ts";
import { type Owner, addFinalizer, scopeRun, within } from "../src/rt/owner.ts";
import { root, sleep } from "./rt-support.ts";

const some = <A>(o: Option<A>): A => {
  assert.ok(o._tag === "Some");
  return o.value;
};
const [U8, U16, I32, I64, F64] = [0, 1, 3, 4, 6];
const RECORD = 16;
const poolOf = (block: ArrayBuffer, code: number, align: number, elements: number, count: number, fill: unknown): Option<BufferPool> =>
  bufferPoolMake(new PlacedArena(block), align * 8 + code, [elements, count], fill);

test("a pool fits its budget to the byte, with padding, or changes nothing", () => {
  // three elements of two bytes at 8: 6 bytes, 2 of padding, 6 bytes
  const bytes = 14 + 3 * RECORD;
  const arena = new PlacedArena(new ArrayBuffer(bytes));
  assert.equal(bufferPoolFree(some(bufferPoolMake(arena, 8 * 8 + U16, [3, 2], 7))), 2);
  assert.deepEqual([arena.offset, arena.remaining], [14, 0]);
  const short = new PlacedArena(new ArrayBuffer(bytes - 1));
  assert.equal(bufferPoolMake(short, 8 * 8 + U16, [3, 2], 7)._tag, "None");
  assert.deepEqual([short.offset, short.requests, short.remaining], [0, 0, bytes - 1]);
  // after a first request, the pool pads its own first slot too
  const used = new PlacedArena(new ArrayBuffer(256));
  some(used.buffer(8 + U8, 3, 1));
  some(bufferPoolMake(used, 8 * 8 + I64, [1, 2], 0n));
  assert.equal(used.offset, 24);
});

test("sizes that overflow, empty slots and shapes without a slot", () => {
  const block = new ArrayBuffer(4 * RECORD);
  assert.equal(poolOf(block, F64, 8, 2 ** 31 - 1, 2 ** 31 - 1, 0)._tag, "None");
  assert.equal(poolOf(block, F64, 8, 1, 2 ** 31 - 1, 0)._tag, "None");
  assert.equal(poolOf(block, U8, 1, 1, 0, 0)._tag, "None");
  assert.equal(poolOf(block, U8, 1, -1, 1, 0)._tag, "None");
  assert.equal(poolOf(block, I32, 2, 1, 1, 0)._tag, "None");
  assert.equal(poolOf(block, I32, 12, 1, 1, 0)._tag, "None");
  assert.equal(bufferPoolFree(some(poolOf(block, U8, 1, 0, 3, 0))), 3);
});

test("two slots: a third request gets none, and a returned slot is lent again from the same block", async () => {
  const block = new ArrayBuffer(24 + 3 * RECORD);
  const pool = some(poolOf(block, I32, 4, 3, 2, 0));
  const exit = await root(() => scopeRun(() => {
    const first = some(bufferPoolAcquire(pool));
    const second = some(bufferPoolAcquire(pool));
    assert.equal(bufferPoolAcquire(pool), bufferPoolAcquire(pool), "a refusal is one shared value");
    assert.equal(bufferPoolFree(pool), 0);
    arenaWrite(first, 2, 9);
    assert.deepEqual([arenaElements(first), arenaElements(second)], [[0, 0, 9], [0, 0, 0]]);
    bufferPoolRelease(first);
    const again = some(bufferPoolAcquire(pool));
    assert.deepEqual(arenaElements(again), [0, 0, 9], "the elements stay");
    assert.equal(again.items?.buffer, block);
    assert.equal(again.items, second.items, "the slots share one view of the block");
  }));
  assert.equal(exit.cause, undefined);
  assert.equal(bufferPoolFree(pool), 2);
});

test("a returned lease has no access and cannot return the slot of the next holder", async () => {
  const pool = some(poolOf(new ArrayBuffer(128), I32, 4, 3, 1, 5));
  const exit = await root(() => scopeRun(() => {
    const stale = some(bufferPoolAcquire(pool));
    bufferPoolRelease(stale);
    assert.throws(() => bufferPoolRelease(stale), /not held/);
    const next = some(bufferPoolAcquire(pool));
    assert.notEqual(next, stale);
    assert.throws(() => bufferPoolRelease(stale), /not held/);
    assert.throws(() => arenaRead(stale, 0), /closed or was returned/);
    assert.throws(() => arenaWrite(stale, 0, 1), /closed or was returned/);
    assert.equal(stale.items, undefined);
    assert.equal(bufferPoolFree(pool), 0, "the next holder keeps its slot");
    assert.equal(arenaRead(next, 0), 5);
  }));
  assert.equal(exit.cause, undefined);
});

test("a buffer of an arena is no lease", () => {
  const buffer = some(new PlacedArena(new ArrayBuffer(64)).buffer(8 * 4 + I32, 2, 1));
  assert.ok(buffer instanceof ArenaBuffer);
  assert.throws(() => bufferPoolRelease(buffer), /belongs to no pool/);
  assert.throws(() => arenaRead(buffer, 2), /out of range/);
  assert.throws(() => arenaWrite(buffer, -1, 0), /out of range/);
  assert.throws(() => arenaWrite(buffer, 0, "1"), TypeError);
});

test("closing an arena takes the block from its buffers and from leases still out", async () => {
  let buffer: ArenaBuffer | undefined;
  let lease: ArenaBuffer | undefined;
  const exit = await root(() => scopeRun(function* (): Run {
    const arena = some((yield arenaMakeIn(0, 256)) as Option<PlacedArena>);
    buffer = some(arena.buffer(8 * 4 + I32, 2, 1));
    lease = some(bufferPoolAcquire(some(bufferPoolMake(arena, 8 * 4 + I32, [2, 1], 3))));
    yield addFinalizer(() => assert.deepEqual([arenaRead(buffer as ArenaBuffer, 0), arenaRead(lease as ArenaBuffer, 0)], [1, 3]));
    return undefined;
  }));
  assert.equal(exit.cause, undefined);
  assert.ok(buffer && lease);
  assert.deepEqual([buffer.items, lease.items], [undefined, undefined]);
  assert.throws(() => arenaRead(buffer as ArenaBuffer, 0), /closed or was returned/);
});

test("a nested owner returns only its own leases, once", async () => {
  const pool = some(poolOf(new ArrayBuffer(256), U8, 1, 4, 4, 0));
  const exit = await root(() => scopeRun(function* (outer: Owner): Run {
    const kept = some(bufferPoolAcquire(pool));
    yield scopeRun(function* (): Run {
      const inner = some(bufferPoolAcquire(pool));
      some(bufferPoolAcquire(pool));
      const handed = some((yield within(outer, () => bufferPoolAcquire(pool))) as Option<ArenaBuffer>);
      assert.equal(bufferPoolFree(pool), 0);
      bufferPoolRelease(inner);
      arenaWrite(handed, 0, 8);
      return undefined;
    });
    assert.equal(bufferPoolFree(pool), 2, "the two of the outer owner stay out");
    assert.equal(arenaRead(kept, 0), 0);
    return undefined;
  }));
  assert.equal(exit.cause, undefined);
  assert.equal(bufferPoolFree(pool), 4);
});

test("a waiting borrower that is interrupted reads its slot to the end, and then returns it", async () => {
  const pool = some(poolOf(new ArrayBuffer(128), I32, 4, 2, 1, 6));
  const seen: Array<unknown> = [];
  const exit = await root(() => scopeRun(function* (): Run {
    yield scopeRun(function* (owner: Owner): Run {
      const lease = some(bufferPoolAcquireZeroed(pool));
      fiberSpawn(owner, () => undefined, function* (): Run {
        arenaWrite(lease, 1, 7);
        try { yield sleep(1000); } finally { seen.push(arenaRead(lease, 1), bufferPoolFree(pool)); }
        return undefined;
      });
      yield yieldNow();
      return undefined;
    });
    seen.push(bufferPoolFree(pool), arenaElements(some(bufferPoolAcquire(pool))));
    return raise(interrupt(undefined));
  }));
  assert.ok(exit.cause);
  assert.deepEqual(seen, [7, 0, 1, [0, 0]]);
  assert.equal(bufferPoolFree(pool), 1);
});

test("each evaluation of a program has static areas of its own", async () => {
  const [one, two] = [staticArea(4 * 8 + I32, 2, 1), staticArea(4 * 8 + I32, 2, 1)];
  const exit = await root(() => scopeRun(() => {
    arenaWrite(some(bufferPoolAcquire(one)), 0, 5);
    assert.deepEqual(arenaElements(some(bufferPoolAcquire(two))), [1, 1]);
  }));
  assert.equal(exit.cause, undefined);
});
