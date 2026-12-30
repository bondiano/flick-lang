import assert from "node:assert/strict";
import { test } from "node:test";
import { Cause, Effect, Exit } from "effect";

import { type ArenaBuffer, PlacedArena, arenaElements, arenaRead, arenaWrite } from "@flick-lang/runtime/core/Arena";
import { type BufferPool, bufferPoolFree, bufferPoolMake, bufferPoolRelease } from "@flick-lang/runtime/core/BufferPool";
import type { Option } from "@flick-lang/runtime/core/data";
import { type Owner, acquireRelease, arenaMakeIn, bufferPoolAcquire, bufferPoolAcquireZeroed, fiberSpawn, scopeRun, within } from "../src/owner.ts";

const some = <A>(o: Option<A>): A => {
  assert.ok(o._tag === "Some");
  return o.value;
};
const I32 = 4 * 8 + 3;
const poolOf = (slots: number): BufferPool =>
  some(bufferPoolMake(new PlacedArena(new ArrayBuffer(256)), I32, [2, slots], 6));

test("two slots: a third request gets none, and a stale lease has no access to the slot of the next holder", async () => {
  const pool = poolOf(2);
  await Effect.runPromise(scopeRun(() => Effect.gen(function* () {
    const stale = some(yield* bufferPoolAcquire(pool));
    const second = some(yield* bufferPoolAcquire(pool));
    assert.equal((yield* bufferPoolAcquire(pool))._tag, "None");
    bufferPoolRelease(stale);
    const next = some(yield* bufferPoolAcquire(pool));
    assert.throws(() => bufferPoolRelease(stale), /not held/);
    assert.throws(() => arenaRead(stale, 0), /closed or was returned/);
    arenaWrite(next, 1, 9);
    assert.deepEqual([arenaElements(next), arenaElements(second)], [[6, 9], [6, 6]]);
    assert.equal(next.items, second.items, "the slots share one view of the block");
  })));
  assert.equal(bufferPoolFree(pool), 2);
});

test("a nested owner returns only its own leases, after its finalizers", async () => {
  const pool = poolOf(3);
  const seen: Array<unknown> = [];
  await Effect.runPromise(scopeRun((outer: Owner) => Effect.gen(function* () {
    yield* scopeRun(() => Effect.gen(function* () {
      const inner = some(yield* bufferPoolAcquire(pool));
      some(yield* within(outer, bufferPoolAcquire(pool)));
      yield* acquireRelease(Effect.void, () => Effect.sync(() => { seen.push(arenaRead(inner, 0), bufferPoolFree(pool)); }));
    }));
    seen.push(bufferPoolFree(pool));
  })));
  assert.deepEqual(seen, [6, 1, 2]);
  assert.equal(bufferPoolFree(pool), 3);
});

test("a waiting borrower that is interrupted reads its slot to the end, and then returns it", async () => {
  const pool = poolOf(1);
  const seen: Array<unknown> = [];
  const exit = await Effect.runPromiseExit(scopeRun(() => Effect.gen(function* () {
    yield* scopeRun((owner: Owner) => Effect.gen(function* () {
      const lease = some(yield* bufferPoolAcquireZeroed(pool));
      yield* fiberSpawn(owner, () => Effect.void, Effect.ensuring(
        Effect.andThen(Effect.sync(() => arenaWrite(lease, 1, 7)), Effect.never),
        Effect.sync(() => { seen.push(arenaRead(lease, 1), bufferPoolFree(pool)); }),
      ));
      yield* Effect.yieldNow;
    }));
    seen.push(bufferPoolFree(pool), arenaElements(some(yield* bufferPoolAcquire(pool))));
    return yield* Effect.interrupt;
  })));
  assert.ok(Exit.isFailure(exit) && Cause.hasInterruptsOnly(exit.cause));
  assert.deepEqual(seen, [7, 0, 1, [0, 0]]);
  assert.equal(bufferPoolFree(pool), 1);
});

test("the close of an owner takes the block from what its arena placed", async () => {
  let kept: ArenaBuffer | undefined;
  await Effect.runPromise(scopeRun(() => Effect.gen(function* () {
    const arena = some(yield* arenaMakeIn(0, 128));
    assert.ok(arena instanceof PlacedArena);
    kept = some(arena.buffer(I32, 2, 1));
    assert.equal(arenaRead(kept, 1), 1);
  })));
  assert.ok(kept);
  assert.equal(kept.items, undefined);
});
