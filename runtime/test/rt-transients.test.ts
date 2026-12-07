// Tests for #1080: edit-token transient sessions for HashMap, HashSet, and List.
import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import { test } from "node:test";
import { none, some } from "../src/core/data.ts";
import {
  FlickHashMap,
  type HNode,
  eqHashWith,
  hashMapFromList,
  hashMapGet,
  hashMapInsert,
  hashMapRemove,
  hashMapSessionStart,
  hashMapSize,
  hashMapToList,
  hashMapUnion,
  hashMapWith,
  listSessionStart,
} from "../src/rt/collections.ts";
import {
  flickCompact,
  flickFilter,
  flickFilterMap,
  flickFlatMap,
  flickMap,
  flickRemoveMany,
  flickSetMany,
} from "../src/rt/effect/HashMap.ts";

const intWitness = eqHashWith<number, { readonly eq: (a: number, b: number) => boolean; readonly hash: (a: number) => number }>(
  (a, b) => a === b,
  // Deliberately include frequent hash collisions (mod 64) in property tests as well as full hashes
  (a) => Math.imul(a, 2654435761) | 0,
  (w) => w,
);

const collidingWitness = eqHashWith<number, { readonly eq: (a: number, b: number) => boolean; readonly hash: (a: number) => number }>(
  (a, b) => a === b,
  (a) => a & 31,
  (w) => w,
);

const collectNodes = <K, V>(node: HNode<K, V> | undefined, out: Set<object>): void => {
  if (node === undefined) return;
  out.add(node);
  if (node.tag === "branch") {
    for (const child of node.children) collectNodes(child, out);
  }
};

test("HashMap transient session matches persistent reference step-by-step and never mutates prior versions", () => {
  for (const witness of [intWitness, collidingWitness]) {
    let seed = 0xabcdef01;
    const next = (): number => {
      seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
      return seed;
    };

    // Start from a populated shared map
    let base = hashMapWith<number, number>(witness);
    for (let i = 0; i < 60; i++) base = hashMapInsert(i, i * 10, base);
    const baseSnapshot = hashMapToList(base);
    const snapshots: Array<{ map: FlickHashMap<number, number>; entries: Array<[number, number]> }> = [
      { map: base, entries: baseSnapshot },
    ];

    let persistent = base;
    const session = hashMapSessionStart(base);

    for (let step = 0; step < 200; step++) {
      const key = next() % 120;
      const op = next() % 3;
      if (op === 0) {
        const val = step;
        persistent = hashMapInsert(key, val, persistent);
        session.set(key, val);
      } else if (op === 1) {
        persistent = hashMapRemove(key, persistent);
        session.remove(key);
      } else {
        const cur = hashMapGet(key, persistent);
        const mod = (v: typeof cur) => (v._tag === "Some" ? (v.value % 2 === 0 ? some(v.value + 1) : none) : some(step));
        const nextVal = mod(cur);
        persistent = nextVal._tag === "Some" ? hashMapInsert(key, nextVal.value, persistent) : hashMapRemove(key, persistent);
        session.modify(key, mod);
      }

      // After each step check full map equality and that base + every earlier persistent version is unchanged.
      assert.equal(session.size, hashMapSize(persistent));
      const liveView = new FlickHashMap(session.witness, session.root, session.size);
      assert.deepEqual(hashMapToList(liveView), hashMapToList(persistent));
      for (const snap of snapshots) {
        assert.deepEqual(hashMapToList(snap.map), snap.entries);
      }
      if (step % 40 === 0) {
        snapshots.push({ map: persistent, entries: hashMapToList(persistent) });
      }
    }

    const finished = session.end();
    assert.deepEqual(hashMapToList(finished), hashMapToList(persistent));
    assert.equal(hashMapSize(finished), hashMapSize(persistent));
    // Verify ending a session rejects further mutations
    assert.throws(() => session.set(1, 2));

    // Verify starting map and every earlier persistent version are completely unchanged
    for (const snap of snapshots) {
      assert.deepEqual(hashMapToList(snap.map), snap.entries);
    }
  }
});

test("insert_many of 10,000 entries into a map of 10,000 copies each shared node at most once", () => {
  const initialEntries: Array<[number, number]> = Array.from({ length: 10_000 }, (_, i) => [i, i]);
  const base = hashMapFromList(intWitness, initialEntries);
  const baseNodes = new Set<object>();
  collectNodes(base.root, baseNodes);
  const baseSnapshot = hashMapToList(base);

  const copyCounts = new Map<object, number>();
  const session = hashMapSessionStart(base, (node) => {
    copyCounts.set(node, (copyCounts.get(node) ?? 0) + 1);
  });
  for (let i = 5_000; i < 15_000; i++) {
    session.set(i, i * 2);
  }
  const merged = session.end();

  assert.equal(hashMapSize(merged), 15_000);
  assert.equal(hashMapSize(base), 10_000);
  assert.deepEqual(hashMapToList(base), baseSnapshot, "base map must remain unchanged");
  assert.ok(copyCounts.size > 0, "expected shared nodes to be copied on first touch");
  for (const [node, count] of copyCounts) {
    assert.ok(baseNodes.has(node), "only shared base nodes should ever be copied");
    assert.equal(count, 1, `shared node copied ${count} times, expected at most 1`);
  }

  // Also verify bulk runtime operations (flickSetMany, flickRemoveMany, union, map, filter, compact, filterMap, flatMap)
  const viaSetMany = flickSetMany(
    Array.from({ length: 10_000 }, (_, i) => [i + 5_000, (i + 5_000) * 2] as const),
    base,
  );
  assert.deepEqual(hashMapToList(viaSetMany), hashMapToList(merged));
  const afterRemove = flickRemoveMany(Array.from({ length: 5_000 }, (_, i) => i), viaSetMany);
  assert.equal(hashMapSize(afterRemove), 10_000);
  assert.equal(hashMapSize(viaSetMany), 15_000);

  const mapped = flickMap((v, k) => v + k, hashMapFromList(intWitness, [[1, 10], [2, 20], [3, 30]]));
  assert.deepEqual(hashMapToList(mapped).toSorted((a, b) => a[0] - b[0]), [[1, 11], [2, 22], [3, 33]]);
  const filtered = flickFilter((v) => v > 15, mapped);
  assert.deepEqual(hashMapToList(filtered).toSorted((a, b) => a[0] - b[0]), [[2, 22], [3, 33]]);
  const compacted = flickCompact(hashMapFromList(intWitness, [[1, some(7)], [2, none], [3, some(9)]]));
  assert.deepEqual(hashMapToList(compacted).toSorted((a, b) => a[0] - b[0]), [[1, 7], [3, 9]]);
  const fm = flickFilterMap((v) => (v > 15 ? { _tag: "Success" as const, success: v * 2 } : { _tag: "Failure" as const, failure: "low" }), mapped);
  assert.deepEqual(hashMapToList(fm).toSorted((a, b) => a[0] - b[0]), [[2, 44], [3, 66]]);
  const flat = flickFlatMap((v, k) => hashMapFromList(intWitness, [[k, v], [k + 100, v + 1]]), filtered);
  assert.equal(hashMapSize(flat), 4);
  const united = hashMapUnion(filtered, compacted);
  assert.equal(hashMapSize(united), 3);
});

test("100,000 vs 200,000 appends in a list session run in linear time and preserve the starting list", () => {
  const base: ReadonlyArray<number> = [1, 2, 3];
  const chunk: ReadonlyArray<number> = [42];
  const measure = (count: number): { elapsed: number; out: ReadonlyArray<number> } => {
    const started = performance.now();
    const s = listSessionStart(base);
    for (let i = 0; i < count; i++) s.append(chunk);
    const out = s.end();
    return { elapsed: performance.now() - started, out };
  };

  for (let w = 0; w < 5; w++) {
    measure(100_000);
    measure(200_000);
  }
  let best100 = Infinity;
  let best200 = Infinity;
  let lastOut: ReadonlyArray<number> = [];
  for (let r = 0; r < 15; r++) {
    const r1 = measure(100_000);
    const r2 = measure(200_000);
    if (r1.elapsed < best100) best100 = r1.elapsed;
    if (r2.elapsed < best200) best200 = r2.elapsed;
    lastOut = r2.out;
  }

  assert.deepEqual(base, [1, 2, 3], "starting list must be unchanged");
  assert.equal(lastOut.length, 200_003);
  assert.equal(lastOut[0], 1);
  assert.equal(lastOut[200_002], 42);
  assert.ok(
    best200 < best100 * 2.5,
    `list session append not linear: 100k=${best100.toFixed(2)}ms, 200k=${best200.toFixed(2)}ms (ratio=${(best200 / best100).toFixed(2)}x)`,
  );
});
