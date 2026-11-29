// A* with an admissible non-consistent heuristic must reopen closed nodes when
// a strictly cheaper path is discovered, matching Dijkstra (#1210).
import assert from "node:assert/strict";
import { test } from "node:test";

import { Option, Result } from "effect";

import { flickAddEdge, flickAddNode, flickAstar, flickDijkstra, flickMake } from "../src/effect/Graph.ts";

const build = (kind: "directed" | "undirected", count: number, edges: ReadonlyArray<readonly [number, number, number]>) => {
  let g = flickMake<number, number, typeof kind>(kind);
  for (let i = 0; i < count; i++) {
    [, g] = flickAddNode(i, g);
  }
  for (const [s, t, w] of edges) {
    const res = flickAddEdge(s, t, w, g);
    assert.ok(Result.isSuccess(res));
    [, g] = res.success;
  }
  return g;
};

const heuristicByNode = (values: ReadonlyArray<number>) => (n: number) => (_t: number) => values[n] ?? 0;

test("flickAstar reopens closed nodes with an admissible non-consistent heuristic", () => {
  const g = build("directed", 4, [
    [0, 1, 3],
    [0, 2, 1],
    [2, 1, 1],
    [1, 3, 3],
  ]);
  const d = flickDijkstra({ source: 0, target: 3, cost: (w) => w }, g);
  const a = flickAstar({ source: 0, target: 3, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0]) }, g);
  assert.ok(Result.isSuccess(d) && Option.isSome(d.success));
  assert.ok(Result.isSuccess(a) && Option.isSome(a.success));
  assert.deepEqual(a.success.value, { path: [0, 2, 1, 3], edges: [1, 2, 3], distance: 5, costs: [1, 1, 3] });
  assert.deepEqual(a.success.value, d.success.value);
});

test("flickAstar handles cascading reopens, undirected graphs, and zero-weight cycles", () => {
  const cascade = build("directed", 5, [
    [0, 1, 5],
    [0, 2, 1],
    [2, 1, 1],
    [1, 3, 1],
    [3, 4, 10],
  ]);
  const ca = flickAstar({ source: 0, target: 4, cost: (w) => w, heuristic: heuristicByNode([0, 0, 10, 0, 0]) }, cascade);
  assert.ok(Result.isSuccess(ca) && Option.isSome(ca.success));
  assert.deepEqual(ca.success.value.path, [0, 2, 1, 3, 4]);
  assert.equal(ca.success.value.distance, 13);

  const undir = build("undirected", 4, [
    [0, 1, 3],
    [0, 2, 1],
    [2, 1, 1],
    [1, 3, 3],
  ]);
  const ua = flickAstar({ source: 0, target: 3, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0]) }, undir);
  assert.ok(Result.isSuccess(ua) && Option.isSome(ua.success));
  assert.deepEqual(ua.success.value.path, [0, 2, 1, 3]);
  assert.equal(ua.success.value.distance, 5);

  const zeroCycle = build("directed", 5, [
    [0, 1, 3],
    [0, 2, 1],
    [2, 1, 1],
    [1, 3, 0],
    [3, 1, 0],
    [1, 4, 3],
  ]);
  const za = flickAstar({ source: 0, target: 4, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0, 0]) }, zeroCycle);
  assert.ok(Result.isSuccess(za) && Option.isSome(za.success));
  assert.deepEqual(za.success.value.path, [0, 2, 1, 4]);
  assert.equal(za.success.value.distance, 5);
});

test("flickAstar preserves boundary and error contracts", () => {
  const g = build("directed", 4, [
    [0, 1, 3],
    [0, 2, 1],
    [2, 1, 1],
    [1, 3, 3],
  ]);
  const same = flickAstar({ source: 0, target: 0, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0]) }, g);
  assert.ok(Result.isSuccess(same) && Option.isSome(same.success));
  assert.deepEqual(same.success.value, { path: [0], edges: [], distance: 0, costs: [] });

  const unreach = flickAstar({ source: 3, target: 0, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0]) }, g);
  assert.ok(Result.isSuccess(unreach) && Option.isNone(unreach.success));

  const neg = build("directed", 2, [[0, 1, -1]]);
  assert.ok(Result.isFailure(flickAstar({ source: 0, target: 1, cost: (w) => w, heuristic: heuristicByNode([0, 0]) }, neg)));
  assert.ok(Result.isFailure(flickAstar({ source: 0, target: 3, cost: (w) => w, heuristic: heuristicByNode([0, Infinity, 4, 0]) }, g)));
  assert.ok(Result.isFailure(flickAstar({ source: 0, target: 99, cost: (w) => w, heuristic: heuristicByNode([0, 0, 4, 0]) }, g)));
});
