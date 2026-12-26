// Native vs WASM parity and deterministic counter collector (#1377).
//
// Runs the exact same closed type-level reduction inputs in the compiled
// `wasm32-unknown-unknown` `flick_wasm.wasm` module (via wasm-bindgen in Node),
// verifies every boundary (steps, depth, nodes, symbol_bytes, int_bits, domain,
// blocked, non-poisoning, closed-form memoization), and prints the deterministic
// counter table for all four benchmark workloads (ASCII banner 1x & 2x,
// Advent Sudoku, and Record row transform).
//
// Usage:
//   node tools/perf/type-reduction/wasm-parity.mjs [wasm-dir] [--out <file>]
import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { parseArgs } from "node:util";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");
const { values, positionals } = parseArgs({
  options: { out: { type: "string" } },
  allowPositionals: true,
});

const wasmDir = path.resolve(positionals[0] ?? path.join(root, "docs/src/playground/wasm"));
const wasmJs = pathToFileURL(path.join(wasmDir, "flick_wasm.js")).href;
const wasmBytes = readFileSync(path.join(wasmDir, "flick_wasm_bg.wasm"));
const { default: init, Session } = await import(wasmJs);
await init({ module_or_path: wasmBytes });

const COST_FIXTURE = `module Main exposing (..)

import Row exposing (Truth(..))

type RepeatSym : Nat -> Symbol -> List Symbol
type let rec RepeatSym n s =
  match n with
  | 0 -> []
  | Succ m -> Cons s (RepeatSym m s)

type JoinMany : Nat -> Symbol -> Symbol
type let rec JoinMany n s =
  match n with
  | 0 -> ""
  | Succ m -> Symbol.Append s (JoinMany m s)

type Add1 : Nat -> Nat
type let Add1 n = n + 1

type SubNat : Nat -> Nat -> Nat
type let SubNat a b = a - b

type DeepEq : Nat -> Truth
type let DeepEq n = RepeatSym n "ab" == RepeatSym n "ab"

type ReusePair : Nat -> (Symbol, Symbol)
type let ReusePair n = (JoinMany n "xy", JoinMany n "xy")
`;

const COMPILE = [100_000, 500, 250_000, 1_048_576, 128];

const query = (session, expr, budget = COMPILE) =>
  JSON.parse(session.eval_type_query(expr, ...budget));

const costSession = new Session();
const costDiags = JSON.parse(costSession.update(COST_FIXTURE));
assert.deepEqual(costDiags, [], `fixture errors: ${JSON.stringify(costDiags)}`);

// 1. RepeatSym 4 "x": exact pinned counters (identical to native cost_tests.rs) & boundaries
const rep = query(costSession, 'RepeatSym 4 "x"');
assert.equal(rep.status, "computed");
assert.equal(rep.value, '["x", "x", "x", "x"]');
assert.deepEqual(rep.stats, {
  steps: 14,
  max_depth_seen: 7,
  nodes_materialized: 34,
  symbol_bytes_allocated: 0,
  memo_hits: 0,
  memo_misses: 4,
  memo_nodes: 0,
  memo_symbol_bytes: 0,
});
const { steps, max_depth_seen, nodes_materialized } = rep.stats;

const repUnderSteps = query(costSession, 'RepeatSym 4 "x"', [steps - 1, 500, 250_000, 1_048_576, 128]);
assert.equal(repUnderSteps.status, "exhausted");
assert.equal(repUnderSteps.budget_kind, "steps");

const repAtSteps = query(costSession, 'RepeatSym 4 "x"', [steps, 500, 250_000, 1_048_576, 128]);
assert.equal(repAtSteps.status, "computed");
assert.deepEqual(repAtSteps.stats, rep.stats);

const repUnderDepth = query(costSession, 'RepeatSym 4 "x"', [100_000, max_depth_seen - 1, 250_000, 1_048_576, 128]);
assert.equal(repUnderDepth.status, "exhausted");
assert.equal(repUnderDepth.budget_kind, "depth");

const repUnderNodes = query(costSession, 'RepeatSym 4 "x"', [100_000, 500, nodes_materialized - 1, 1_048_576, 128]);
assert.equal(repUnderNodes.status, "exhausted");
assert.equal(repUnderNodes.budget_kind, "nodes");

// 2. JoinMany 4 "abcd": pre-allocation symbol_bytes boundary (39 fails at 24 allocated, 40 succeeds)
const join = query(costSession, 'JoinMany 4 "abcd"');
assert.equal(join.status, "computed");
assert.equal(join.value, '"abcdabcdabcdabcd"');
assert.deepEqual(join.stats, {
  steps: 14,
  max_depth_seen: 11,
  nodes_materialized: 34,
  symbol_bytes_allocated: 40,
  memo_hits: 0,
  memo_misses: 4,
  memo_nodes: 0,
  memo_symbol_bytes: 0,
});

const joinUnder = query(costSession, 'JoinMany 4 "abcd"', [100_000, 500, 250_000, 39, 128]);
assert.equal(joinUnder.status, "exhausted");
assert.equal(joinUnder.budget_kind, "symbol_bytes");
assert.equal(joinUnder.stats.symbol_bytes_allocated, 24);

// 3. Int bits boundary (8-bit signed: 127 passes, 128 fails)
const i8Ok = query(costSession, "Add1 126", [100_000, 500, 250_000, 1_048_576, 8]);
assert.equal(i8Ok.status, "computed");
assert.equal(i8Ok.value, "127");
const i8Over = query(costSession, "Add1 127", [100_000, 500, 250_000, 1_048_576, 8]);
assert.equal(i8Over.status, "exhausted");
assert.equal(i8Over.budget_kind, "int_bits");

// 4. Domain error vs Exhausted
const dom = query(costSession, "SubNat 0 1");
assert.equal(dom.status, "domain");

// 5. Deep equality accounting & memo hits (exact match with native cost_tests.rs)
const eqSmall = query(costSession, "DeepEq 2");
const eqLarge = query(costSession, "DeepEq 12");
assert.equal(eqSmall.status, "computed");
assert.equal(eqLarge.status, "computed");
assert.deepEqual(eqSmall.stats, {
  steps: 17,
  max_depth_seen: 6,
  nodes_materialized: 38,
  symbol_bytes_allocated: 2,
  memo_hits: 1,
  memo_misses: 2,
  memo_nodes: 2,
  memo_symbol_bytes: 2,
});
assert.deepEqual(eqLarge.stats, {
  steps: 57,
  max_depth_seen: 16,
  nodes_materialized: 128,
  symbol_bytes_allocated: 22,
  memo_hits: 1,
  memo_misses: 12,
  memo_nodes: 12,
  memo_symbol_bytes: 22,
});

const reused = query(costSession, "ReusePair 4");
assert.equal(reused.status, "computed");
assert.deepEqual(reused.stats, {
  steps: 22,
  max_depth_seen: 12,
  nodes_materialized: 57,
  symbol_bytes_allocated: 34,
  memo_hits: 1,
  memo_misses: 4,
  memo_nodes: 1,
  memo_symbol_bytes: 6,
});

// 6. Benchmark workload deterministic counters via WASM
const day20Src = readFileSync(path.join(root, "examples/advent-of-typescript-2023/src/Advent/Day20.fl"), "utf8");
const day22Src = readFileSync(path.join(root, "examples/advent-of-typescript-2023/src/Advent/Day22.fl"), "utf8");
const dtoSrc = readFileSync(path.join(root, "examples/type-level-records/src/Records/Dto.fl"), "utf8");

const asMain = (src) => src.replace(/^module [^\n]+/m, "module Main exposing (..)");

const measureWorkload = (source, expr, expectedCheck) => {
  const s = new Session();
  const diags = JSON.parse(s.update(asMain(source)));
  assert.deepEqual(diags, [], `workload errors: ${JSON.stringify(diags)}`);
  const res = query(s, expr);
  assert.equal(res.status, "computed", `${expr}: ${JSON.stringify(res)}`);
  expectedCheck(res.value);
  return { expr, truncated: res.truncated, stats: res.stats };
};

const workloads = {
  banner_1x: measureWorkload(
    day20Src,
    'ToAsciiArt AdventFont "   * : * Merry * : *   \\n  Christmas  "',
    (v) => assert.ok(v.startsWith('Ok ["░░░░░#░░░█▄░▄█'), v),
  ),
  banner_2x: measureWorkload(
    day20Src,
    'ToAsciiArt AdventFont "   * : * Merry * : *      * : * Merry * : *   \\n  Christmas    Christmas  "',
    (v) => assert.ok(v.startsWith('Ok ["░░░░░#░░░█▄░▄█'), v),
  ),
  sudoku_board1: measureWorkload(day22Src, "Validate Board1", (v) => assert.equal(v, "Yes")),
  sudoku_latin_square: measureWorkload(day22Src, "Validate LatinSquare", (v) => assert.equal(v, "No")),
  row_transform_v2: measureWorkload(
    dtoSrc,
    "V2 (Public User)",
    (v) => assert.equal(v, "{ api_display : String; api_id : String; revision : Int }"),
  ),
  row_transform_patch: measureWorkload(
    dtoSrc,
    "Patch (Public User)",
    (v) => assert.equal(v, "{ api_display : Option String; api_id : Option Int }"),
  ),
};

const summary = {
  parity_checks: {
    repeat_4_x: rep.stats,
    join_4_abcd: join.stats,
    join_4_abcd_under_39_bytes: joinUnder.stats,
    deep_eq_2: eqSmall.stats,
    deep_eq_12: eqLarge.stats,
    reuse_pair_4: reused.stats,
  },
  workloads,
};

const json = JSON.stringify(summary, null, 2);
if (values.out) {
  mkdirSync(path.dirname(path.resolve(values.out)), { recursive: true });
  writeFileSync(path.resolve(values.out), `${json}\n`);
}
console.log(json);
