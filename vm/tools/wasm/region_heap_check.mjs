// Regions of `flick-vm-wasm` work on the heap inside the memory of the VM, whose
// place changes when it grows. This grows it by megabytes in one region call.

import assert from "node:assert/strict";
import path from "node:path";

import { buildLibFvm, evalToCompletion } from "./regions_checks.mjs";

const SOURCE = `module App.Grow exposing (grow, many, chosen, waited)

import BigInt
import Int
import Int64
import List
import String

type Tree = Leaf | Node Tree Int String Int64 Tree

build : Int -> Int -> Tree
let build depth at =
  if depth <= 0 then Leaf
  else
    let name = "node " ++ show at
    let wide = Int64.from_int at * 5000000000i64
    Node (build (depth - 1) (at * 2)) at name wide (build (depth - 1) (at * 2 + 1))

names : Tree -> List String -> List String
let names tree found =
  match tree with
  | Leaf -> found
  | Node left _ name _ right -> names right (names left (found ++ [name]))

digest : Tree -> Int -> Int
let digest tree sum =
  match tree with
  | Leaf -> sum
  | Node left at name wide right ->
    let same = if name == "node " ++ show at && wide / 5000000000i64 == Int64.from_int at then at else 0
    digest right (digest left ((sum * 31 + String.length name + same) % 1000003))

numbers : Int -> List Int -> List Int
let numbers n made = if n <= 0 then made else numbers (n - 1) (made ++ [n])

grow : Unit ->{} String
let grow () =
  let made = numbers 8000 []
  let found = names (build 12 1) []
  show (digest (build 15 1) 7) ++ " " ++ show (List.length made) ++ " " ++ show (List.length found)

// from_number keeps this function interpreted, but not the turns of its loop
looped : Int ->{} String
let looped turns =
  let digits = if BigInt.from_number (Int.to_float turns) == None then 1 else 7
  let mut sum = 0
  let mut kept = []
  for item <- List.range 1 turns do
    if item % 1000 == 999 then break
    sum = (sum * 31 + item * digits) % 1000003
    if item % 3 == 0 then kept ++= [sum]
  show sum ++ " " ++ show (List.length kept)

many : Unit ->{} String
let many () = looped 5000

type Steps = Done | Step (Float -> Int) Steps

// it starts with from_number, so all of it is interpreted, but not what applies it
checked : Int -> Float -> Int
let checked n = fun x -> if BigInt.from_number x == None then 0 else n

through : Steps -> Int -> Int
let through steps sum =
  match steps with
  | Done -> sum
  | Step step rest -> through rest ((sum * 31 + step (Int.to_float sum)) % 1000003)

chosen : Unit ->{} String
let chosen () =
  let mut sum = 0
  for n <- List.range 1 200 do
    sum = through (Step (checked n) (Step (checked 5) Done)) sum
  show sum

effect Ask =
  control ask : Int -> Int

asked : Int ->{Ask} Int
let asked turns =
  let mut sum = 0
  let mut names = []
  for item <- List.range 0 turns do
    let got = Ask.ask item
    if got % 7 == 5 then continue
    names ++= [show got]
    sum = (sum * 31 + got) % 1000003
  sum + List.length names

// the turns of a loop wait for the arm, one of which has work to do after them
waited : Unit ->{} String
let waited () =
  let one = try asked 30000 with
    | Ask.ask item -> resume (item * 3)
  let two = try asked 300 with
    | Ask.ask item -> (resume (item + 1) + item) % 1000003
  show one ++ " " ++ show two
`;

export function verifyRegionsOverGrowingHeap(runChecked, vmWasm, flickBin, workDir, env) {
  const image = buildLibFvm(
    runChecked,
    flickBin,
    path.join(workDir, "regions-heap"),
    { "App/Grow.fl": SOURCE },
    env,
    "release",
  );
  const run = (native, name) => {
    const session = new vmWasm.VmSession(JSON.stringify({ preset: "unrestricted", native }));
    session.load_image(image);
    const runs = [1, 2].map(() => ({
      result: evalToCompletion(session, "App.Grow", name, true, 50_000_000),
      live: session.heap_live_bytes(),
    }));
    const { lastCounters } = JSON.parse(session.region_stats());
    session.shutdown();
    session.free();
    assert.deepEqual(runs[1], runs[0], "a run must leave no objects behind");
    return { result: runs[0].result, lastCounters };
  };
  const engine = run(false, "grow");
  const native = run(true, "grow");
  assert.equal(native.result, engine.result, "a growing heap must not change results");
  assert.ok(native.lastCounters.regionCalls >= 1, JSON.stringify(native.lastCounters));
  assert.equal(native.lastCounters.regionBailouts, 0, JSON.stringify(native.lastCounters));
  console.log(
    `vm-wasm native regions over a growing heap: result=${native.result}, regionCalls=${native.lastCounters.regionCalls}`,
  );
  const looped = run(true, "many");
  assert.equal(looped.result, run(false, "many").result, "a native loop must not change results");
  // it has 5000 turns
  assert.ok(looped.lastCounters.instructionsDispatched < 1000, JSON.stringify(looped.lastCounters));
  const chosen = run(true, "chosen");
  assert.equal(chosen.result, run(false, "chosen").result, "an interpreted closure must not change results");
  assert.ok(chosen.lastCounters.regionCalls >= 1, JSON.stringify(chosen.lastCounters));
  const waited = run(true, "waited");
  assert.equal(waited.result, run(false, "waited").result, "a native handler must not change results");
  assert.ok(waited.lastCounters.instructionsDispatched < 1000, JSON.stringify(waited.lastCounters));
}
