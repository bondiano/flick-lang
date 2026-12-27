// Browser/Node WebAssembly loop & pure-region verification for `flick-vm-wasm` (#1032).
//
// Verifies:
// 1. Real WebAssembly integer-loop instantiation & execution (`nativeCalls > 0`,
//    `loopBailouts === 0`) with parity and wall-time comparison (`native: true` vs `false`).
// 2. Real `examples/mtl` higher-order pure-region instantiation & execution (`regionCalls > 0`,
//    `regionBailouts === 0`) with parity and wall-time comparison (`native: true` vs `false`).
// 3. Forced guard-failure bailout hook (`set_force_region_guard_fail(true)` and config
//    `forceRegionGuardFail: true`): triggers real Wasm guard bailout (`regionBailouts > 0`)
//    and replays cleanly on the Engine bytecode with identical output and zero heap leaks.
// 4. Live hot-swap invalidation (`swap_definitions_from_image`) and `unload_module` /
//    `shutdown()` cleanup: evicts stale cached region handles, runs updated code via
//    recompiled browser Wasm, and leaks zero JS `Map` handles (`active_region_handles() === 0`).

import assert from "node:assert/strict";
import { cpSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { performance } from "node:perf_hooks";

import { findSingleFvm } from "./checks.mjs";

// the projects below use std's modules, so they declare this checkout's std
const stdVersion = readFileSync(new URL("../../../packages/std/flick.toml", import.meta.url), "utf8").match(/^version = "(.+)"$/m)[1];

export function buildLibFvm(runChecked, flickBin, workDir, files, env, profile = "debug") {
  const projDir = path.join(workDir, "proj");
  const srcDir = path.join(projDir, "src");
  mkdirSync(srcDir, { recursive: true });
  writeFileSync(
    path.join(projDir, "flick.toml"),
    [
      "schema-version = 1",
      "",
      "[project]",
      'kind = "lib"',
      'source-dir = "src"',
      "",
      "[build]",
      'out-dir = "dist"',
      `profile = "${profile}"`,
      'target = "vm"',
      "",
      "[dependencies]",
      `std = "${stdVersion}"`,
      "",
    ].join("\n"),
  );
  for (const [relPath, contents] of Object.entries(files)) {
    const full = path.join(srcDir, relPath);
    mkdirSync(path.dirname(full), { recursive: true });
    writeFileSync(full, contents);
  }
  runChecked(flickBin, ["build", "--target", "vm", "--out-dir", "dist"], {
    cwd: projDir,
    env,
  });
  return readFileSync(findSingleFvm(path.join(projDir, "dist")));
}

function buildMtlBenchFvm(runChecked, flickBin, repoRoot, workDir, env) {
  const projDir = path.join(workDir, "mtl-proj");
  const srcDir = path.join(projDir, "src");
  mkdirSync(path.join(srcDir, "App"), { recursive: true });
  mkdirSync(path.join(srcDir, "Mtl"), { recursive: true });
  cpSync(path.join(repoRoot, "examples", "mtl", "src", "Mtl"), path.join(srcDir, "Mtl"), {
    recursive: true,
  });
  cpSync(
    path.join(repoRoot, "examples", "mtl", "src", "App", "Plan.fl"),
    path.join(srcDir, "App", "Plan.fl"),
  );
  writeFileSync(
    path.join(projDir, "flick.toml"),
    [
      "schema-version = 1",
      "",
      "[project]",
      'kind = "lib"',
      'source-dir = "src"',
      "",
      "[build]",
      'out-dir = "dist"',
      'profile = "release"',
      'target = "vm"',
      "",
      "[dependencies]",
      `std = "${stdVersion}"`,
      "",
    ].join("\n"),
  );
  writeFileSync(
    path.join(srcDir, "App", "MtlBench.fl"),
    [
      "module App.MtlBench exposing (run_mtl_batch, run_single_plan)",
      "",
      "import App.Plan as Plan",
      "",
      "score_plan : Float -> Float -> List String -> Float",
      "let score_plan budget overhead tasks =",
      "  let (res, st) = Plan.plan { budget = budget; overhead = overhead } tasks",
      "  let done_score =",
      "    match List.length st.completed with",
      "    | 0 -> 0.0",
      "    | 1 -> 10.0",
      "    | 2 -> 20.0",
      "    | _ -> 30.0",
      "  let bonus = match res with | Some _ -> 100.0 | None -> 0.0",
      "  done_score + bonus + st.remaining",
      "",
      "run_single_plan : Unit ->{} Float",
      "let run_single_plan () =",
      '  score_plan 60.0 0.0 ["docs", "tests", "lint"]',
      '    + score_plan 55.0 5.0 ["docs", "lint", "tests"]',
      "",
      "run_mtl_batch : Unit ->{} Float",
      "let run_mtl_batch () =",
      "  let mut i = 0",
      "  let mut total = 0.0",
      "  while i < 400 do",
      '    let s1 = score_plan 60.0 0.0 ["docs", "tests", "lint"]',
      '    let s2 = score_plan 55.0 5.0 ["docs", "lint", "tests"]',
      '    let s3 = score_plan 45.0 0.0 ["docs", "tests", "lint"]',
      "    total = total + s1 + s2 + s3",
      "    i = i + 1",
      "  total",
      "",
    ].join("\n"),
  );
  runChecked(flickBin, ["build", "--target", "vm", "--out-dir", "dist"], {
    cwd: projDir,
    env,
  });
  return readFileSync(findSingleFvm(path.join(projDir, "dist")));
}

export function evalToCompletion(session, moduleName, entryName, mainProtocol = true, sliceFuel = 200_000) {
  const started = JSON.parse(session.start_eval(moduleName, entryName, mainProtocol));
  assert.equal(started.ok, true, `start_eval(${moduleName}.${entryName}) failed: ${JSON.stringify(started)}`);
  for (let i = 0; i < 50_000; i++) {
    const step = JSON.parse(session.step(sliceFuel));
    if (step.status !== "yielded") {
      assert.equal(
        step.status,
        "completed",
        `expected completed for ${moduleName}.${entryName}, got ${JSON.stringify(step)}`,
      );
      assert.equal(
        step.outcome.kind,
        "value",
        `expected value outcome for ${moduleName}.${entryName}, got ${JSON.stringify(step.outcome)}`,
      );
      return step.outcome.rendered;
    }
  }
  throw new Error(`evaluation of ${moduleName}.${entryName} did not finish within step limit`);
}

function verifyNumericLoopRegions(runChecked, vmWasm, flickBin, workDir, env) {
  const fvmBytes = buildLibFvm(
    runChecked,
    flickBin,
    path.join(workDir, "regions-numeric"),
    {
      "App/NumLoop.fl": [
        "module App.NumLoop exposing (run_loop)",
        "",
        "sum_mod : Int -> Int",
        "let sum_mod n =",
        "  let mut acc = 0",
        "  let mut i = n",
        "  while i > 0 do",
        "    acc = acc + i % 7",
        "    i = i - 1",
        "  acc",
        "",
        "run_loop : Unit ->{} Int",
        "let run_loop () = sum_mod 5000000",
        "",
      ].join("\n"),
    },
    env,
    "release",
  );

  // Baseline: the Engine bytecode (`native: false`).
  const t1Session = new vmWasm.VmSession(
    JSON.stringify({ preset: "unrestricted", native: false }),
  );
  assert.equal(t1Session.native_enabled(), false);
  t1Session.load_image(fvmBytes);
  const t1Start = performance.now();
  const t1Result = evalToCompletion(t1Session, "App.NumLoop", "run_loop", true, 500_000);
  const t1Ms = performance.now() - t1Start;
  const t1Stats = JSON.parse(t1Session.region_stats());
  assert.equal(t1Stats.enabled, false);
  assert.equal(t1Stats.lastCounters, null);
  t1Session.shutdown();
  t1Session.free();

  // Browser WebAssembly (`native: true`, default).
  const t2Session = new vmWasm.VmSession(JSON.stringify({ preset: "unrestricted" }));
  assert.equal(t2Session.native_enabled(), true);
  t2Session.load_image(fvmBytes);

  const t2ColdStart = performance.now();
  const t2ColdResult = evalToCompletion(t2Session, "App.NumLoop", "run_loop", true, 500_000);
  const t2ColdMs = performance.now() - t2ColdStart;

  const t2WarmStart = performance.now();
  const t2WarmResult = evalToCompletion(t2Session, "App.NumLoop", "run_loop", true, 500_000);
  const t2WarmMs = performance.now() - t2WarmStart;

  const t2Stats = JSON.parse(t2Session.region_stats());
  assert.equal(t2ColdResult, t1Result, "native cold loop output must match the Engine");
  assert.equal(t2WarmResult, t1Result, "native warm loop output must match the Engine");
  assert.equal(t2Stats.enabled, true);
  assert.equal(t2Stats.available, true);
  assert.ok(t2Stats.cacheLen >= 1, `expected cached native loop, got ${JSON.stringify(t2Stats)}`);
  assert.ok(
    t2Stats.activeHandles >= 1,
    `expected active browser Wasm loop handle, got ${JSON.stringify(t2Stats)}`,
  );
  assert.ok(
    t2Stats.lastCounters !== null && t2Stats.lastCounters.nativeCalls >= 1,
    `expected real browser Wasm native loop execution, got ${JSON.stringify(t2Stats)}`,
  );
  assert.equal(
    t2Stats.lastCounters.loopBailouts,
    0,
    `expected zero loop bailouts on normal run, got ${JSON.stringify(t2Stats)}`,
  );

  t2Session.shutdown();
  t2Session.free();
  assert.equal(
    vmWasm.active_region_handles(),
    0,
    "all browser Wasm loop handles must be freed after shutdown + free",
  );

  const speedup = t2WarmMs > 0 ? t1Ms / t2WarmMs : 0;
  console.log(
    `vm-wasm native numeric loop (5M iters): result=${t1Result}, native=false ${t1Ms.toFixed(1)} ms, native=true cold ${t2ColdMs.toFixed(1)} ms / warm ${t2WarmMs.toFixed(1)} ms (${speedup.toFixed(1)}x), nativeCalls=${t2Stats.lastCounters.nativeCalls}`,
  );
}

function verifyMtlPureRegionsAndGuardBailout(runChecked, vmWasm, flickBin, repoRoot, workDir, env) {
  const fvmBytes = buildMtlBenchFvm(runChecked, flickBin, repoRoot, workDir, env);

  // 1. The Engine (`native: false`).
  const t1Session = new vmWasm.VmSession(
    JSON.stringify({ preset: "unrestricted", native: false }),
  );
  t1Session.load_image(fvmBytes);
  const t1Start = performance.now();
  const t1Result = evalToCompletion(t1Session, "App.MtlBench", "run_mtl_batch", true, 50_000_000);
  const t1Ms = performance.now() - t1Start;
  t1Session.shutdown();
  t1Session.free();

  // 2. Browser WebAssembly (`native: true`).
  const t2Session = new vmWasm.VmSession(
    JSON.stringify({ preset: "unrestricted", native: true }),
  );
  t2Session.load_image(fvmBytes);
  const t2ColdStart = performance.now();
  const t2ColdResult = evalToCompletion(t2Session, "App.MtlBench", "run_mtl_batch", true, 50_000_000);
  const t2ColdMs = performance.now() - t2ColdStart;

  const t2WarmStart = performance.now();
  const t2WarmResult = evalToCompletion(t2Session, "App.MtlBench", "run_mtl_batch", true, 50_000_000);
  const t2WarmMs = performance.now() - t2WarmStart;

  const t2Stats = JSON.parse(t2Session.region_stats());
  assert.equal(t2ColdResult, t1Result, "native cold MTL output must match the Engine");
  assert.equal(t2WarmResult, t1Result, "native warm MTL output must match the Engine");
  assert.equal(t2Stats.enabled, true);
  assert.equal(t2Stats.available, true);
  assert.ok(
    t2Stats.activeHandles >= 1,
    `expected active browser Wasm pure-region handle, got ${JSON.stringify(t2Stats)}`,
  );
  assert.ok(
    t2Stats.lastCounters !== null && t2Stats.lastCounters.regionCalls >= 1,
    `expected real browser Wasm pure-region calls on examples/mtl, got ${JSON.stringify(t2Stats)}`,
  );
  assert.equal(
    t2Stats.lastCounters.regionBailouts,
    0,
    `expected zero region bailouts on normal MTL run, got ${JSON.stringify(t2Stats)}`,
  );

  // 3. Forced guard failure hook: must trigger Wasm guard bailout and replay identically on the Engine.
  const singleExpected = evalToCompletion(t2Session, "App.MtlBench", "run_single_plan", true);
  t2Session.set_force_region_guard_fail(true);
  const heapBeforeBailout = t2Session.heap_live_bytes();
  const bailedResult = evalToCompletion(t2Session, "App.MtlBench", "run_single_plan", true);
  const bailedStats = JSON.parse(t2Session.region_stats());
  const heapAfterFirstBailout = t2Session.heap_live_bytes();
  const bailedResult2 = evalToCompletion(t2Session, "App.MtlBench", "run_single_plan", true);
  const heapAfterSecondBailout = t2Session.heap_live_bytes();

  assert.equal(bailedResult, singleExpected, "forced guard bailout must match normal result");
  assert.equal(bailedResult2, singleExpected, "repeated forced guard bailout must match");
  assert.equal(bailedStats.forceGuardFail, true);
  assert.ok(
    bailedStats.lastCounters !== null &&
      bailedStats.lastCounters.regionCalls >= 1 &&
      bailedStats.lastCounters.regionBailouts >= 1,
    `expected forced guard bailout counters > 0, got ${JSON.stringify(bailedStats)}`,
  );
  assert.equal(
    heapAfterSecondBailout,
    heapAfterFirstBailout,
    `forced guard bailout leaked heap bytes: before=${heapBeforeBailout}, first=${heapAfterFirstBailout}, second=${heapAfterSecondBailout}`,
  );

  // Also test `forceRegionGuardFail: true` directly through constructor JSON config.
  const cfgBailSession = new vmWasm.VmSession(
    JSON.stringify({ preset: "unrestricted", native: true, forceRegionGuardFail: true }),
  );
  cfgBailSession.load_image(fvmBytes);
  const cfgBailedResult = evalToCompletion(cfgBailSession, "App.MtlBench", "run_single_plan", true);
  const cfgBailStats = JSON.parse(cfgBailSession.region_stats());
  assert.equal(cfgBailedResult, singleExpected);
  assert.equal(cfgBailStats.forceGuardFail, true);
  assert.ok(cfgBailStats.lastCounters.regionBailouts >= 1);

  cfgBailSession.shutdown();
  cfgBailSession.free();
  t2Session.shutdown();
  t2Session.free();
  assert.equal(
    vmWasm.active_region_handles(),
    0,
    "all browser Wasm pure-region handles must be freed after shutdown + free",
  );

  const speedup = t2WarmMs > 0 ? t1Ms / t2WarmMs : 0;
  console.log(
    `vm-wasm native examples/mtl batch (400x3 plans): result=${t1Result}, native=false ${t1Ms.toFixed(1)} ms, native=true cold ${t2ColdMs.toFixed(1)} ms / warm ${t2WarmMs.toFixed(1)} ms (${speedup.toFixed(2)}x), regionCalls=${t2Stats.lastCounters.regionCalls}, forcedGuardBailouts=${bailedStats.lastCounters.regionBailouts}`,
  );
}

function verifyHotSwapInvalidationAndCleanup(runChecked, vmWasm, flickBin, workDir, env) {
  const makeSrc = (scaleBody) =>
    [
      "module App.RegionSwap exposing (scale, compute)",
      "",
      "scale : Int -> Int",
      `let scale x = ${scaleBody}`,
      "",
      "compute : Unit ->{} Int",
      "let compute () =",
      "  let mut i = 0",
      "  let mut acc = 0",
      "  while i < 1000 do",
      "    acc = acc + scale i",
      "    i = i + 1",
      "  acc",
      "",
    ].join("\n");

  const v1Bytes = buildLibFvm(
    runChecked,
    flickBin,
    path.join(workDir, "regions-swap-v1"),
    { "App/RegionSwap.fl": makeSrc("x * 2") },
    env,
    "debug",
  );
  const v2Bytes = buildLibFvm(
    runChecked,
    flickBin,
    path.join(workDir, "regions-swap-v2"),
    { "App/RegionSwap.fl": makeSrc("x * 3 + 1") },
    env,
    "debug",
  );

  const session = new vmWasm.VmSession(
    JSON.stringify({ preset: "unrestricted", native: true }),
  );
  session.load_image(v1Bytes);

  // Sum_{i=0..999} (i * 2) = 999000
  const v1Result = evalToCompletion(session, "App.RegionSwap", "compute", true);
  assert.equal(v1Result, "999000");
  const statsV1 = JSON.parse(session.region_stats());
  assert.ok(
    statsV1.lastCounters !== null &&
      (statsV1.lastCounters.regionCalls >= 1 || statsV1.lastCounters.nativeCalls >= 1),
    `expected native execution before hot swap, got ${JSON.stringify(statsV1)}`,
  );
  assert.ok(statsV1.activeHandles >= 1, `expected live handle before swap, got ${JSON.stringify(statsV1)}`);
  assert.equal(statsV1.invalidations, 0);

  // Hot-swap `App.RegionSwap.scale` in the live session.
  const swapReport = JSON.parse(
    session.swap_definitions_from_image(
      v2Bytes,
      JSON.stringify([{ module: "App.RegionSwap", name: "scale" }]),
    ),
  );
  assert.ok(
    swapReport.swapped.some((n) => n.module === "App.RegionSwap" && n.name === "scale"),
    `expected scale in swapped list, got ${JSON.stringify(swapReport)}`,
  );
  assert.ok(
    swapReport.invalidated.some((n) => n.module === "App.RegionSwap" && n.name === "compute"),
    `expected dependent compute in invalidated list, got ${JSON.stringify(swapReport)}`,
  );

  const statsAfterSwap = JSON.parse(session.region_stats());
  assert.ok(
    statsAfterSwap.invalidations >= 1,
    `expected invalidations >= 1 after hot swap, got ${JSON.stringify(statsAfterSwap)}`,
  );
  assert.equal(
    statsAfterSwap.cacheLen,
    0,
    `stale cached region entry must be evicted after hot swap: ${JSON.stringify(statsAfterSwap)}`,
  );
  assert.equal(
    statsAfterSwap.activeHandles,
    0,
    `stale browser Wasm handle must be dropped on invalidation: ${JSON.stringify(statsAfterSwap)}`,
  );

  // Re-run `compute`: must reflect the hot-swapped `scale x = x * 3 + 1` -> Sum_{i=0..999} (3i+1) = 1499500.
  const v2Result = evalToCompletion(session, "App.RegionSwap", "compute", true);
  assert.equal(v2Result, "1499500");
  const statsV2 = JSON.parse(session.region_stats());
  assert.ok(
    statsV2.lastCounters !== null &&
      (statsV2.lastCounters.regionCalls >= 1 || statsV2.lastCounters.nativeCalls >= 1),
    `expected recompiled native execution after hot swap, got ${JSON.stringify(statsV2)}`,
  );
  assert.ok(statsV2.activeHandles >= 1);

  // Unloading the module must also evict cached regions and drop live browser Wasm handles.
  session.unload_module("App.RegionSwap");
  const statsAfterUnload = JSON.parse(session.region_stats());
  assert.equal(
    statsAfterUnload.activeHandles,
    0,
    `unload_module must release browser Wasm handles: ${JSON.stringify(statsAfterUnload)}`,
  );

  session.shutdown();
  session.free();
  assert.equal(
    vmWasm.active_region_handles(),
    0,
    "active_region_handles() must return 0 after shutdown + free",
  );
  console.log(
    `vm-wasm native hot-swap invalidation & cleanup: v1=999000 -> swap(scale) invalidated ${statsAfterSwap.invalidations} region(s) -> v2=1499500 -> unload/shutdown activeHandles=0`,
  );
}

export function verifyBrowserWasmRegions(runChecked, vmWasm, flickBin, repoRoot, workDir, env) {
  assert.equal(
    vmWasm.active_region_handles(),
    0,
    "expected 0 active browser region handles at start of region checks",
  );
  verifyNumericLoopRegions(runChecked, vmWasm, flickBin, workDir, env);
  verifyMtlPureRegionsAndGuardBailout(runChecked, vmWasm, flickBin, repoRoot, workDir, env);
  verifyHotSwapInvalidationAndCleanup(runChecked, vmWasm, flickBin, workDir, env);
}
