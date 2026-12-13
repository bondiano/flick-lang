// Compile-time, depth-scaling, repeated-use, and solver benchmarks (#1982).
import assert from "node:assert/strict";
import { appendFileSync, existsSync, mkdirSync, readFileSync } from "node:fs";
import path from "node:path";

import {
  VARIANTS,
  VARIANT_LABELS,
  generateRuntimeProject,
  generateSolverProject,
  writeProjectFiles,
} from "./generate.mjs";
import { inspectIrProgram } from "./inspect.mjs";
import { iterationsForDepth, runBuildOnce, runCheckOnce, summarizeStats } from "./process.mjs";

/**
 * Measures compile-time cold, warm, consumer-edit, and upstream-edit checks
 * across Variants A, B, C, D at `depth`.
 */
export function measureCompilePhases({ flick, workDir, depth, runs, warmup, iterations }) {
  const results = {};
  for (const variant of VARIANTS) {
    const files = generateRuntimeProject({
      variant,
      depth,
      iterations,
      repeats: 1,
      importedClasses: true,
      wasm: false,
    });

    // 1. Cold check: completely empty XDG_CACHE_HOME per sample (measures full startup + std + project).
    const coldWall = [];
    const coldParse = [];
    const coldCheck = [];
    const coldEntail = [];
    const coldRss = [];
    let coldCounters = null;
    for (let i = 0; i < runs; i++) {
      const proj = writeProjectFiles(path.join(workDir, `compile-cold-${variant}-${i}`), files);
      const cache = path.join(workDir, `cache-cold-${variant}-${i}`);
      mkdirSync(cache, { recursive: true });
      const res = runCheckOnce(flick, proj, cache);
      assert.equal(res.status, 0, `cold check failed for variant ${variant}:\n${res.stderr}`);
      coldWall.push(res.wallMs);
      if (res.parsed.frontendMs.parse !== null) coldParse.push(res.parsed.frontendMs.parse);
      if (res.parsed.frontendMs.check !== null) coldCheck.push(res.parsed.frontendMs.check);
      if (res.parsed.frontendMs.entail !== null) coldEntail.push(res.parsed.frontendMs.entail);
      if (res.peakRssMiB !== null) coldRss.push(res.peakRssMiB);
      coldCounters ??= res.parsed.solverCounters;
    }

    // 2. Warm project check (stdlib + project module cache prewarmed; no edits).
    // Two preheat passes are required when starting from an empty XDG_CACHE_HOME:
    // pass 1 builds the stdlib cache, pass 2 stores project modules against the cached stdlib.
    const warmProj = writeProjectFiles(path.join(workDir, `compile-warm-${variant}`), files);
    const warmCache = path.join(workDir, `cache-warm-${variant}`);
    mkdirSync(warmCache, { recursive: true });
    const warmPreheat = Math.max(2, warmup);
    for (let w = 0; w < warmPreheat; w++) {
      const pre = runCheckOnce(flick, warmProj, warmCache);
      assert.equal(pre.status, 0, `warm preheat failed for variant ${variant}:\n${pre.stderr}`);
    }
    const warmWall = [];
    const warmParse = [];
    const warmRss = [];
    let warmModuleCache = null;
    for (let i = 0; i < runs; i++) {
      const res = runCheckOnce(flick, warmProj, warmCache);
      assert.equal(res.status, 0, `warm check failed for variant ${variant}:\n${res.stderr}`);
      warmWall.push(res.wallMs);
      if (res.parsed.frontendMs.parse !== null) warmParse.push(res.parsed.frontendMs.parse);
      if (res.peakRssMiB !== null) warmRss.push(res.peakRssMiB);
      warmModuleCache ??= res.parsed.moduleCache;
    }

    // 3. Module edit (consumer `Bench.Checkout` body comment edit — re-checks Bench.Checkout against cached Bench.Classes + Bench.Trans .iface).
    const checkoutPath = path.join(warmProj, "src/Bench/Checkout.fl");
    const editConsumerWall = [];
    const editConsumerParse = [];
    const editConsumerCheck = [];
    const editConsumerEntail = [];
    const editConsumerRss = [];
    let editConsumerCounters = null;
    let editConsumerCache = null;
    for (let i = 0; i < runs; i++) {
      appendFileSync(checkoutPath, `\n// bench consumer edit ${i}\n`);
      const res = runCheckOnce(flick, warmProj, warmCache);
      assert.equal(res.status, 0, `consumer edit check failed for variant ${variant}:\n${res.stderr}`);
      editConsumerWall.push(res.wallMs);
      if (res.parsed.frontendMs.parse !== null) editConsumerParse.push(res.parsed.frontendMs.parse);
      if (res.parsed.frontendMs.check !== null) editConsumerCheck.push(res.parsed.frontendMs.check);
      if (res.parsed.frontendMs.entail !== null) editConsumerEntail.push(res.parsed.frontendMs.entail);
      if (res.peakRssMiB !== null) editConsumerRss.push(res.peakRssMiB);
      editConsumerCounters ??= res.parsed.solverCounters;
      editConsumerCache ??= res.parsed.moduleCache;
    }

    // 4. Module edit (upstream `Bench.Trans` comment edit — tests interface-preserving incremental reuse).
    const transPath = path.join(warmProj, "src/Bench/Trans.fl");
    const editUpstreamWall = [];
    const editUpstreamCheck = [];
    const editUpstreamEntail = [];
    let editUpstreamCache = null;
    for (let i = 0; i < runs; i++) {
      appendFileSync(transPath, `\n// bench upstream edit ${i}\n`);
      const res = runCheckOnce(flick, warmProj, warmCache);
      assert.equal(res.status, 0, `upstream edit check failed for variant ${variant}:\n${res.stderr}`);
      editUpstreamWall.push(res.wallMs);
      if (res.parsed.frontendMs.check !== null) editUpstreamCheck.push(res.parsed.frontendMs.check);
      if (res.parsed.frontendMs.entail !== null) editUpstreamEntail.push(res.parsed.frontendMs.entail);
      editUpstreamCache ??= res.parsed.moduleCache;
    }

    results[variant] = {
      label: VARIANT_LABELS[variant],
      depth,
      cold: {
        wall_ms: summarizeStats(coldWall),
        parse_ms: summarizeStats(coldParse),
        check_ms: summarizeStats(coldCheck),
        entail_ms: summarizeStats(coldEntail),
        peak_rss_mib: summarizeStats(coldRss),
        solver_counters: coldCounters,
      },
      warm: {
        wall_ms: summarizeStats(warmWall),
        parse_ms: summarizeStats(warmParse),
        peak_rss_mib: summarizeStats(warmRss),
        module_cache: warmModuleCache,
      },
      edit_consumer: {
        wall_ms: summarizeStats(editConsumerWall),
        parse_ms: summarizeStats(editConsumerParse),
        check_ms: summarizeStats(editConsumerCheck),
        entail_ms: summarizeStats(editConsumerEntail),
        peak_rss_mib: summarizeStats(editConsumerRss),
        solver_counters: editConsumerCounters,
        module_cache: editConsumerCache,
      },
      edit_upstream: {
        wall_ms: summarizeStats(editUpstreamWall),
        check_ms: summarizeStats(editUpstreamCheck),
        entail_ms: summarizeStats(editUpstreamEntail),
        module_cache: editUpstreamCache,
      },
    };
  }
  return results;
}

/**
 * Measures compile-time depth scaling (1, 2, 4, 8, 16, 32) across A, B, C, D
 * using a prewarmed stdlib cache (isolating project parse/check/entail scaling from stdlib cold boot).
 */
export function measureDepthScaling({ flick, workDir, stdCache, depths, runs, iterations }) {
  const rows = [];
  for (const depth of depths) {
    for (const variant of VARIANTS) {
      const files = generateRuntimeProject({
        variant,
        depth,
        iterations: iterationsForDepth(iterations, depth),
        repeats: 1,
        importedClasses: true,
        wasm: false,
      });
      const wall = [];
      const parse = [];
      const check = [];
      const entail = [];
      const rss = [];
      let solverCounters = null;
      let status = "ok";
      let errorCodes = [];
      let errorMessage = null;

      for (let i = 0; i < runs; i++) {
        // Unique project path per run avoids project-module cache reuse while keeping stdlib warm.
        const proj = writeProjectFiles(path.join(workDir, `scale-d${depth}-${variant}-${i}`), files);
        const res = runCheckOnce(flick, proj, stdCache);
        if (res.status !== 0) {
          status = "limit_or_error";
          errorCodes = res.parsed.errorCodes;
          errorMessage =
            res.parsed.diagnostics.find((d) => d.severity === "error" || d.severity === 1)?.message ??
            res.stderr.slice(0, 400);
          solverCounters = res.parsed.solverCounters;
          break;
        }
        wall.push(res.wallMs);
        if (res.parsed.frontendMs.parse !== null) parse.push(res.parsed.frontendMs.parse);
        if (res.parsed.frontendMs.check !== null) check.push(res.parsed.frontendMs.check);
        if (res.parsed.frontendMs.entail !== null) entail.push(res.parsed.frontendMs.entail);
        if (res.peakRssMiB !== null) rss.push(res.peakRssMiB);
        solverCounters ??= res.parsed.solverCounters;
      }

      // Collect debug IR proxies on clean depths to quantify Dict::Apply / Dict::Lambda growth with depth.
      let irProxies = null;
      if (status === "ok") {
        const irProj = writeProjectFiles(path.join(workDir, `scale-ir-d${depth}-${variant}`), files);
        const irOut = path.join(irProj, "dist-ir");
        const irBuild = runBuildOnce(flick, irProj, stdCache, {
          target: "js-rt",
          profile: "debug",
          outDir: irOut,
          emitIr: true,
        });
        const irFile = path.join(irOut, "program.ir.json");
        if (irBuild.status === 0 && existsSync(irFile)) {
          irProxies = inspectIrProgram(JSON.parse(readFileSync(irFile, "utf8")));
        }
      }

      rows.push({
        depth,
        variant,
        label: VARIANT_LABELS[variant],
        status,
        error_codes: errorCodes,
        error_message: errorMessage,
        wall_ms: summarizeStats(wall),
        parse_ms: summarizeStats(parse),
        check_ms: summarizeStats(check),
        entail_ms: summarizeStats(entail),
        peak_rss_mib: summarizeStats(rss),
        solver_counters: solverCounters,
        ir_proxies: irProxies,
      });
    }
  }
  return rows;
}

/**
 * Measures repeated evidence uses (`repeats`) and cross-module (`importedClasses: true`)
 * vs single-module (`importedClasses: false`) class resolution for Variants A and B.
 */
export function measureRepeatedAndImports({ flick, workDir, stdCache, depth, repeatsList, runs, iterations }) {
  const rows = [];
  for (const importedClasses of [true, false]) {
    for (const repeats of repeatsList) {
      for (const variant of ["A", "B"]) {
        const files = generateRuntimeProject({
          variant,
          depth,
          iterations,
          repeats,
          importedClasses,
          wasm: false,
        });
        const wall = [];
        const check = [];
        const entail = [];
        const rss = [];
        let solverCounters = null;
        for (let i = 0; i < runs; i++) {
          const proj = writeProjectFiles(
            path.join(workDir, `rep-imp${importedClasses ? 1 : 0}-r${repeats}-${variant}-${i}`),
            files,
          );
          const res = runCheckOnce(flick, proj, stdCache);
          assert.equal(res.status, 0, `repeated/import check failed:\n${res.stderr}`);
          wall.push(res.wallMs);
          if (res.parsed.frontendMs.check !== null) check.push(res.parsed.frontendMs.check);
          if (res.parsed.frontendMs.entail !== null) entail.push(res.parsed.frontendMs.entail);
          if (res.peakRssMiB !== null) rss.push(res.peakRssMiB);
          solverCounters ??= res.parsed.solverCounters;
        }
        rows.push({
          depth,
          repeats,
          imported_classes: importedClasses,
          variant,
          label: VARIANT_LABELS[variant],
          wall_ms: summarizeStats(wall),
          check_ms: summarizeStats(check),
          entail_ms: summarizeStats(entail),
          peak_rss_mib: summarizeStats(rss),
          solver_counters: solverCounters,
        });
      }
    }
  }
  return rows;
}

/**
 * Measures solver `pass`, `missing` (FLICK-C001), `overlap_quant` (FLICK-C003),
 * and `overlap_global` (FLICK-C003) cases across depths.
 */
export function measureSolverCases({ flick, workDir, stdCache, depths, runs }) {
  const kinds = ["pass", "missing", "overlap_quant", "overlap_global"];
  const rows = [];
  for (const depth of depths) {
    for (const kind of kinds) {
      const { expectedError, files } = generateSolverProject({
        kind,
        depth,
        repeats: 1,
        importedClasses: true,
      });
      const wall = [];
      const parse = [];
      const check = [];
      const entail = [];
      const rss = [];
      let solverCounters = null;
      let observedCodes = [];

      for (let i = 0; i < runs; i++) {
        const proj = writeProjectFiles(path.join(workDir, `solver-${kind}-d${depth}-${i}`), files);
        const res = runCheckOnce(flick, proj, stdCache);
        observedCodes = res.parsed.errorCodes;
        if (expectedError === null) {
          assert.equal(res.status, 0, `solver case ${kind} d=${depth} failed unexpectedly:\n${res.stderr}`);
        } else {
          assert.equal(res.status, 1, `solver case ${kind} d=${depth} should fail with ${expectedError}`);
          assert.ok(
            observedCodes.includes(expectedError),
            `solver case ${kind} d=${depth} expected ${expectedError}, got ${JSON.stringify(observedCodes)}`,
          );
        }
        wall.push(res.wallMs);
        if (res.parsed.frontendMs.parse !== null) parse.push(res.parsed.frontendMs.parse);
        if (res.parsed.frontendMs.check !== null) check.push(res.parsed.frontendMs.check);
        if (res.parsed.frontendMs.entail !== null) entail.push(res.parsed.frontendMs.entail);
        if (res.peakRssMiB !== null) rss.push(res.peakRssMiB);
        solverCounters ??= res.parsed.solverCounters;
      }

      rows.push({
        kind,
        depth,
        expected_error: expectedError,
        observed_errors: [...new Set(observedCodes)],
        oracle_verified: true,
        wall_ms: summarizeStats(wall),
        parse_ms: summarizeStats(parse),
        check_ms: summarizeStats(check),
        entail_ms: summarizeStats(entail),
        peak_rss_mib: summarizeStats(rss),
        solver_counters: solverCounters,
      });
    }
  }
  return rows;
}
