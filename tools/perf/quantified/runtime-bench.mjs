// Multi-backend build, proxy inspection, and runtime timing matrix (#1982).
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, statSync } from "node:fs";
import path from "node:path";

import { measureGroup } from "../../bench/index.mjs";
import { collectVmStats } from "../../../vm/bench/perf/vm-benches.mjs";
import {
  DEFAULT_FEE,
  DEFAULT_SUBTOTAL,
  VARIANTS,
  expectedDynBias,
  expectedLoopChecksum,
  expectedStdout,
  expectedSubtotal,
  generateRuntimeProject,
  writeProjectFiles,
} from "./generate.mjs";
import {
  inspectGoOutput,
  inspectIrProgram,
  inspectJsOutput,
  inspectWasmBinary,
} from "./inspect.mjs";
import {
  BIN_EXT,
  inspectGoSource,
  iterationsForDepth,
  root,
  runBuildOnce,
  summarizeStats,
} from "./process.mjs";

/**
 * Measures Wasm (`wasm/node`) execution directly in Node.js following
 * `tools/wasm-perceus/measure.mjs`: warms on a separate instance, verifies the
 * independent correctness oracle before timing, and collects exact Perceus heap
 * counters when exported by the guest module.
 */
async function measureWasmExecution(
  wasmPath,
  { variant, iterations, base = DEFAULT_SUBTOTAL, fee = DEFAULT_FEE, repeats = 1, runs = 5, warmup = 1 },
) {
  const bytes = readFileSync(wasmPath);
  const mod = await WebAssembly.compile(bytes);

  const exportName = (exportsObj, shortName) => {
    const exact = Object.keys(exportsObj).find(
      (k) => k === shortName || k.endsWith(`.${shortName}`) || k.endsWith(`_${shortName}`),
    );
    if (!exact) {
      throw new Error(`missing Wasm export "${shortName}" in [${Object.keys(exportsObj).join(", ")}]`);
    }
    return exact;
  };

  const readHeapCounters = (exportsObj) => {
    if (typeof exportsObj.flick_heap_allocations !== "function") return null;
    return {
      metric_kind: "direct_counter",
      live_objects: Number(exportsObj.flick_heap_live_objects()),
      live_bytes: Number(exportsObj.flick_heap_live_bytes()),
      peak_live_bytes: Number(exportsObj.flick_heap_peak_live_bytes()),
      allocations: Number(exportsObj.flick_heap_allocations()),
      pool_reuses: Number(exportsObj.flick_heap_reuses()),
      in_place_reuses: Number(exportsObj.flick_heap_in_place_reuses()),
    };
  };

  const expectedSub = expectedSubtotal(base, fee);
  const expectedSum = expectedSub * repeats;
  const expectedCheck = expectedLoopChecksum(iterations, base, fee);

  // Warm-up and independent correctness oracle verification on separate instance(s).
  for (let w = 0; w < warmup; w++) {
    const { exports: g } = await WebAssembly.instantiate(mod);
    const fnSub = g[exportName(g, "run_subtotal")];
    const fnMap = g[exportName(g, "run_mapped")];
    const fnRep = g[exportName(g, "run_repeats")];
    const fnLoop = g[exportName(g, "run_loop")];
    assert.equal(fnSub(base, fee), expectedSub, `wasm variant ${variant} subtotal mismatch`);
    assert.equal(fnMap(base, fee), expectedSub, `wasm variant ${variant} mapped mismatch`);
    assert.equal(fnRep(base, fee), expectedSum, `wasm variant ${variant} repeats mismatch`);
    if (variant === "D") {
      const fnBias = g[exportName(g, "run_dyn_bias")];
      assert.equal(fnBias(base, fee), expectedDynBias(base, fee), "wasm variant D bias mismatch");
    }
    assert.equal(fnLoop(iterations, base, fee), expectedCheck, `wasm variant ${variant} loop checksum mismatch`);
  }

  const wallSamples = [];
  let memoryBefore = null;
  let memoryAfter = null;
  let heapBefore = null;
  let heapAfter = null;

  for (let r = 0; r < runs; r++) {
    const { exports: g } = await WebAssembly.instantiate(mod);
    const fnLoop = g[exportName(g, "run_loop")];
    const memBefore = g.memory?.buffer?.byteLength ?? null;
    const hBefore = readHeapCounters(g);
    const t0 = performance.now();
    const got = fnLoop(iterations, base, fee);
    const dt = performance.now() - t0;
    assert.equal(got, expectedCheck, `wasm variant ${variant} timed checksum mismatch`);
    const memAfter = g.memory?.buffer?.byteLength ?? null;
    const hAfter = readHeapCounters(g);
    if (hAfter && hBefore) {
      assert.equal(hAfter.live_objects, hBefore.live_objects, "wasm heap leak detected (live_objects)");
      assert.equal(hAfter.live_bytes, hBefore.live_bytes, "wasm heap leak detected (live_bytes)");
    }
    wallSamples.push(dt);
    if (r === 0) {
      memoryBefore = memBefore;
      memoryAfter = memAfter;
      heapBefore = hBefore;
      heapAfter = hAfter;
    }
  }

  return {
    oracle_verified: true,
    expected_checksum: expectedCheck,
    wall_ms: summarizeStats(wallSamples),
    linear_memory_bytes_before: memoryBefore,
    linear_memory_bytes_after: memoryAfter,
    direct_counters: heapAfter
      ? {
          ...heapAfter,
          delta_allocations: heapAfter.allocations - (heapBefore?.allocations ?? 0),
          delta_pool_reuses: heapAfter.pool_reuses - (heapBefore?.pool_reuses ?? 0),
          delta_in_place_reuses: heapAfter.in_place_reuses - (heapBefore?.in_place_reuses ?? 0),
        }
      : {
          metric_kind: "unavailable",
          reason: "wasm module did not export flick_heap_* counters",
        },
  };
}

/**
 * Builds, verifies independent correctness oracles, inspects IR/codegen proxies & output bytes,
 * and measures alternated runtime performance across VM, JS, Go, and Wasm (`wasm/node`).
 */
export async function measureRuntimeMatrix({
  flick,
  vmRuntime,
  rusageBin,
  workDir,
  stdCache,
  depths,
  profiles,
  targets,
  baseIterations,
  runtimeRuns,
  warmup,
  gogc,
}) {
  const entries = [];

  for (const depth of depths) {
    const iterations = iterationsForDepth(baseIterations, depth);
    const expected = expectedStdout({
      iterations,
      base: DEFAULT_SUBTOTAL,
      fee: DEFAULT_FEE,
      repeats: 1,
    });

    for (const profile of profiles) {
      const builtByTarget = new Map();
      const irByVariant = {};

      // Stage projects & capture IR + build artifacts for all 4 variants first.
      const projectsByVariant = {};
      const wasmProjectsByVariant = {};
      for (const variant of VARIANTS) {
        const files = generateRuntimeProject({
          variant,
          depth,
          iterations,
          repeats: 1,
          importedClasses: true,
          wasm: false,
        });
        projectsByVariant[variant] = writeProjectFiles(
          path.join(workDir, `rt-d${depth}-${profile}-${variant}`),
          files,
        );
        if (targets.includes("wasm")) {
          const wasmFiles = generateRuntimeProject({
            variant,
            depth,
            iterations,
            repeats: 1,
            importedClasses: true,
            wasm: true,
          });
          wasmProjectsByVariant[variant] = writeProjectFiles(
            path.join(workDir, `rt-wasm-d${depth}-${profile}-${variant}`),
            wasmFiles,
          );
        }

        // Capture portable IR for this `(depth, profile, variant)` once.
        const irOut = path.join(projectsByVariant[variant], "dist-ir");
        const irRes = runBuildOnce(flick, projectsByVariant[variant], stdCache, {
          target: "js-rt",
          profile,
          outDir: irOut,
          emitIr: true,
        });
        assert.equal(irRes.status, 0, `IR build failed d=${depth} ${profile} ${variant}:\n${irRes.stderr}`);
        irByVariant[variant] = inspectIrProgram(
          JSON.parse(readFileSync(path.join(irOut, "program.ir.json"), "utf8")),
        );
      }

      // Build every requested target across A, B, C, D.
      for (const target of targets) {
        const perVariant = {};
        const groupCmds = [];
        const groupVariants = [];

        for (const variant of VARIANTS) {
          const projectDir = target === "wasm" ? wasmProjectsByVariant[variant] : projectsByVariant[variant];
          const outDir = path.join(projectDir, `dist-${target}`);
          const buildRes = runBuildOnce(flick, projectDir, stdCache, {
            target,
            profile,
            outDir,
            emitIr: false,
          });

          if (buildRes.status !== 0) {
            const firstErr =
              buildRes.parsed.diagnostics.find((d) => d.severity === "error" || d.severity === 1)?.message ??
              buildRes.stderr.trim().slice(0, 400);
            if (target === "wasm" && buildRes.parsed.errorCodes.includes("FLICK-P012")) {
              perVariant[variant] = {
                status: "unsupported",
                error_codes: buildRes.parsed.errorCodes,
                reason: firstErr,
                build: {
                  wall_ms: Number(buildRes.wallMs.toFixed(3)),
                  peak_rss_mib: buildRes.peakRssMiB,
                  frontend_ms: buildRes.parsed.frontendMs,
                  backend_ms: buildRes.parsed.backendMs,
                  solver_counters: buildRes.parsed.solverCounters,
                },
              };
              continue;
            }
            throw new Error(
              `build failed for target=${target} profile=${profile} depth=${depth} variant=${variant}:\n${buildRes.stderr}`,
            );
          }

          const buildInfo = {
            wall_ms: Number(buildRes.wallMs.toFixed(3)),
            peak_rss_mib: buildRes.peakRssMiB,
            stages_ms: buildRes.parsed.stagesMs,
            frontend_ms: buildRes.parsed.frontendMs,
            backend_ms: buildRes.parsed.backendMs,
            solver_counters: buildRes.parsed.solverCounters,
            specializations: buildRes.parsed.specializations,
          };

          if (target === "vm") {
            const fvmPath = path.join(outDir, "main.fvm");
            const vmNativeStats = collectVmStats(
              `quantified-d${depth}-${profile}-${variant}-native`,
              vmRuntime,
              fvmPath,
              expected,
              { cwd: root },
            );
            const interpRes = spawnSync(
              vmRuntime,
              ["run", "--vm-tier", "engine", "--native", "off", "--stats-json", "-", fvmPath],
              { cwd: root, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 },
            );
            assert.equal(
              interpRes.status,
              0,
              `vm interp stats failed (${interpRes.status}):\n${interpRes.stderr || interpRes.stdout}`,
            );
            assert.equal(
              interpRes.stdout.trim(),
              expected,
              `vm interp oracle mismatch for d=${depth} ${profile} ${variant}`,
            );
            const vmInterpStats = JSON.parse(interpRes.stderr.trim());
            assert.equal(
              vmInterpStats.allocations,
              vmInterpStats.frees,
              `vm interp heap leak detected for d=${depth} ${profile} ${variant}`,
            );
            perVariant[variant] = {
              status: "ok",
              oracle_verified: true,
              build: buildInfo,
              output_bytes: {
                metric_kind: "direct_size",
                fvm_bytes: statSync(fvmPath).size,
              },
              direct_counters: {
                metric_kind: "direct_counter",
                ...vmInterpStats,
                engine_interp: vmInterpStats,
                engine_native: vmNativeStats,
              },
              codegen_proxies: null,
            };
            groupCmds.push([vmRuntime, "run", fvmPath]);
            groupVariants.push(variant);
          } else if (target === "js-rt" || target === "js-effect") {
            const entryJs = path.join(outDir, "flick-main.js");
            const jsInspect = inspectJsOutput(outDir);
            perVariant[variant] = {
              status: "ok",
              oracle_verified: false,
              build: buildInfo,
              output_bytes: jsInspect.output_bytes,
              direct_counters: {
                metric_kind: "unavailable",
                reason: "Node/JS runtime heap allocation and per-call dictionary counters are not instrumented in flick-main.js; see ir_proxies and codegen_proxies",
              },
              codegen_proxies: jsInspect.codegen_proxies,
            };
            groupCmds.push([process.execPath, entryJs]);
            groupVariants.push(variant);
          } else if (target === "go") {
            const goBin = path.join(outDir, `flick-main${BIN_EXT}`);
            const goSrc = inspectGoSource(flick, projectDir, stdCache, profile);
            const goInspect = inspectGoOutput(goBin, goSrc);
            perVariant[variant] = {
              status: "ok",
              oracle_verified: false,
              build: buildInfo,
              output_bytes: goInspect.output_bytes,
              direct_counters: {
                metric_kind: "unavailable",
                reason: "Go runtime MemStats/AllocsPerRun counters are not emitted by standalone flick-main binaries; see ir_proxies and codegen_proxies",
              },
              codegen_proxies: goInspect.codegen_proxies,
            };
            groupCmds.push([goBin]);
            groupVariants.push(variant);
          } else if (target === "wasm") {
            const wasmPath = path.join(outDir, "program.wasm");
            const loaderPath = path.join(outDir, "program.mjs");
            const wasmInspect = inspectWasmBinary(wasmPath, loaderPath);
            const wasmRun = await measureWasmExecution(wasmPath, {
              variant,
              iterations,
              base: DEFAULT_SUBTOTAL,
              fee: DEFAULT_FEE,
              repeats: 1,
              runs: runtimeRuns,
              warmup,
            });
            perVariant[variant] = {
              status: "ok",
              oracle_verified: wasmRun.oracle_verified,
              build: buildInfo,
              output_bytes: wasmInspect.output_bytes,
              codegen_proxies: wasmInspect.codegen_proxies,
              direct_counters: wasmRun.direct_counters,
              runtime: {
                metric_kind: "direct_timing",
                method: "in-process Node WebAssembly.instantiate fresh instance per sample after warmup",
                wall_ms: wasmRun.wall_ms,
                wall_median_ms: wasmRun.wall_ms.median,
                ns_per_iter: Number(((wasmRun.wall_ms.median * 1e6) / iterations).toFixed(1)),
                linear_memory_bytes_before: wasmRun.linear_memory_bytes_before,
                linear_memory_bytes_after: wasmRun.linear_memory_bytes_after,
              },
            };
          }
        }

        // Run alternated `rusage` timing group across all supported variants for VM / JS / Go.
        if (groupCmds.length > 0) {
          const measured = measureGroup(rusageBin, {
            runs: runtimeRuns,
            gogc: target === "go" ? gogc : "",
            cmds: groupCmds,
          });
          for (let i = 0; i < groupVariants.length; i++) {
            const variant = groupVariants[i];
            const stats = measured[i];
            const got = stats.stdout.trim();
            assert.equal(
              got,
              expected,
              `oracle mismatch on target=${target} profile=${profile} depth=${depth} variant=${variant}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(got)}`,
            );
            perVariant[variant].oracle_verified = true;
            perVariant[variant].runtime = {
              metric_kind: "direct_timing",
              method: `tools/bench/rusage alternated group (${runtimeRuns} runs after 1 warm-up, whole process)`,
              cpu_min_ms: Number(stats.cpuMinMs.toFixed(3)),
              wall_min_ms: Number(stats.wallMinMs.toFixed(3)),
              wall_median_ms: Number(stats.wallMedianMs.toFixed(3)),
              cpu_ns_per_iter: Number(((stats.cpuMinMs * 1e6) / iterations).toFixed(1)),
            };
          }
          // Also time VM Engine interpreted (`--native off`) in an alternated group so
          // dictionary/closure overhead is visible without Cranelift region absorption.
          if (target === "vm") {
            const interpCmds = groupCmds.map(([bin, _run, img]) => [
              bin,
              "run",
              "--vm-tier",
              "engine",
              "--native",
              "off",
              img,
            ]);
            const interpMeasured = measureGroup(rusageBin, {
              runs: runtimeRuns,
              gogc: "",
              cmds: interpCmds,
            });
            for (let i = 0; i < groupVariants.length; i++) {
              const variant = groupVariants[i];
              const stats = interpMeasured[i];
              assert.equal(
                stats.stdout.trim(),
                expected,
                `vm interp timing oracle mismatch d=${depth} ${profile} ${variant}`,
              );
              perVariant[variant].runtime.interp_cpu_min_ms = Number(stats.cpuMinMs.toFixed(3));
              perVariant[variant].runtime.interp_wall_median_ms = Number(stats.wallMedianMs.toFixed(3));
              perVariant[variant].runtime.interp_cpu_ns_per_iter = Number(
                ((stats.cpuMinMs * 1e6) / iterations).toFixed(1),
              );
            }
          }
        }

        builtByTarget.set(target, perVariant);
      }

      entries.push({
        depth,
        profile,
        iterations,
        expected_stdout: expected,
        ir_proxies: irByVariant,
        targets: Object.fromEntries(builtByTarget.entries()),
      });
    }
  }

  return entries;
}
