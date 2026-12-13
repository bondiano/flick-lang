// Reproducible quantified constraint benchmark runner (#1982).
//
// Integrates with existing `tools/bench` (`rusage` alternated CPU/wall timing),
// `tools/perf` (`--timings --diagnostics json`, peak RSS, robust quantiles),
// and `vm/bench/perf` (`flick-vm run --stats-json -`).
//
// Usage:
//   node tools/perf/quantified/run.mjs [flick-binary] [options]
//   node tools/perf/quantified/run.mjs target/release/flick --smoke
//   node tools/perf/quantified/run.mjs target/release/flick --out tools/perf/quantified/results/baseline.json
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { arch, availableParallelism, cpus, platform, release, totalmem } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { buildRusage } from "../../bench/index.mjs";
import {
  measureCompilePhases,
  measureDepthScaling,
  measureRepeatedAndImports,
  measureSolverCases,
} from "./compile-bench.mjs";
import { DEFAULT_FEE, DEFAULT_SUBTOTAL, expectedDynBias, expectedSubtotal } from "./generate.mjs";
import {
  BIN_EXT,
  cmdOut,
  iterationsForDepth,
  loadavg,
  prewarmStdlibCache,
  python3Available,
  root,
  sha256File,
  summarizeStats,
} from "./process.mjs";
import { formatMarkdownReport } from "./report.mjs";
import { measureRuntimeMatrix } from "./runtime-bench.mjs";

export { iterationsForDepth, summarizeStats };

export async function runSuite(options = {}) {
  const flick = path.resolve(options.flick ?? path.join(root, "target/release/flick"));
  const vmRuntime = path.resolve(
    options.vmRuntime ?? path.join(path.dirname(flick), `flick-vm${BIN_EXT}`),
  );
  assert.ok(existsSync(flick), `flick binary not found: ${flick}`);
  if ((options.targets ?? ["vm"]).includes("vm")) {
    assert.ok(existsSync(vmRuntime), `flick-vm binary not found: ${vmRuntime}`);
  }

  const smoke = Boolean(options.smoke);
  const config = options.config ?? "baseline";
  const depths = options.depths ?? (smoke ? [1, 2] : [1, 2, 4, 8, 16, 32]);
  const runtimeDepths = options.runtimeDepths ?? (smoke ? [2] : [1, 2, 4, 8]);
  const repeatsList = options.repeats ?? (smoke ? [1, 2] : [1, 4, 16]);
  const profiles = options.profiles ?? (smoke ? ["release"] : ["release", "debug"]);
  const targets = options.targets ?? ["vm", "js-rt", "go", "wasm"];
  const iterations = options.iterations ?? (smoke ? 200 : 20_000);
  const compileRuns = options.compileRuns ?? (smoke ? 1 : 5);
  const runtimeRuns = options.runtimeRuns ?? (smoke ? 2 : 7);
  const warmup = options.warmup ?? 1;
  const gogc = options.gogc ?? process.env.GOGC ?? "400";

  const tmpParent = path.join(root, "target/tmp");
  mkdirSync(tmpParent, { recursive: true });
  const workDir = mkdtempSync(path.join(tmpParent, "quantified-bench-"));
  const loadBefore = loadavg();
  try {
    const rusageBin = buildRusage(path.join(workDir, "rusage-bin"));
    const stdCache = prewarmStdlibCache(flick, workDir);

    const compileDepth = runtimeDepths.includes(2) ? 2 : runtimeDepths[0];
    const compilePhases = measureCompilePhases({
      flick,
      workDir,
      depth: compileDepth,
      runs: compileRuns,
      warmup,
      iterations,
    });
    const depthScaling = measureDepthScaling({
      flick,
      workDir,
      stdCache,
      depths,
      runs: Math.min(compileRuns, 3),
      iterations,
    });
    const repeatedAndImports = measureRepeatedAndImports({
      flick,
      workDir,
      stdCache,
      depth: compileDepth,
      repeatsList,
      runs: Math.min(compileRuns, 3),
      iterations,
    });
    const solverCases = measureSolverCases({
      flick,
      workDir,
      stdCache,
      depths,
      runs: Math.min(compileRuns, 3),
    });
    const runtimeMatrix = await measureRuntimeMatrix({
      flick,
      vmRuntime,
      rusageBin,
      workDir,
      stdCache,
      depths: runtimeDepths,
      profiles,
      targets,
      baseIterations: iterations,
      runtimeRuns,
      warmup,
      gogc,
    });

    return {
      schema_version: 1,
      suite: "quantified-constraints-1982",
      config,
      meta: {
        date: new Date().toISOString(),
        revision: cmdOut("git", ["rev-parse", "HEAD"]),
        git_dirty: cmdOut("git", ["status", "--short"]).length > 0,
        flick_binary: path.relative(root, flick),
        flick_sha256: sha256File(flick),
        vm_binary: path.relative(root, vmRuntime),
        vm_sha256: sha256File(vmRuntime),
        cpu: cpus()[0]?.model ?? "unknown",
        logical_cpus: availableParallelism(),
        total_ram_gib: Number((totalmem() / 1024 ** 3).toFixed(1)),
        os: `${platform()} ${release()} ${arch()}`,
        rustc: cmdOut("rustc", ["--version"]),
        node: process.version,
        go: cmdOut("go", ["version"]),
        gogc,
        load_before: loadBefore,
        load_after: loadavg(),
        policy: {
          smoke,
          depths,
          runtime_depths: runtimeDepths,
          repeats: repeatsList,
          profiles,
          targets,
          base_iterations: iterations,
          compile_runs: compileRuns,
          runtime_runs: runtimeRuns,
          warmup,
          oracle_subtotal: `${DEFAULT_SUBTOTAL} + ${DEFAULT_FEE} = ${expectedSubtotal()}`,
          oracle_dyn_bias: `${DEFAULT_SUBTOTAL} + ${DEFAULT_FEE} + 1 = ${expectedDynBias()}`,
          peak_rss_method: python3Available()
            ? "python3 resource.getrusage(RUSAGE_CHILDREN).ru_maxrss"
            : "unavailable",
        },
        metric_taxonomy: {
          direct_timing: "Directly measured process wall-clock or OS rusage CPU time",
          direct_counter: "Deterministic counter emitted by compiler (--timings), flick-vm (--stats-json), or Wasm Perceus heap exports",
          direct_size: "Exact emitted artifact byte size on disk",
          structural_proxy: "Static AST/IR/emitted-code count (proxy for dictionary/closure/indirect-call overhead, not a dynamic runtime call count)",
          unavailable: "Runtime instrumentation not exposed by target binary (explicitly not fabricated)",
          unsupported: "Target backend explicitly rejected the variant with a compiler diagnostic",
        },
      },
      compile_phases: compilePhases,
      depth_scaling: depthScaling,
      repeated_and_imports: repeatedAndImports,
      solver_cases: solverCases,
      runtime_matrix: runtimeMatrix,
    };
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { values, positionals } = parseArgs({
    options: {
      "vm-runtime": { type: "string" },
      config: { type: "string", default: "baseline" },
      depths: { type: "string" },
      "runtime-depths": { type: "string" },
      repeats: { type: "string" },
      profiles: { type: "string" },
      targets: { type: "string" },
      iterations: { type: "string" },
      "compile-runs": { type: "string" },
      "runtime-runs": { type: "string" },
      warmup: { type: "string" },
      smoke: { type: "boolean", default: false },
      out: { type: "string" },
      "summary-out": { type: "string" },
    },
    allowPositionals: true,
  });

  const parseNums = (s) => (s ? s.split(",").map((x) => Number(x.trim())) : undefined);
  const parseList = (s) => (s ? s.split(",").map((x) => x.trim()).filter(Boolean) : undefined);

  const report = await runSuite({
    flick: positionals[0],
    vmRuntime: values["vm-runtime"],
    config: values.config,
    depths: parseNums(values.depths),
    runtimeDepths: parseNums(values["runtime-depths"]),
    repeats: parseNums(values.repeats),
    profiles: parseList(values.profiles),
    targets: parseList(values.targets),
    iterations: values.iterations ? Number(values.iterations) : undefined,
    compileRuns: values["compile-runs"] ? Number(values["compile-runs"]) : undefined,
    runtimeRuns: values["runtime-runs"] ? Number(values["runtime-runs"]) : undefined,
    warmup: values.warmup ? Number(values.warmup) : undefined,
    smoke: values.smoke,
  });

  const json = `${JSON.stringify(report, null, 2)}\n`;
  if (values.out) {
    const outPath = path.resolve(values.out);
    mkdirSync(path.dirname(outPath), { recursive: true });
    writeFileSync(outPath, json);
  }
  const summary = formatMarkdownReport(report);
  if (values["summary-out"]) {
    const summaryPath = path.resolve(values["summary-out"]);
    mkdirSync(path.dirname(summaryPath), { recursive: true });
    writeFileSync(summaryPath, `${summary}\n`);
  }
  console.log(summary);
}
