// The performance baseline driver: runs all suites (`just perf`) or a single
// suite (`--suite compiler|vm|load|flick-bench`) for parallel scheduled jobs,
// writes target/perf*.json and a Markdown table, and fails when a metric is
// past its budget in tools/perf/budgets.json.
//
//   node tools/perf/index.mjs <flick binary> [--suite all|compiler|vm|load|flick-bench] [--out-dir target]
import { execFileSync } from "node:child_process";
import { appendFileSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { availableParallelism, cpus } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { perModuleRatio, scaling } from "./build-scaling.mjs";
import {
  buildMtl,
  checkCorpus,
  coldStart,
  hovers,
  PLUGIN_CALLS,
  pluginCall,
  processTime,
  resolveGoEnv,
  root,
  RUNS,
  SCALING_WIDTHS,
  soak,
  throughput,
} from "./drivers.mjs";
import { runFlickBench } from "./flick-bench.mjs";
import { report, SUITES } from "./metrics.mjs";
import { replFirstEval } from "./repl.mjs";
import { formatVmComparisonTable, runVmBenchmarks } from "../../vm/bench/perf/vm-benches.mjs";

export { phaseMillis, stageMillis, timingsEvent } from "./build-scaling.mjs";
export { buildMtl, checkCorpus, coldStart, peakRss, processTime } from "./drivers.mjs";
export { budgetOn, failure, METRICS, report, slack, SUITES } from "./metrics.mjs";
export {
  assertChecksum,
  benchCounterValues,
  expectedEnsuringChecksum,
  expectedMtlChecksum,
  expectedNumericChecksum,
  expectedQueueChecksum,
  expectedRowsChecksum,
  expectedStreamChecksum,
  expectedValidationChecksum,
  formatVmComparisonTable,
  nsPerOperation,
  parseVmStats,
} from "../../vm/bench/perf/vm-benches.mjs";

const resolveVmRuntime = (flick) => {
  const vmExe = `flick-vm${process.platform === "win32" ? ".exe" : ""}`;
  const beside = path.join(path.dirname(flick), vmExe);
  if (statSync(beside, { throwIfNoEntry: false })?.isFile()) return beside;
  execFileSync("cargo", ["build-vm-release"], { cwd: root, stdio: "inherit" });
  return path.join(root, "target/release", vmExe);
};

export const parsePerfArgs = (argv) => {
  let flickArg = null;
  let suite = "all";
  let outDir = path.join(root, "target");
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--suite") suite = argv[++i];
    else if (arg === "--out-dir") outDir = path.resolve(argv[++i]);
    else if (!arg.startsWith("-") && flickArg === null) flickArg = arg;
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (suite !== "all" && !Object.hasOwn(SUITES, suite)) {
    throw new Error(`unknown suite \`${suite}\` (expected one of: all, ${Object.keys(SUITES).join(", ")})`);
  }
  return { flick: path.resolve(flickArg ?? "target/release/flick"), suite, outDir };
};

const main = async () => {
  const { flick, suite, outDir } = parsePerfArgs(process.argv.slice(2));
  const build = (dir, args, env = process.env) =>
    execFileSync(flick, ["build", ...args, "--quiet", "--color", "never"], { cwd: path.join(root, dir), stdio: "inherit", env });
  const want = (name) => suite === "all" || suite === name;
  const suffix = suite === "all" ? "" : `-${suite}`;
  const values = {};
  mkdirSync(outDir, { recursive: true });
  writeFileSync(path.join(outDir, `perf${suffix}-environment.json`), `${JSON.stringify({
    suite,
    node: process.versions.node,
    platform: process.platform,
    arch: process.arch,
    cpu: cpus()[0]?.model,
    workers: Math.max(1, Math.min(8, availableParallelism() >> 1)),
    coldStart: "median of 5 fresh processes, spawn to first successful HTTP response, 10 ms polling",
    rss: process.platform === "linux" ? "LSP kernel high-water mark; servers sampled during soak" : "sampled RSS (ps): LSP every 250 ms, servers during soak",
  }, null, 2)}\n`);

  const errors = [];
  let vmRuntime = null;
  let withGo = null;
  const getVmRuntime = () => (vmRuntime ??= resolveVmRuntime(flick));
  const getGoEnv = () => (withGo ??= resolveGoEnv());
  let loadJsonSummary = null;

  try {
    if (want("compiler")) {
      values["repl.first_eval"] = replFirstEval(flick);
      values["repl.first_eval.seeded"] = replFirstEval(flick, { seeded: true });
      values["repl.first_eval.cold"] = replFirstEval(flick, { cold: true });

      values["check.corpus"] = Math.round(checkCorpus(flick));
      console.log(`check corpus: median ${values["check.corpus"]} ms of ${RUNS}`);
      values["fmt.corpus"] = Math.round(checkCorpus(flick, ["fmt", "--check"]));
      console.log(`fmt --check corpus: median ${values["fmt.corpus"]} ms of ${RUNS}`);

      const mtl = buildMtl(flick);
      values["build.mtl.miss"] = mtl.miss;
      values["build.mtl.emit"] = mtl.emit;
      values["build.mtl.hit"] = mtl.hit;
      console.log(`build examples/mtl: rebuild ${mtl.miss} ms (emitting ${mtl.emit} ms), cache hit ${mtl.hit} ms, medians of ${RUNS}`);

      const widths = scaling(flick, SCALING_WIDTHS);
      for (const w of widths) if (w.error) throw new Error(`build of ${w.width} leaf modules: ${w.error}`);
      values["build.scaling.ratio"] = perModuleRatio(widths);
      console.log(`request preparation by width: ${widths.map((w) => `${w.width} leaves ${w.prepare.toFixed(1)} ms`).join(", ")}; ratio ${values["build.scaling.ratio"]}`);

      const { hover, afterEdit, afterDot, afterInterfaceEdit, rss } = hovers(flick);
      values["lsp.hover.p95"] = hover;
      values["lsp.hover_after_edit.p95"] = afterEdit;
      values["lsp.completion_after_dot.p95"] = afterDot;
      values["lsp.hover_after_interface_edit.p95"] = afterInterfaceEdit;
      values["lsp.rss.peak"] = rss;
      values["lsp.soak.rss.growth"] = soak(flick);
    }

    if (want("load")) {
      const goEnv = getGoEnv();
      build("tools/load/json", ["--target", "go", "--out-dir", "dist/go"], goEnv);
      const go = "tools/load/json/dist/go/flick-server";
      values["load.json.go.binary"] = statSync(path.join(root, go)).size;
      values["load.json.go.cold_start"] = await coldStart([go], { port: 3930, path: "/item/{id}" });
      const json = await throughput([go], { port: 3930, path: "/item/{id}", expect: '"item {id}"', client: "http" });
      values["load.json.go.rps"] = json.rps;
      values["load.json.go.rss.peak"] = json.rss;

      const runtimeBin = getVmRuntime();
      build("tools/load/json", ["--target", "vm", "--profile", "release", "--out-dir", "dist/vm"]);
      const vmJsonCmd = [runtimeBin, "run", path.join(root, "tools/load/json/dist/vm/server.fvm")];
      values["load.json.vm.cold_start"] = await coldStart(vmJsonCmd, { port: 3934, path: "/item/{id}" });
      const vmJson = await throughput(vmJsonCmd, { port: 3934, path: "/item/{id}", expect: '"item {id}"', client: "http" });
      values["load.json.vm.rps"] = vmJson.rps;
      values["load.json.vm.rss.peak"] = vmJson.rss;

      build("tools/load/json", ["--target", "js", "--profile", "release", "--out-dir", "dist/js"]);
      const jsJsonCmd = [process.execPath, path.join(root, "tools/load/json/dist/js/flick-server.js")];
      const jsJsonColdStart = await coldStart(jsJsonCmd, { port: 3935, path: "/item/{id}" });
      const jsJson = await throughput(jsJsonCmd, { port: 3935, path: "/item/{id}", expect: '"item {id}"', client: "http" });
      values["load.json.js.cold_start"] = jsJsonColdStart;
      values["load.json.js.rps"] = jsJson.rps;
      values["load.json.js.rss.peak"] = jsJson.rss;

      loadJsonSummary = {
        "VM (flick-vm)": { rps: vmJson.rps, coldStart: values["load.json.vm.cold_start"], rss: vmJson.rss },
        "Go (flick-server)": { rps: json.rps, coldStart: values["load.json.go.cold_start"], rss: json.rss },
        "JS release (node)": { rps: jsJson.rps, coldStart: jsJsonColdStart, rss: jsJson.rss },
      };

      const bench = ["tools/bench/console.fl", "--profile", "release"];
      build(".", [...bench, "--target", "go", "--allow-tool", "go", "--out-dir", "target/perf/console/go"], goEnv);
      values["console.go"] = processTime(path.join(root, "target/perf/console/go/flick-main"));
      build(".", [...bench, "--target", "js", "--runtime", "rt", "--out-dir", "target/perf/console/rt"]);
      values["console.rt"] = processTime("node", ["target/perf/console/rt/flick-main.js"]);

      build("tools/load/ssr", []);
      execFileSync("node", ["tools/load/bundle.mjs", "tools/load/ssr/dist/flick-client.js", "tools/load/ssr/dist/client.js"], {
        cwd: root,
        stdio: "inherit",
      });
      const ssrOptions = {
        port: 3931,
        path: "/render/{id}",
        expect: "request {id}",
        env: { NODE_ENV: "production", CLIENT_JS: "tools/load/ssr/dist/client.js" },
      };
      const ssrCommand = ["node", "tools/load/ssr/dist/flick-server.js"];
      values["load.ssr.cold_start"] = await coldStart(ssrCommand, ssrOptions);
      const ssr = await throughput(ssrCommand, ssrOptions);
      values["load.ssr.rps"] = ssr.rps;
      values["load.ssr.rss.peak"] = ssr.rss;
    }

    if (want("vm")) {
      const runtimeBin = getVmRuntime();
      values["vm.runtime.binary"] = statSync(runtimeBin).size;
      build(".", ["vm/bench/perf/vm-dispatch.fl", "--profile", "release", "--target", "vm", "--out-dir", "target/perf/vm"]);
      values["vm.dispatch"] = processTime(runtimeBin, ["run", "--vm-tier", "engine", "--native", "off", path.join(root, "target/perf/vm/main.fvm")]);
      values["vm.plugin.call"] = pluginCall(flick);
      console.log(`VM plugin call: ${values["vm.plugin.call"]} µs, the median of ${RUNS * 3} runs of ${PLUGIN_CALLS} calls less none`);

      const vmBench = runVmBenchmarks({ root, flick, vmRuntime: runtimeBin, withGo: getGoEnv() });
      Object.assign(values, vmBench.values);
      for (const row of vmBench.comparisons) {
        const s = row.stats;
        console.log(
          `vm bench ${row.name}: VM ${row.vmMs} ms, JS ${row.jsMs} ms, Go ${row.goMs} ms, TS+Effect ${row.tsEffectMs} ms `
          + `(checksum=${row.checksum}, dispatches=${s.instructions_dispatched}, allocs=${s.allocations}, frames=${s.frames}, native=${s.native_calls}, regions=${s.region_calls})`,
        );
      }
      const comparisonMd = formatVmComparisonTable(vmBench.comparisons, loadJsonSummary);
      writeFileSync(path.join(outDir, "perf-vm-comparison.md"), `${comparisonMd}\n`);
    }

    if (want("flick-bench")) {
      const corpus = runFlickBench({ root, flick, vmRuntime: getVmRuntime(), withGo: getGoEnv() });
      Object.assign(values, corpus);
      console.log(`flick-bench: ${Object.entries(corpus).map(([k, v]) => `${k}=${v}`).join(", ")}`);
    }
  } catch (error) {
    errors.push(error.message);
  } finally {
    const budgets = JSON.parse(readFileSync(path.join(root, "tools/perf/budgets.json"), "utf8"));
    const selectedMetrics = suite === "all" ? null : SUITES[suite];
    const result = report(values, budgets, errors, cpus()[0]?.model, selectedMetrics);
    mkdirSync(outDir, { recursive: true });
    writeFileSync(path.join(outDir, `perf${suffix}.json`), `${JSON.stringify(result.rows, null, 2)}\n`);
    writeFileSync(path.join(outDir, `perf${suffix}-errors.json`), `${JSON.stringify(result.errors, null, 2)}\n`);
    console.log(`\n${result.table}`);
    if (process.env.GITHUB_STEP_SUMMARY) {
      const title = suite === "all" ? "Performance" : `Performance (${suite})`;
      appendFileSync(process.env.GITHUB_STEP_SUMMARY, `## ${title}\n\n${result.table}\n`);
    }
    for (const n of result.notes) console.log(`note: ${n}`);
    for (const e of result.errors) console.error(`error: ${e}`);
    if (result.errors.length > 0) process.exitCode = 1;
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
