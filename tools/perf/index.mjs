// The performance baseline: the time to check the check corpus and to
// `flick fmt --check` it, to rebuild a copy of examples/mtl after an edit
// and to hit its build cache, the language server's hover latency, the
// throughput of the load servers of tools/load at concurrency 16 and the
// size of the Go one, the size of the VM runtime and the time its Engine
// takes to run vm/bench/perf/vm-dispatch.fl,
// the time of a call into a VM plugin from a program on the Engine,
// the resident memory of the language server and those servers at their
// peak, and the time tools/bench/console.fl takes, as a Go executable and on
// Flick's own runtime, to print its lines through a service operation, and
// a fresh REPL's first function call on a warm and on an empty cache
// (repl.mjs). Writes target/perf.json and a table (also to
// $GITHUB_STEP_SUMMARY) and fails when a metric is past its budget in
// budgets.json; a budget of null is only reported. A metric that beats its budget by a factor of more than
// 1 + 2 × tolerance prints a note that the budget can be tightened;
// loosening one takes a `reason` beside it (ratchet.mjs). A budget may name
// `runners`, CPU models (as a prefix of `os.cpus()[0].model`) whose own
// budget replaces it: a hosted runner of another model measures the same
// code faster or slower, and by a different factor for each metric.
//
//   node tools/perf/index.mjs <flick binary>
import { execFileSync, spawnSync } from "node:child_process";
import { appendFileSync, cpSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { availableParallelism, cpus } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { startServer, startupTimes, stopServer } from "../load/server-start.mjs";
import { perModuleRatio, scaling, stageMillis, timingsEvent } from "./build-scaling.mjs";
import { replFirstEval } from "./repl.mjs";
import { report } from "./metrics.mjs";
import { runFlickBench } from "./flick-bench.mjs";
import { formatVmComparisonTable, runVmBenchmarks } from "../../vm/bench/perf/vm-benches.mjs";

export { phaseMillis, stageMillis, timingsEvent } from "./build-scaling.mjs";
export { budgetOn, failure, METRICS, report, slack } from "./metrics.mjs";
export {
  assertChecksum,
  benchCounterValues,
  expectedMtlChecksum,
  expectedNumericChecksum,
  expectedValidationChecksum,
  formatVmComparisonTable,
  parseVmStats,
} from "../../vm/bench/perf/vm-benches.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

/** The peak in MiB that tools/load and tools/lsp-bench print. */
export const peakRss = (out) => Number(/^RSS, MiB: .*\bpeak ([\d.]+)/m.exec(out)?.[1]);

const RUNS = 5;
/** The widths of the import graph whose request preparation must grow linearly. */
const SCALING_WIDTHS = [100, 1000];
const HOVERS = 50;

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

/**
 * Checking the corpus: `flick check` of each area of tests/check/pass, then each
 * project of tests/check/projects, whose expected diagnostics are part of it.
 * With `["fmt", "--check"]` it times formatting them instead, which exits 1
 * where a file would be laid out anew.
 */
export const checkCorpus = (flick, command = ["check"]) => {
  const laid = command[0] === "fmt" ? [1] : [];
  const dirs = (dir) =>
    readdirSync(path.join(root, dir), { withFileTypes: true })
      .filter((entry) => entry.isDirectory())
      .map((entry) => entry.name)
      .sort();
  const runs = [
    // area by area: fixtures of different areas may declare the same module
    ...dirs("tests/check/pass").map((d) => ({ args: ["--project", "tests/check/pass/flick.toml", ...command, `tests/check/pass/${d}`], ok: [0, ...laid] })),
    // 1 and 2, errors and a usage error such as a bad flick.toml, are what a project may expect;
    // 3, an internal error, or a panic is not
    ...dirs("tests/check/projects").map((p) => ({ args: ["--project", `tests/check/projects/${p}`, ...command], ok: [0, 1, 2] })),
  ];
  const once = () => {
    const started = performance.now();
    for (const { args, ok } of runs) {
      const { status } = spawnSync(flick, ["--color", "never", ...args], { cwd: root, stdio: "ignore" });
      if (!ok.includes(status)) throw new Error(`flick ${args.join(" ")} exited with ${status}`);
    }
    return performance.now() - started;
  };
  once();
  return median(Array.from({ length: RUNS }, once));
};

/**
 * Building a copy of examples/mtl for js: the wall time of a fresh process after a
 * comment line is appended to one module, its "Emitting backend output" stage, and
 * the wall time of a fresh process that hits the build cache.
 */
export const buildMtl = (flick) => {
  // inside the repository, so packages resolve as they do for examples/mtl
  const dir = path.join(root, "target/perf/build-mtl");
  rmSync(dir, { recursive: true, force: true });
  cpSync(path.join(root, "examples/mtl"), dir, {
    recursive: true,
    filter: (source) => !/[\\/](\.flick|dist|node_modules)$/.test(source),
  });
  const edited = path.join(dir, "src/App/Capabilities.fl");
  const once = () => {
    const started = performance.now();
    const args = ["build", "--target", "js", "--timings", "--diagnostics", "json", "--color", "never"];
    const { status, stderr } = spawnSync(flick, args, { cwd: dir, encoding: "utf8" });
    const wall = performance.now() - started;
    if (status !== 0) throw new Error(`flick build of examples/mtl exited with ${status}:\n${stderr}`);
    return { wall, emit: stageMillis(timingsEvent(stderr), "Emitting backend output") };
  };
  once();
  const misses = Array.from({ length: RUNS }, (_, i) => {
    appendFileSync(edited, `// perf ${i}\n`);
    return once();
  });
  const hits = Array.from({ length: RUNS }, once);
  return {
    miss: Math.round(median(misses.map((r) => r.wall))),
    emit: Math.round(median(misses.map((r) => r.emit))),
    hit: Math.round(median(hits.map((r) => r.wall))),
  };
};

/** The p95 of the hovers and of the hovers after an edit, from `lsp-bench --repeat`. */
const hovers = (flick) => {
  const out = execFileSync(
    "node",
    ["tools/lsp-bench/index.mjs", "--repeat", String(HOVERS), flick, "examples/mtl/src/Mtl/StateT.fl", "22:5"],
    { cwd: root, encoding: "utf8" },
  );
  process.stdout.write(out);
  const p95 = (label) => Number(new RegExp(`^${label}, \\d+ samples +p50 +[\\d.]+ ms +p95 +([\\d.]+) ms`, "m").exec(out)[1]);
  return {
    hover: p95("hover"),
    afterEdit: p95("hover after edit"),
    afterDot: p95("completion after a dot"),
    afterInterfaceEdit: p95("hover after an interface edit"),
    rss: peakRss(out),
  };
};

/** How much the server's memory grew over the documents `lsp-bench/soak` opened and closed once each. */
const soak = (flick) => {
  const out = execFileSync("node", ["tools/lsp-bench/soak.mjs", flick, "examples/mtl/src/Mtl/StateT.fl"], { cwd: root, encoding: "utf8" });
  process.stdout.write(out);
  return Number(/^RSS, MiB: growth ([\d.]+)/m.exec(out)?.[1]);
};

/** The median wall time in ms of `3 * RUNS` fresh processes of `command`, its stdout discarded, after a warm-up. */
export const processTime = (command, args = [], options = {}) => {
  const once = () => {
    const started = performance.now();
    const { status } = spawnSync(command, args, { cwd: root, stdio: "ignore", ...options });
    if (status !== 0) throw new Error(`${command} ${args.join(" ")} exited with ${status}`);
    return performance.now() - started;
  };
  once();
  return Math.round(median(Array.from({ length: RUNS * 3 }, once)) * 10) / 10;
};

/** Calls of the VM plugin in vm.plugin.call: enough that they, not the process, dominate its time. */
const PLUGIN_CALLS = 200000;

/**
 * The time in µs of a call into a VM plugin from a program on the Engine:
 * `flick run` of a copy of the bytes sample of vm/tests/plugin-bytes, mixing
 * 1 KiB `PLUGIN_CALLS` times, less the same run with no call, per call. Each
 * call moves the buffer to the plugin, which changes it in place and moves it
 * back, so no call copies its bytes.
 */
const pluginCall = (flick) => {
  const dir = path.join(root, "target/perf/plugin-bytes");
  rmSync(dir, { recursive: true, force: true });
  cpSync(path.join(root, "vm/tests/plugin-bytes"), dir, {
    recursive: true,
    filter: (source) => !/[\\/](\.flick|dist|target)$/.test(source),
  });
  const env = { ...process.env, FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? path.join(root, "packages/std") };
  const run = (calls) => processTime(
    flick,
    ["run", "--target", "vm", "--vm-tier", "engine", "--native", "off", "--", "mix", "1024", String(calls)],
    { cwd: dir, env },
  );
  const none = run(0);
  return Math.round(((run(PLUGIN_CALLS) - none) * 1000 / PLUGIN_CALLS) * 100) / 100;
};

/** Spawn to the first successful HTTP response; fresh processes, no warm-up. */
export const coldStart = async (command, { port, path: route, env = {} }, runs = RUNS) =>
  Math.round(median(await startupTimes(command, {
    url: `http://127.0.0.1:${port}${route.replace("{id}", "cold")}`, env, cwd: root, pollMs: 10,
  }, runs)));

/** Requests per second at 16 clients, the median of tools/load's runs, of the server `command` starts. */
const throughput = async (command, { port, path: route, expect, env = {}, client = "fetch" }) => {
  const { child: server } = await startServer(command, {
    url: `http://127.0.0.1:${port}${route.replace("{id}", "warm")}`, env, cwd: root, pollMs: 10,
  });
  try {
    // Go JSON selects direct GETs because fetch limits its throughput even
    // with workers. SSR keeps its historical client for comparable results.
    const workers = String(Math.max(1, Math.min(8, availableParallelism() >> 1)));
    const out = execFileSync(
      "node",
      [
        "tools/load/index.mjs",
        ...["--url", `http://127.0.0.1:${port}${route}`, "--expect", expect, "--levels", "16"],
        ...["--warmup", "5", "--run", "5", "--runs", "3", "--soak", "1", "--idle", "0", "--client", client, "--workers", workers, "--pid", String(server.pid)],
      ],
      { cwd: root, encoding: "utf8" },
    );
    process.stdout.write(out);
    return { rps: Number(/^\| median \| 16 \| (\d+) \|/m.exec(out)[1]), rss: peakRss(out) };
  } finally {
    await stopServer(server);
  }
};

const main = async () => {
  const flick = path.resolve(process.argv[2] ?? "target/release/flick");
  const build = (dir, args, env = process.env) =>
    execFileSync(flick, ["build", ...args, "--quiet", "--color", "never"], { cwd: path.join(root, dir), stdio: "inherit", env });
  const values = {};
  mkdirSync(path.join(root, "target"), { recursive: true });
  writeFileSync(path.join(root, "target/perf-environment.json"), `${JSON.stringify({
    node: process.versions.node,
    platform: process.platform,
    arch: process.arch,
    cpu: cpus()[0]?.model,
    workers: Math.max(1, Math.min(8, availableParallelism() >> 1)),
    coldStart: "median of 5 fresh processes, spawn to first successful HTTP response, 10 ms polling",
    rss: process.platform === "linux" ? "LSP kernel high-water mark; servers sampled during soak" : "sampled RSS (ps): LSP every 250 ms, servers during soak",
  }, null, 2)}\n`);

  const errors = [];
  try {
    const vmExe = `flick-vm${process.platform === "win32" ? ".exe" : ""}`;
    let vmRuntime = path.join(path.dirname(flick), vmExe);
    if (!statSync(vmRuntime, { throwIfNoEntry: false })?.isFile()) {
      execFileSync("cargo", ["build", "--release", "-p", "flick-vm", "--bin", "flick-vm"], { cwd: root, stdio: "inherit" });
      vmRuntime = path.join(root, "target/release", vmExe);
    }
    values["vm.runtime.binary"] = statSync(vmRuntime).size;
    // bytecode dispatch with no debugger attached, on the Engine of the runtime
    build(".", ["vm/bench/perf/vm-dispatch.fl", "--profile", "release", "--target", "vm", "--out-dir", "target/perf/vm"]);
    values["vm.dispatch"] = processTime(vmRuntime, ["run", "--vm-tier", "engine", "--native", "off", path.join(root, "target/perf/vm/main.fvm")]);
    // a call into a VM plugin: `flick run` links the plugins packages ship
    values["vm.plugin.call"] = pluginCall(flick);
    console.log(`VM plugin call: ${values["vm.plugin.call"]} µs, the median of ${RUNS * 3} runs of ${PLUGIN_CALLS} calls less none`);

    values["repl.first_eval"] = replFirstEval(flick);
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

    // the binary's budget is that of the Go in runtime-go/go.mod, which CI sets up: a newer
    // Go builds a bigger one, so a local run builds with that version, which Go fetches once
    const version = /^go (\S+)$/m.exec(readFileSync(path.join(root, "runtime-go/go.mod"), "utf8"))[1];
    const goroot = execFileSync("go", ["env", "GOROOT"], {
      env: { ...process.env, GOTOOLCHAIN: `go${version}` },
      encoding: "utf8",
    }).trim();
    const withGo = { ...process.env, PATH: `${path.join(goroot, "bin")}${path.delimiter}${process.env.PATH}` };
    build("tools/load/json", ["--target", "go", "--out-dir", "dist/go"], withGo);
    const go = "tools/load/json/dist/go/flick-server";
    values["load.json.go.binary"] = statSync(path.join(root, go)).size;
    values["load.json.go.cold_start"] = await coldStart([go], { port: 3930, path: "/item/{id}" });
    const json = await throughput([go], { port: 3930, path: "/item/{id}", expect: '"item {id}"', client: "http" });
    values["load.json.go.rps"] = json.rps;
    values["load.json.go.rss.peak"] = json.rss;

    // Load.Json on standalone flick-vm runtime (budgeted) and on JS release (budgeted & comparison point)
    build("tools/load/json", ["--target", "vm", "--profile", "release", "--out-dir", "dist/vm"]);
    const vmJsonCmd = [vmRuntime, "run", path.join(root, "tools/load/json/dist/vm/server.fvm")];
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

    // Ported VM workloads (`numeric`, `validation`, `mtl`) across VM, JS release, Go, and TS+Effect
    const vmBench = runVmBenchmarks({ root, flick, vmRuntime, withGo });
    Object.assign(values, vmBench.values);
    for (const row of vmBench.comparisons) {
      const s = row.stats;
      console.log(
        `vm bench ${row.name}: VM ${row.vmMs} ms, JS ${row.jsMs} ms, Go ${row.goMs} ms, TS+Effect ${row.tsEffectMs} ms `
        + `(checksum=${row.checksum}, dispatches=${s.instructions_dispatched}, allocs=${s.allocations}, frames=${s.frames}, native=${s.native_calls}, regions=${s.region_calls})`,
      );
    }
    const comparisonMd = formatVmComparisonTable(vmBench.comparisons, {
      "VM (flick-vm)": { rps: vmJson.rps, coldStart: values["load.json.vm.cold_start"], rss: vmJson.rss },
      "Go (flick-server)": { rps: json.rps, coldStart: values["load.json.go.cold_start"], rss: json.rss },
      "JS release (node)": { rps: jsJson.rps, coldStart: jsJsonColdStart, rss: jsJson.rss },
    });
    writeFileSync(path.join(root, "target/perf-vm-comparison.md"), `${comparisonMd}\n`);

    // the flick-bench corpus (bench-pin.json): VM ns per instruction and Flick's ratios to Rust
    const corpus = runFlickBench({ root, flick, vmRuntime, withGo });
    Object.assign(values, corpus);
    console.log(`flick-bench: ${Object.entries(corpus).map(([k, v]) => `${k}=${v}`).join(", ")}`);

    // a service operation per line: the Go executable, and Flick's own runtime on Node
    const bench = ["tools/bench/console.fl", "--profile", "release"];
    build(".", [...bench, "--target", "go", "--allow-tool", "go", "--out-dir", "target/perf/console/go"], withGo);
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

  } catch (error) {
    errors.push(error.message);
  } finally {
    const budgets = JSON.parse(readFileSync(path.join(root, "tools/perf/budgets.json"), "utf8"));
    const result = report(values, budgets, errors, cpus()[0]?.model);
    mkdirSync(path.join(root, "target"), { recursive: true });
    writeFileSync(path.join(root, "target/perf.json"), `${JSON.stringify(result.rows, null, 2)}\n`);
    writeFileSync(path.join(root, "target/perf-errors.json"), `${JSON.stringify(result.errors, null, 2)}\n`);
    console.log(`\n${result.table}`);
    if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, `## Performance\n\n${result.table}\n`);
    for (const n of result.notes) console.log(`note: ${n}`);
    for (const e of result.errors) console.error(`error: ${e}`);
    if (result.errors.length > 0) process.exitCode = 1;
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
