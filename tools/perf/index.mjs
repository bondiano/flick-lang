// The performance baseline: the time to check the check corpus, to rebuild
// a copy of examples/mtl after an edit and to hit its build cache, the
// language server's hover latency, the throughput of the load servers of
// tools/load at concurrency 16 and the size of the Go one, the size of the
// VM runtime and the time its tier 1 takes to run tools/perf/vm-dispatch.fl,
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

export { phaseMillis, stageMillis, timingsEvent } from "./build-scaling.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

/** Each metric, its unit and which way is better. */
export const METRICS = {
  "check.corpus": { unit: "ms", better: "lower" },
  "build.mtl.miss": { unit: "ms", better: "lower" },
  "build.mtl.emit": { unit: "ms", better: "lower" },
  "build.mtl.hit": { unit: "ms", better: "lower" },
  "build.scaling.ratio": { unit: "x", better: "lower" },
  "lsp.hover.p95": { unit: "ms", better: "lower" },
  "lsp.hover_after_edit.p95": { unit: "ms", better: "lower" },
  "lsp.completion_after_dot.p95": { unit: "ms", better: "lower" },
  "lsp.hover_after_interface_edit.p95": { unit: "ms", better: "lower" },
  "load.json.go.rps": { unit: "req/s", better: "higher" },
  "load.json.go.binary": { unit: "bytes", better: "lower" },
  "vm.runtime.binary": { unit: "bytes", better: "lower" },
  "vm.dispatch": { unit: "ms", better: "lower" },
  "load.ssr.rps": { unit: "req/s", better: "higher" },
  "lsp.rss.peak": { unit: "MiB", better: "lower" },
  "lsp.soak.rss.growth": { unit: "MiB", better: "lower" },
  "load.json.go.rss.peak": { unit: "MiB", better: "lower" },
  "load.ssr.rss.peak": { unit: "MiB", better: "lower" },
  "load.json.go.cold_start": { unit: "ms", better: "lower" },
  "load.ssr.cold_start": { unit: "ms", better: "lower" },
  "console.go": { unit: "ms", better: "lower" },
  "console.rt": { unit: "ms", better: "lower" },
  "repl.first_eval": { unit: "ms", better: "lower" },
  "repl.first_eval.cold": { unit: "ms", better: "lower" },
};

/** The peak in MiB that tools/load and tools/lsp-bench print. */
export const peakRss = (out) => Number(/^RSS, MiB: .*\bpeak ([\d.]+)/m.exec(out)?.[1]);

const RUNS = 5;
/** The widths of the import graph whose request preparation must grow linearly. */
const SCALING_WIDTHS = [100, 1000];
const HOVERS = 50;

/**
 * Why a measurement fails its budget, or null: a lower-is-better value over
 * `budget * (1 + tolerance)`, a higher-is-better one under `budget * (1 - tolerance)`.
 */
export const failure = (metric, value, { budget, tolerance }) => {
  if (budget === null) return null;
  const { unit, better } = METRICS[metric];
  const limit = better === "lower" ? budget * (1 + tolerance) : budget * (1 - tolerance);
  const past = better === "lower" ? value > limit : value < limit;
  return past ? `${metric} is ${value} ${unit}, past its budget of ${budget} ${unit} with a tolerance of ${tolerance * 100}%` : null;
};

/** A note that a measurement beats its budget by a factor of more than `1 + 2 * tolerance`, or null. */
export const slack = (metric, value, { budget, tolerance }) => {
  if (budget === null) return null;
  const { unit, better } = METRICS[metric];
  const far = better === "lower" ? value * (1 + 2 * tolerance) < budget : value > budget * (1 + 2 * tolerance);
  return far ? `${metric} is ${value} ${unit}, well within its budget of ${budget} ${unit}: it can be ${better === "lower" ? "lowered" : "raised"}` : null;
};

/** The budget of `entry` on a runner whose CPU model is `cpu`, and that runner's model when it has its own. */
export const budgetOn = (entry, cpu = "") => {
  const [model, own] = Object.entries(entry.runners ?? {}).find(([model]) => cpu.startsWith(model)) ?? [];
  return own === undefined ? entry : { ...entry, budget: own.budget, runner: model };
};

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

/**
 * Checking the corpus: `flick check` of each area of tests/check/pass, then each
 * project of tests/check/projects, whose expected diagnostics are part of it.
 */
export const checkCorpus = (flick) => {
  const dirs = (dir) =>
    readdirSync(path.join(root, dir), { withFileTypes: true })
      .filter((entry) => entry.isDirectory())
      .map((entry) => entry.name)
      .sort();
  const runs = [
    // area by area: fixtures of different areas may declare the same module
    ...dirs("tests/check/pass").map((d) => ({ args: ["check", `tests/check/pass/${d}`], ok: [0] })),
    // 1 and 2, errors and a usage error such as a bad flick.toml, are what a project may expect;
    // 3, an internal error, or a panic is not
    ...dirs("tests/check/projects").map((p) => ({ args: ["--project", `tests/check/projects/${p}`, "check"], ok: [0, 1, 2] })),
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
export const processTime = (command, args = []) => {
  const once = () => {
    const started = performance.now();
    const { status } = spawnSync(command, args, { cwd: root, stdio: "ignore" });
    if (status !== 0) throw new Error(`${command} ${args.join(" ")} exited with ${status}`);
    return performance.now() - started;
  };
  once();
  return Math.round(median(Array.from({ length: RUNS * 3 }, once)) * 10) / 10;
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
    // bytecode dispatch with no debugger attached, on tier 1 of the runtime
    build(".", ["tools/perf/vm-dispatch.fl", "--profile", "release", "--target", "vm", "--out-dir", "target/perf/vm"]);
    values["vm.dispatch"] = processTime(vmRuntime, ["run", "--vm-tier", "1", path.join(root, "target/perf/vm/main.fvm")]);

    values["repl.first_eval"] = replFirstEval(flick);
    values["repl.first_eval.cold"] = replFirstEval(flick, { cold: true });

    values["check.corpus"] = Math.round(checkCorpus(flick));
    console.log(`check corpus: median ${values["check.corpus"]} ms of ${RUNS}`);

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

/** Reports completed metrics even when a later stage failed. Missing metrics fail the run. */
export const report = (values, budgets, failures = [], cpu = "") => {
  const rows = [];
  const errors = [...failures];
  const notes = [];
  const table = ["| metric | value | unit | budget |", "|---|---:|---|---:|"];
  for (const [metric, { unit }] of Object.entries(METRICS)) {
    const value = values[metric];
    const budget = budgets[metric] && budgetOn(budgets[metric], cpu);
    if (budget === undefined) errors.push(`${metric} has no entry in tools/perf/budgets.json`);
    // a runner's entry without a budget would silently measure nothing against
    if (budget?.runner && budget.budget === undefined) errors.push(`${metric} on ${budget.runner} has no budget in tools/perf/budgets.json`);
    if (!Number.isFinite(value)) {
      errors.push(`${metric} was not measured`);
      table.push(`| ${metric} | — | ${unit} | ${budget?.budget ?? "—"} (not measured) |`);
      continue;
    }
    rows.push({ metric, value, unit });
    const failed = budget && failure(metric, value, budget);
    if (failed) errors.push(budget.runner ? `${failed} on ${budget.runner}` : failed);
    const note = budget && slack(metric, value, budget);
    if (note) notes.push(note);
    const on = budget?.runner ? ` on ${budget.runner}` : "";
    table.push(`| ${metric} | ${value} | ${unit} | ${budget?.budget ?? "—"}${on}${failed ? " (failed)" : ""} |`);
  }
  return { rows, errors, notes, table: table.join("\n") };
};

if (process.argv[1] === fileURLToPath(import.meta.url)) await main();
