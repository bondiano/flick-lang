// Benchmarks of the JS (rt and effect) and Go targets against hand-written JS
// (`tools/bench/native-js/<name>.mjs`) and Go (`tools/bench/native/<name>/main.go`):
// each `tools/bench/*.fl` or `tools/bench/<name>/flick.toml`, and each example
// project of `projects`, is built in release. Counterparts run alternately after
// a warm-up via `rusage` (least user+sys CPU time and least wall time). JS rt,
// JS effect, native JS, Flick Go and native Go must print identical stdout, and
// both `rt / native` and `Go / native` CPU ratios must stay within
// `tools/bench/budgets.json`.
//
//   node tools/bench/index.mjs target/debug/flick [runs]
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readdirSync, readFileSync, statSync } from "node:fs";
import { cpus } from "node:os";
import { basename, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = import.meta.dirname;
const binExt = process.platform === "win32" ? ".exe" : "";
const exe = `flick-main${binExt}`;

/** Programs whose idiomatic Go counterpart mutates in place what Flick keeps persistent. */
export const GO_MUTATED_IN_PLACE = new Set(["hashmap", "trie", "insert_many", "list_append"]);
/** Programs whose idiomatic JS counterpart mutates in place what Flick keeps persistent. */
export const JS_MUTATED_IN_PLACE = new Set(["hashmap", "trie", "classes", "insert_many"]);
export const MUTATED_IN_PLACE = JS_MUTATED_IN_PLACE;

const parseTargetBudget = (entry) => {
  if (typeof entry === "number") return { budget: entry, reason: undefined };
  if (entry && typeof entry === "object" && typeof entry.budget === "number") {
    return { budget: entry.budget, reason: entry.reason };
  }
  return { budget: undefined, reason: undefined };
};

export const parseBudget = (entry, target = "go") => {
  if (entry && typeof entry === "object" && ("go" in entry || "js" in entry)) {
    return parseTargetBudget(entry[target]);
  }
  if (target === "js") return { budget: undefined, reason: undefined };
  return parseTargetBudget(entry);
};

/**
 * Discovers benchmark programs directly in `dir`: either single-file `<name>.fl`
 * programs or self-contained project directories `<name>/flick.toml` (used when
 * a benchmark declares official packages beyond `std`, such as `stream`).
 */
export const discoverBenchPrograms = (dir) => {
  const entries = readdirSync(dir, { withFileTypes: true });
  const found = [];
  for (const entry of entries) {
    if (entry.isFile() && entry.name.endsWith(".fl")) {
      const name = basename(entry.name, ".fl");
      found.push({
        name,
        kind: "file",
        input: [join(dir, entry.name)],
        go: ["--allow-tool", "go"],
      });
    } else if (
      entry.isDirectory() &&
      entry.name !== "fp" &&
      entry.name !== "llvm" &&
      existsSync(join(dir, entry.name, "flick.toml"))
    ) {
      found.push({
        name: entry.name,
        kind: "project",
        input: ["--project", join(dir, entry.name)],
        go: [],
      });
    }
  }
  return found.sort((a, b) => (a.name === "startup" ? -1 : b.name === "startup" ? 1 : a.name.localeCompare(b.name)));
};

export const checkNativeCoverage = (programs, nativeGoDirs, nativeJsFiles, budgets) => {
  // Backwards-compatible 3-arg call support if needed in tests:
  const hasJsArg = Array.isArray(nativeJsFiles);
  const actualBudgets = hasJsArg ? budgets : nativeJsFiles;
  const goSet = new Set(nativeGoDirs);
  const jsSet = hasJsArg ? new Set(nativeJsFiles) : null;
  const errors = [];
  for (const name of programs) {
    if (!goSet.has(name)) {
      errors.push(`${name}: missing native Go program tools/bench/native/${name}/main.go`);
    }
    if (jsSet !== null && !jsSet.has(name)) {
      errors.push(`${name}: missing native JS program tools/bench/native-js/${name}.mjs`);
    }
    const { budget: goBudget } = parseBudget(actualBudgets[name], "go");
    if (!Number.isFinite(goBudget) || goBudget <= 0) {
      errors.push(`${name}: missing positive Go budget in tools/bench/budgets.json`);
    }
    if (jsSet !== null) {
      const { budget: jsBudget } = parseBudget(actualBudgets[name], "js");
      if (!Number.isFinite(jsBudget) || jsBudget <= 0) {
        errors.push(`${name}: missing positive JS budget in tools/bench/budgets.json`);
      }
    }
  }
  return errors;
};

export const evaluateRow = (row, budgets, startupGapCpuMs = 0) => {
  const {
    name,
    rtStdout,
    rtWallMs,
    rtCpuMs,
    effectStdout,
    effectWallMs,
    effectCpuMs,
    hasNativeJs = false,
    nativeJsStdout,
    nativeJsWallMs,
    nativeJsCpuMs,
    goStdout,
    goWallMs,
    goCpuMs,
    goBytes,
    hasNative,
    nativeStdout,
    nativeWallMs,
    nativeCpuMs,
    nativeBytes,
  } = row;

  const jsPrimaryStdout = rtStdout ?? row.jsOutput;
  if (effectStdout !== undefined && rtStdout !== effectStdout) {
    throw new Error(`${name}: rt printed ${JSON.stringify(rtStdout)}, effect printed ${JSON.stringify(effectStdout)}`);
  }
  if (jsPrimaryStdout !== goStdout) {
    throw new Error(`${name}: js printed ${JSON.stringify(jsPrimaryStdout)}, go printed ${JSON.stringify(goStdout)}`);
  }
  if (hasNativeJs && jsPrimaryStdout !== nativeJsStdout) {
    throw new Error(`${name}: js printed ${JSON.stringify(jsPrimaryStdout)}, native-js printed ${JSON.stringify(nativeJsStdout)}`);
  }
  if (hasNative && goStdout !== nativeStdout) {
    throw new Error(`${name}: go printed ${JSON.stringify(goStdout)}, native printed ${JSON.stringify(nativeStdout)}`);
  }

  const mutated = JS_MUTATED_IN_PLACE.has(name) || GO_MUTATED_IN_PLACE.has(name);
  const errors = [];

  let rtRatio = null;
  let rtNoStartupRatio = null;
  let effectRatio = null;
  let jsBudget = null;
  let jsFailed = false;

  if (hasNativeJs) {
    if (!(nativeJsCpuMs > 0)) {
      throw new Error(`${name}: native JS CPU time is ${nativeJsCpuMs} ms; benchmark is too short to form a ratio`);
    }
    rtRatio = Math.round((rtCpuMs / nativeJsCpuMs) * 100) / 100;
    const adjustedRt = name === "startup" ? nativeJsCpuMs : Math.max(0, rtCpuMs - startupGapCpuMs);
    rtNoStartupRatio = Math.round((adjustedRt / nativeJsCpuMs) * 100) / 100;
    effectRatio = Math.round((effectCpuMs / nativeJsCpuMs) * 100) / 100;
    const parsedJs = parseBudget(budgets[name], "js");
    if (!Number.isFinite(parsedJs.budget) || parsedJs.budget <= 0) {
      jsFailed = true;
      errors.push(`${name} has no JS budget in tools/bench/budgets.json`);
    } else {
      jsBudget = parsedJs.budget;
      if (rtRatio > jsBudget) {
        jsFailed = true;
        errors.push(`${name} rt / native is ${rtRatio.toFixed(2)}x, past its budget of ${jsBudget}x`);
      }
    }
  }

  let goRatio = null;
  let goBudget = null;
  let goFailed = false;

  if (hasNative) {
    if (!(nativeCpuMs > 0)) {
      throw new Error(`${name}: native Go CPU time is ${nativeCpuMs} ms; benchmark is too short to form a ratio`);
    }
    goRatio = Math.round((goCpuMs / nativeCpuMs) * 100) / 100;
    const parsedGo = parseBudget(budgets[name], "go");
    if (!Number.isFinite(parsedGo.budget) || parsedGo.budget <= 0) {
      goFailed = true;
      errors.push(`${name} has no Go budget in tools/bench/budgets.json`);
    } else {
      goBudget = parsedGo.budget;
      if (goRatio > goBudget) {
        goFailed = true;
        errors.push(`${name} Go / native is ${goRatio.toFixed(2)}x, past its budget of ${goBudget}x`);
      }
    }
  }

  return {
    name,
    mutated: (hasNativeJs || hasNative) && mutated,
    hasNativeJs,
    rtWallMs: rtWallMs ?? row.jsMs ?? 0,
    rtCpuMs: rtCpuMs ?? row.jsMs ?? 0,
    effectWallMs: effectWallMs ?? row.jsMs ?? 0,
    effectCpuMs: effectCpuMs ?? row.jsMs ?? 0,
    nativeJsWallMs,
    nativeJsCpuMs,
    rtRatio,
    rtNoStartupRatio,
    effectRatio,
    jsBudget,
    jsFailed,
    hasNative,
    goWallMs,
    goCpuMs,
    goBytes,
    nativeWallMs,
    nativeCpuMs,
    nativeBytes,
    ratio: goRatio,
    budget: goBudget,
    failed: goFailed,
    jsFailedOrGoFailed: jsFailed || goFailed,
    error: errors.length > 0 ? errors.join("; ") : null,
  };
};

const formatMegabytes = (bytes) => (Number.isFinite(bytes) && bytes >= 0 ? (bytes / 1e6).toFixed(2) : "—");

const TABLE_HEADER = [
  "| program | rt CPU, ms | JS native, ms | rt / native | w/o startup | effect / native | JS budget | Go CPU, ms | Go native, ms | Go / native | Go budget | Go, MB | native, MB |",
  "| - | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |",
].join("\n");

const formatRow = (r) => {
  const label = r.mutated ? `${r.name}*` : r.name;
  const rtCpu = r.rtCpuMs.toFixed(1);
  const natJs = r.hasNativeJs ? r.nativeJsCpuMs.toFixed(1) : "—";
  const rtRatio = r.hasNativeJs ? r.rtRatio.toFixed(2) : "—";
  const noStart = r.hasNativeJs ? r.rtNoStartupRatio.toFixed(2) : "—";
  const effRatio = r.hasNativeJs ? r.effectRatio.toFixed(2) : "—";
  const jsBud = !r.hasNativeJs
    ? "—"
    : r.jsBudget === null
      ? "— (missing)"
      : `${r.jsBudget}${r.jsFailed ? " (failed)" : ""}`;

  const goCpu = r.goCpuMs.toFixed(1);
  const natGo = r.hasNative ? r.nativeCpuMs.toFixed(1) : "—";
  const goRatio = r.hasNative ? r.ratio.toFixed(2) : "—";
  const goBud = !r.hasNative
    ? "—"
    : r.budget === null
      ? "— (missing)"
      : `${r.budget}${r.failed ? " (failed)" : ""}`;
  const goSize = formatMegabytes(r.goBytes);
  const natSize = r.hasNative ? formatMegabytes(r.nativeBytes) : "—";

  return `| ${label} | ${rtCpu} | ${natJs} | ${rtRatio} | ${noStart} | ${effRatio} | ${jsBud} | ${goCpu} | ${natGo} | ${goRatio} | ${goBud} | ${goSize} | ${natSize} |`;
};

export const formatReport = (rows, meta) => {
  const persistent = rows.filter((r) => !r.mutated);
  const mutated = rows.filter((r) => r.mutated);
  const lines = [
    `${meta.cpu}, Node ${meta.node}, ${meta.go}, GOGC=${meta.gogc}`,
    `load average ${meta.loadBefore} before, ${meta.loadAfter} after`,
    `JS (rt, native, effect) & Go (flick, native): least user+sys CPU (rusage) of ${meta.goRuns} alternated runs after a warm-up, whole process, release`,
    ...(meta.startupModules !== undefined ? [`startup on rt: ${meta.startupModules} ES modules`] : []),
    "",
    TABLE_HEADER,
    ...persistent.map(formatRow),
  ];
  if (mutated.length > 0) {
    lines.push(
      "",
      "Mutated in place in native (* Flick keeps the structure persistent):",
      "",
      TABLE_HEADER,
      ...mutated.map(formatRow),
    );
  }
  return lines.join("\n");
};

const run = (command, args, options = {}) => {
  const result = spawnSync(command, args, { encoding: "utf8", maxBuffer: 1 << 26, ...options });
  if (result.status !== 0) {
    throw new Error(`${command} ${args.join(" ")} failed:\n${result.stderr || result.stdout}`);
  }
  return result.stdout;
};

/** Builds the rusage timing helper into `outDir` and returns its path. */
export const buildRusage = (outDir) => {
  mkdirSync(outDir, { recursive: true });
  const rusageBin = join(outDir, `rusage${binExt}`);
  run("go", ["build", "-o", rusageBin, "."], { cwd: join(here, "rusage") });
  return rusageBin;
};

export const measurePair = (rusageBin, { runs, gogc, goBin, nativeBin, args = [] }) => {
  const raw = run(rusageBin, ["--runs", String(runs), "--gogc", gogc, "--pair", goBin, nativeBin, "--", ...args]);
  return JSON.parse(raw);
};

export const measureGroup = (rusageBin, { runs, gogc = "", cmds }) => {
  const flagArgs = ["--runs", String(runs)];
  if (gogc !== "") flagArgs.push("--gogc", gogc);
  flagArgs.push("--group", JSON.stringify(cmds));
  const raw = run(rusageBin, flagArgs);
  return JSON.parse(raw).items;
};

export const measureSingle = (rusageBin, { runs, gogc, bin, args = [] }) => {
  const raw = run(rusageBin, ["--runs", String(runs), "--gogc", gogc, "--", bin, ...args]);
  return JSON.parse(raw);
};

const countLoadedModules = (nodeBin, entryPath) => {
  const script = [
    'import { registerHooks } from "node:module";',
    "const loaded = [];",
    "registerHooks({ load(url, ctx, next) { loaded.push(url); return next(url, ctx); } });",
    'process.on("beforeExit", () => console.error(JSON.stringify({ total: loaded.length })));',
    `await import(${JSON.stringify(entryPath)});`,
  ].join("\n");
  const res = spawnSync(nodeBin, ["--input-type=module", "-e", script], { encoding: "utf8" });
  if (res.status !== 0) return undefined;
  const line = res.stderr.trim().split("\n").pop();
  try {
    const parsed = JSON.parse(line ?? "");
    return typeof parsed.total === "number" ? parsed.total : undefined;
  } catch {
    return undefined;
  }
};

/** The 1, 5 and 15 minute load averages, where Linux tells them. */
const loadavg = () => {
  try {
    return readFileSync("/proc/loadavg", "utf8").split(" ").slice(0, 3).join(" ");
  } catch {
    return "unknown";
  }
};

const main = () => {
  const [flick, runsArg = "5"] = process.argv.slice(2);
  if (!flick) {
    console.error("usage: index.mjs <flick> [runs]");
    process.exit(2);
  }
  const jsRuns = Number(runsArg);
  if (!Number.isInteger(jsRuns) || jsRuns < 1) {
    console.error(`invalid runs count: ${runsArg}`);
    process.exit(2);
  }
  const runs = jsRuns < 5 ? jsRuns : Math.max(jsRuns, 11);
  const gogc = process.env.GOGC ?? "400";
  const out = join(here, "../../target/bench");
  const nativeDir = join(here, "native");
  const nativeJsDir = join(here, "native-js");
  const nativeOut = join(out, "native");
  mkdirSync(nativeOut, { recursive: true });

  const budgets = JSON.parse(readFileSync(join(here, "budgets.json"), "utf8"));
  const benchPrograms = discoverBenchPrograms(here);
  const programs = benchPrograms.map((p) => p.name);

  const nativeDirs = existsSync(nativeDir)
    ? readdirSync(nativeDir, { withFileTypes: true })
        .filter((d) => d.isDirectory() && existsSync(join(nativeDir, d.name, "main.go")))
        .map((d) => d.name)
    : [];
  const nativeJsFiles = existsSync(nativeJsDir)
    ? readdirSync(nativeJsDir)
        .filter((f) => f.endsWith(".mjs"))
        .map((f) => basename(f, ".mjs"))
    : [];

  const coverageErrors = checkNativeCoverage(programs, nativeDirs, nativeJsFiles, budgets);
  if (coverageErrors.length > 0) {
    for (const e of coverageErrors) console.error(`error: ${e}`);
    process.exit(1);
  }

  const rusageBin = buildRusage(out);
  const loadBefore = loadavg();

  // Example projects timed after the programs, run with `args`; a project
  // grants `go` in its own `[tools]`.
  const projects = [{ name: "exchange", dir: join(here, "../../examples/exchange"), args: ["run"] }];

  const only = process.env.FLICK_BENCH_ONLY
    ? new Set(
        process.env.FLICK_BENCH_ONLY.split(",")
          .map((s) => s.trim())
          .filter(Boolean),
      )
    : null;
  const allJobs = [
    ...benchPrograms.map(({ name, input, go }) => ({
      name,
      input,
      go,
      args: [],
      hasNative: true,
      hasNativeJs: true,
    })),
    ...projects.map(({ name, dir, args }) => ({
      name,
      input: ["--project", dir],
      go: [],
      args,
      hasNative: existsSync(join(nativeDir, name, "main.go")),
      hasNativeJs: existsSync(join(nativeJsDir, `${name}.mjs`)),
    })),
  ];
  const jobs = only ? allJobs.filter((j) => only.has(j.name) || j.name === "startup") : allJobs;

  let startupGapCpuMs = 0;
  let startupModules;
  const evaluated = [];
  for (const { name, input, go: goFlags, args, hasNative, hasNativeJs } of jobs) {
    run(flick, [
      "build",
      ...input,
      "--target",
      "js",
      "--runtime",
      "rt",
      "--profile",
      "release",
      "--out-dir",
      join(out, "js-rt", name),
    ]);
    run(flick, [
      "build",
      ...input,
      "--target",
      "js",
      "--runtime",
      "effect",
      "--profile",
      "release",
      "--out-dir",
      join(out, "js-effect", name),
    ]);
    run(flick, [
      "build",
      ...input,
      "--target",
      "go",
      ...goFlags,
      "--profile",
      "release",
      "--out-dir",
      join(out, "go", name),
    ]);

    const rtMain = join(out, "js-rt", name, "flick-main.js");
    const effectMain = join(out, "js-effect", name, "flick-main.js");
    const nodeBin = process.execPath;

    let rtStats;
    let effectStats;
    let nativeJsStats;
    if (hasNativeJs) {
      const nativeMjs = join(nativeJsDir, `${name}.mjs`);
      [rtStats, nativeJsStats, effectStats] = measureGroup(rusageBin, {
        runs,
        cmds: [
          [nodeBin, rtMain, ...args],
          [nodeBin, nativeMjs, ...args],
          [nodeBin, effectMain, ...args],
        ],
      });
      if (name === "startup") {
        startupGapCpuMs = Math.max(0, rtStats.cpuMinMs - nativeJsStats.cpuMinMs);
        startupModules = countLoadedModules(nodeBin, rtMain);
      }
    } else {
      const projectRuns = Math.min(jsRuns, 3);
      [rtStats, effectStats] = measureGroup(rusageBin, {
        runs: projectRuns,
        cmds: [
          [nodeBin, rtMain, ...args],
          [nodeBin, effectMain, ...args],
        ],
      });
    }

    const goBin = join(out, "go", name, exe);
    const goBytes = statSync(goBin).size;
    if (hasNative) {
      const nativeBin = join(nativeOut, `${name}${binExt}`);
      run("go", ["build", "-o", nativeBin, `./${name}`], { cwd: nativeDir });
      const nativeBytes = statSync(nativeBin).size;
      const pair = measurePair(rusageBin, { runs, gogc, goBin, nativeBin, args });
      evaluated.push(
        evaluateRow(
          {
            name,
            rtStdout: rtStats.stdout,
            rtWallMs: rtStats.wallMinMs,
            rtCpuMs: rtStats.cpuMinMs,
            effectStdout: effectStats.stdout,
            effectWallMs: effectStats.wallMinMs,
            effectCpuMs: effectStats.cpuMinMs,
            hasNativeJs,
            nativeJsStdout: nativeJsStats?.stdout,
            nativeJsWallMs: nativeJsStats?.wallMinMs,
            nativeJsCpuMs: nativeJsStats?.cpuMinMs,
            goStdout: pair.go.stdout,
            goWallMs: pair.go.wallMinMs,
            goCpuMs: pair.go.cpuMinMs,
            goBytes,
            hasNative: true,
            nativeStdout: pair.native.stdout,
            nativeWallMs: pair.native.wallMinMs,
            nativeCpuMs: pair.native.cpuMinMs,
            nativeBytes,
          },
          budgets,
          startupGapCpuMs,
        ),
      );
    } else {
      const single = measureSingle(rusageBin, { runs, gogc, bin: goBin, args });
      evaluated.push(
        evaluateRow(
          {
            name,
            rtStdout: rtStats.stdout,
            rtWallMs: rtStats.wallMinMs,
            rtCpuMs: rtStats.cpuMinMs,
            effectStdout: effectStats.stdout,
            effectWallMs: effectStats.wallMinMs,
            effectCpuMs: effectStats.cpuMinMs,
            hasNativeJs: false,
            goStdout: single.stdout,
            goWallMs: single.wallMinMs,
            goCpuMs: single.cpuMinMs,
            goBytes,
            hasNative: false,
          },
          budgets,
          startupGapCpuMs,
        ),
      );
    }
  }

  const goVersion = run("go", ["version"]).trim().replace(/^go version /, "");
  const report = formatReport(evaluated, {
    cpu: cpus()[0]?.model ?? "unknown CPU",
    node: process.version,
    go: goVersion,
    gogc,
    jsRuns,
    goRuns: runs,
    startupModules,
    loadBefore,
    loadAfter: loadavg(),
  });
  console.log(report);

  const errors = evaluated.flatMap((r) => (r.error ? [r.error] : []));
  for (const e of errors) console.error(`error: ${e}`);
  if (errors.length > 0) process.exitCode = 1;
};

if (process.argv[1] === fileURLToPath(import.meta.url)) main();
