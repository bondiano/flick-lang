// Benchmarks of the JS and Go targets, and of the Go output against the same
// program written in Go (`tools/bench/native/<name>/main.go`): each
// `tools/bench/*.fl`, and each example project of `projects`, is built in
// release. Node runs `runs` times after a warm-up (median wall time). The
// Flick Go executable and its native Go counterpart run alternately `runs`
// times after a warm-up at the same `GOGC` (400 unless set in the environment),
// timed through `os.ProcessState` rusage (least user+sys CPU time and least
// wall time). JS, Flick Go and native Go must print identical stdout, and
// each `Go / native` CPU ratio must stay within `tools/bench/budgets.json`.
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
export const MUTATED_IN_PLACE = new Set(["hashmap", "trie"]);

export const parseBudget = (entry) => {
  if (typeof entry === "number") return { budget: entry, reason: undefined };
  if (entry && typeof entry === "object" && typeof entry.budget === "number") {
    return { budget: entry.budget, reason: entry.reason };
  }
  return { budget: undefined, reason: undefined };
};

export const checkNativeCoverage = (programs, nativeDirs, budgets) => {
  const nativeSet = new Set(nativeDirs);
  const errors = [];
  for (const name of programs) {
    if (!nativeSet.has(name)) {
      errors.push(`${name}: missing native Go program tools/bench/native/${name}/main.go`);
    }
    const { budget } = parseBudget(budgets[name]);
    if (!Number.isFinite(budget) || budget <= 0) {
      errors.push(`${name}: missing positive budget in tools/bench/budgets.json`);
    }
  }
  return errors;
};

export const evaluateRow = (row, budgets) => {
  const {
    name,
    jsOutput,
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
  if (jsOutput !== goStdout) {
    throw new Error(`${name}: js printed ${JSON.stringify(jsOutput)}, go printed ${JSON.stringify(goStdout)}`);
  }
  const mutated = MUTATED_IN_PLACE.has(name);
  if (!hasNative) {
    return {
      name,
      mutated: false,
      hasNative: false,
      jsMs: row.jsMs,
      goWallMs,
      goCpuMs,
      goBytes,
      goJsRatio: goWallMs / row.jsMs,
      error: null,
    };
  }
  if (goStdout !== nativeStdout) {
    throw new Error(`${name}: go printed ${JSON.stringify(goStdout)}, native printed ${JSON.stringify(nativeStdout)}`);
  }
  if (!(nativeCpuMs > 0)) {
    throw new Error(`${name}: native CPU time is ${nativeCpuMs} ms; benchmark is too short to form a ratio`);
  }
  const ratio = Math.round((goCpuMs / nativeCpuMs) * 100) / 100;
  const { budget } = parseBudget(budgets[name]);
  if (!Number.isFinite(budget) || budget <= 0) {
    return {
      name,
      mutated,
      hasNative: true,
      jsMs: row.jsMs,
      goWallMs,
      goCpuMs,
      goBytes,
      nativeWallMs,
      nativeCpuMs,
      nativeBytes,
      goJsRatio: goWallMs / row.jsMs,
      ratio,
      budget: null,
      failed: true,
      error: `${name} has no budget in tools/bench/budgets.json`,
    };
  }
  const failed = ratio > budget;
  return {
    name,
    mutated,
    hasNative: true,
    jsMs: row.jsMs,
    goWallMs,
    goCpuMs,
    goBytes,
    nativeWallMs,
    nativeCpuMs,
    nativeBytes,
    goJsRatio: goWallMs / row.jsMs,
    ratio,
    budget,
    failed,
    error: failed ? `${name} Go / native is ${ratio.toFixed(2)}x, past its budget of ${budget}x` : null,
  };
};

const formatMegabytes = (bytes) => (Number.isFinite(bytes) && bytes >= 0 ? (bytes / 1e6).toFixed(2) : "—");

const TABLE_HEADER = [
  "| program | JS, ms | Go wall, ms | Go CPU, ms | native wall, ms | native CPU, ms | Go, MB | native, MB | Go / JS | Go / native | budget |",
  "| - | -: | -: | -: | -: | -: | -: | -: | -: | -: | -: |",
].join("\n");

const formatRow = (r) => {
  const label = r.mutated ? `${r.name}*` : r.name;
  const js = r.jsMs.toFixed(1);
  const goWall = r.goWallMs.toFixed(1);
  const goCpu = r.goCpuMs.toFixed(1);
  const goSize = formatMegabytes(r.goBytes);
  const goJs = r.goJsRatio.toFixed(2);
  if (!r.hasNative) {
    return `| ${label} | ${js} | ${goWall} | ${goCpu} | — | — | ${goSize} | — | ${goJs} | — | — |`;
  }
  const natWall = r.nativeWallMs.toFixed(1);
  const natCpu = r.nativeCpuMs.toFixed(1);
  const natSize = formatMegabytes(r.nativeBytes);
  const ratio = r.ratio.toFixed(2);
  const budget = r.budget === null ? "— (missing)" : `${r.budget}${r.failed ? " (failed)" : ""}`;
  return `| ${label} | ${js} | ${goWall} | ${goCpu} | ${natWall} | ${natCpu} | ${goSize} | ${natSize} | ${goJs} | ${ratio} | ${budget} |`;
};

export const formatReport = (rows, meta) => {
  const persistent = rows.filter((r) => !r.mutated);
  const mutated = rows.filter((r) => r.mutated);
  const lines = [
    `${meta.cpu}, Node ${meta.node}, ${meta.go}, GOGC=${meta.gogc}`,
    `load average ${meta.loadBefore} before, ${meta.loadAfter} after`,
    `JS: median wall of ${meta.jsRuns} runs after a warm-up; Go & native: least user+sys CPU (rusage) and least wall of ${meta.goRuns} alternated runs after a warm-up, whole process, release`,
    "",
    TABLE_HEADER,
    ...persistent.map(formatRow),
  ];
  if (mutated.length > 0) {
    lines.push(
      "",
      "Mutated in place in native Go (* Flick keeps the structure persistent):",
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

export const measureSingle = (rusageBin, { runs, gogc, bin, args = [] }) => {
  const raw = run(rusageBin, ["--runs", String(runs), "--gogc", gogc, "--", bin, ...args]);
  return JSON.parse(raw);
};

/** The median wall time of `runs` runs in ms, after one warm-up, and the output. */
const timeNode = (command, args, runs) => {
  const output = run(command, args);
  const times = [];
  for (let i = 0; i < runs; i++) {
    const started = performance.now();
    run(command, args);
    times.push(performance.now() - started);
  }
  times.sort((a, b) => a - b);
  return { ms: times[times.length >> 1], output };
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
  const goRuns = jsRuns < 5 ? jsRuns : Math.max(jsRuns, 11);
  const gogc = process.env.GOGC ?? "400";
  const out = join(here, "../../target/bench");
  const nativeDir = join(here, "native");
  const nativeOut = join(out, "native");
  mkdirSync(nativeOut, { recursive: true });

  const budgets = JSON.parse(readFileSync(join(here, "budgets.json"), "utf8"));
  const programs = readdirSync(here)
    .filter((f) => f.endsWith(".fl"))
    .map((f) => basename(f, ".fl"))
    .sort((a, b) => (a === "startup" ? -1 : b === "startup" ? 1 : a.localeCompare(b)));

  const nativeDirs = existsSync(nativeDir)
    ? readdirSync(nativeDir, { withFileTypes: true })
        .filter((d) => d.isDirectory() && existsSync(join(nativeDir, d.name, "main.go")))
        .map((d) => d.name)
    : [];

  const coverageErrors = checkNativeCoverage(programs, nativeDirs, budgets);
  if (coverageErrors.length > 0) {
    for (const e of coverageErrors) console.error(`error: ${e}`);
    process.exit(1);
  }

  const rusageBin = buildRusage(out);
  const loadBefore = loadavg();

  // Example projects timed after the programs, run with `args`; a project
  // grants `go` in its own `[tools]`.
  const projects = [{ name: "exchange", dir: join(here, "../../examples/exchange"), args: ["run"] }];

  const jobs = [
    ...programs.map((name) => ({
      name,
      input: [join(here, `${name}.fl`)],
      go: ["--allow-tool", "go"],
      args: [],
      hasNative: true,
    })),
    ...projects.map(({ name, dir, args }) => ({
      name,
      input: ["--project", dir],
      go: [],
      args,
      hasNative: existsSync(join(nativeDir, name, "main.go")),
    })),
  ];

  const evaluated = [];
  for (const { name, input, go: goFlags, args, hasNative } of jobs) {
    for (const target of ["js", "go"]) {
      const extra = target === "js" ? ["--runtime", "effect"] : goFlags;
      run(flick, [
        "build",
        ...input,
        "--target",
        target,
        ...extra,
        "--profile",
        "release",
        "--out-dir",
        join(out, target, name),
      ]);
    }
    const js = timeNode("node", [join(out, "js", name, "flick-main.js"), ...args], jsRuns);
    const goBin = join(out, "go", name, exe);
    const goBytes = statSync(goBin).size;
    if (hasNative) {
      const nativeBin = join(nativeOut, `${name}${binExt}`);
      run("go", ["build", "-o", nativeBin, `./${name}`], { cwd: nativeDir });
      const nativeBytes = statSync(nativeBin).size;
      const pair = measurePair(rusageBin, { runs: goRuns, gogc, goBin, nativeBin, args });
      evaluated.push(
        evaluateRow(
          {
            name,
            jsMs: js.ms,
            jsOutput: js.output,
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
        ),
      );
    } else {
      const single = measureSingle(rusageBin, { runs: goRuns, gogc, bin: goBin, args });
      evaluated.push(
        evaluateRow(
          {
            name,
            jsMs: js.ms,
            jsOutput: js.output,
            goStdout: single.stdout,
            goWallMs: single.wallMinMs,
            goCpuMs: single.cpuMinMs,
            goBytes,
            hasNative: false,
          },
          budgets,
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
    goRuns,
    loadBefore,
    loadAfter: loadavg(),
  });
  console.log(report);

  const errors = evaluated.flatMap((r) => (r.error ? [r.error] : []));
  for (const e of errors) console.error(`error: ${e}`);
  if (errors.length > 0) process.exitCode = 1;
};

if (process.argv[1] === fileURLToPath(import.meta.url)) main();
