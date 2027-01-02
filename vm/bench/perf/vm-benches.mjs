// Ported VM benchmark workloads (`numeric`, `validation`, `mtl`, `rows`,
// `stream`, `queue`, `queue_ready`, `ensuring`): builds and runs each workload on
// VM (default tier via standalone `flick-vm run`), JS release, Go, and the
// non-budgeted TypeScript + Effect comparison scripts, verifying every target's
// stdout against an independent checksum and collecting deterministic VM counters
// via `flick-vm run --stats-json -`.
import { execFileSync, spawnSync } from "node:child_process";
import { cpSync, mkdirSync, rmSync } from "node:fs";
import path from "node:path";

const BIN_EXT = process.platform === "win32" ? ".exe" : "";

/** Closed-form sum of `i % 7` for `i = 1..=n`: `floor(n/7) * 21 + r*(r+1)/2`. */
export const expectedNumericChecksum = (n = 1_000_000) => {
  const full = Math.floor(n / 7);
  const rem = n % 7;
  return String(full * 21 + (rem * (rem + 1)) / 2);
};

/** Independent arithmetic reference for `Bench.Validation` (`unit_sum scalar_sum`). */
export const expectedValidationChecksum = (n = 10_000, seed = 12_345) => {
  let limit = 400;
  for (let k = 1; k <= 20; k++) limit = (limit + k * 3) | 0;

  let state = seed;
  let unitAcc = 0;
  for (let i = 0; i < n; i++) {
    state = (state * 173 + 13849) % 65521;
    const raw = (state % 1200) - 100;
    const val = raw < 0 || raw > limit ? (0 - raw) | 0 : (raw * 3 + 7) | 0;
    unitAcc = (unitAcc + val) | 0;
  }

  state = seed;
  let scalarAcc = 0;
  const minBound = 10;
  const maxBound = 4000;
  const weight = 3;
  for (let i = 0; i < n; i++) {
    state = (state * 173 + 13849) % 65521;
    const raw = (state % 5000) - 500;
    const val =
      raw < minBound
        ? (minBound * weight) | 0
        : raw > maxBound
          ? (maxBound * weight) | 0
          : ((raw + minBound) * weight) | 0;
    scalarAcc = (scalarAcc + val) | 0;
  }
  return `${unitAcc} ${scalarAcc}`;
};

/** Independent reference simulation of `examples/mtl`'s `App.Plan.plan` over `rounds` plans. */
export const expectedMtlChecksum = (rounds = 1000) => {
  const catalog = new Map([
    ["docs", 20],
    ["tests", 30],
    ["lint", 10],
  ]);
  const taskSets = [
    ["docs", "tests", "lint"],
    ["lint", "docs", "lint", "tests"],
    ["tests", "docs", "lint", "docs"],
    ["docs", "unknown", "lint"],
  ];
  let checksum = 0;
  for (let i = 0; i < rounds; i++) {
    let remaining = 50 + (i % 5) * 15;
    const overhead = (Math.trunc(i / 5) % 3) * 5;
    const tasks = taskSets[i % 4];
    let completed = 0;
    let ok = true;
    for (const name of tasks) {
      const minutes = catalog.get(name);
      if (minutes === undefined || minutes > remaining - overhead) {
        ok = false;
        break;
      }
      remaining = remaining - overhead - minutes;
      completed += 1;
    }
    checksum = (checksum + (ok ? 1000 : 0) + completed * 100 + Math.trunc(remaining)) | 0;
  }
  return String(checksum);
};

/** Independent reference for `Bench.Rows`: each row on its own, since a pass reads no other row. */
export const expectedRowsChecksum = (rows = 10_000, passes = 100) => {
  let sum = 0;
  for (let i = 0; i < rows; i++) {
    const added = ((i * 7) % 100) * (i % 13);
    sum += (added * passes + (passes * (passes + 1)) / 2) % 10007;
  }
  return String(sum);
};

/** Independent reference for `Bench.Stream`: the handler goes on after `resume`, so the last piece is added first. */
export const expectedStreamChecksum = (answers = 200, length = 500) => {
  let sum = 0;
  for (let id = 0; id < answers; id++) {
    const pieces = [];
    let state = id;
    for (let at = 0; at < length; at++) {
      const piece = ((state + at) * 173 + 13849) % 65521;
      pieces.push(piece);
      state = (state * 31 + piece + (piece % 7) + (piece % 11) + (piece % 13)) % 1000003;
    }
    const painted = pieces.reduceRight((rest, piece) => (rest * 3 + piece) % 1000003, state);
    sum = (sum * 31 + painted) % 1000003;
  }
  return String(sum);
};

/** Independent reference for `Bench.Queue` and `Bench.QueueReady`: the numbers leave in the order they came. */
export const expectedQueueChecksum = (items = 200_000) => {
  let sum = 0;
  for (let n = 0; n < items; n++) sum = (sum * 31 + n) % 1000003;
  return String(sum);
};

/** Independent reference for `Bench.Ensuring` (`sum finalizers`). */
export const expectedEnsuringChecksum = (calls = 200_000) => {
  let sum = 0;
  for (let n = calls; n > 0; n--) sum = (sum * 31 + ((n * 173 + 13849) % 65521)) % 1000003;
  return `${sum} ${calls}`;
};

/** Throws immediately if `actualStdout.trim()` does not match `expected`. */
export const assertChecksum = (benchmark, target, actualStdout, expected) => {
  const got = actualStdout.trim();
  if (got !== expected) {
    throw new Error(
      `${benchmark} (${target}) checksum mismatch: expected ${JSON.stringify(expected)}, got ${JSON.stringify(got)}`,
    );
  }
};

const REQUIRED_STAT_FIELDS = [
  "instructions_dispatched",
  "allocations",
  "peak_live_objects",
  "frees",
  "dups",
  "drops",
  "reuses",
  "frames",
  "native_calls",
  "region_calls",
  "loop_bailouts",
  "region_bailouts",
  "guard_fallbacks",
];

/** Parses and validates `--stats-json` output from `flick-vm run`. */
export const parseVmStats = (benchmark, rawJson) => {
  let stats;
  try {
    stats = JSON.parse(rawJson.trim());
  } catch (err) {
    throw new Error(`${benchmark}: invalid --stats-json output (${err.message}): ${JSON.stringify(rawJson)}`);
  }
  if (!stats || typeof stats !== "object") {
    throw new Error(`${benchmark}: expected JSON object from --stats-json`);
  }
  for (const field of REQUIRED_STAT_FIELDS) {
    if (typeof stats[field] !== "number" || !Number.isFinite(stats[field]) || stats[field] < 0) {
      throw new Error(`${benchmark}: missing non-negative VM stat \`${field}\` in --stats-json output`);
    }
  }
  if (!["reference", "engine"].includes(stats.tier) || typeof stats.native !== "boolean") {
    throw new Error(
      `${benchmark}: --stats-json must report \`tier\` (\`reference\` or \`engine\`) and a boolean \`native\``,
    );
  }
  if (stats.allocations !== stats.frees) {
    throw new Error(
      `${benchmark}: VM heap leak detected in --stats-json (allocations=${stats.allocations}, frees=${stats.frees})`,
    );
  }
  return stats;
};

/** Maps validated `RunStats` onto the budgeted `vm.bench.<name>.*` counter keys. */
export const benchCounterValues = (name, stats) => ({
  [`vm.bench.${name}.dispatches`]: stats.instructions_dispatched,
  [`vm.bench.${name}.allocations`]: stats.allocations,
  [`vm.bench.${name}.peak_objects`]: stats.peak_live_objects,
  [`vm.bench.${name}.frames`]: stats.frames,
  // Count both Cranelift integer loops and pure regions as native calls.
  [`vm.bench.${name}.native_calls`]: stats.native_calls + stats.region_calls,
});

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];

/** Runs `command` `runs` times after 1 warm-up, checking stdout on every run. */
export const measureCommand = (benchmark, target, command, args, expected, { cwd, runs = 5 } = {}) => {
  const once = () => {
    const started = performance.now();
    const result = spawnSync(command, args, { cwd, encoding: "utf8" });
    const elapsed = performance.now() - started;
    if (result.status !== 0) {
      throw new Error(
        `${benchmark} (${target}) exited with ${result.status}:\n${result.stderr || result.stdout}`,
      );
    }
    assertChecksum(benchmark, target, result.stdout, expected);
    return elapsed;
  };
  once();
  return Math.round(median(Array.from({ length: runs }, once)) * 10) / 10;
};

/** The time of one operation in ns, without the start-up that `idleMs` is. */
export const nsPerOperation = (ms, idleMs, operations) => Math.round(((ms - idleMs) * 1e6) / operations);

/** Executes one instrumented `flick-vm run --stats-json -` pass, asserting checksum and stats. */
export const collectVmStats = (benchmark, vmRuntime, imagePath, expected, { cwd } = {}) => {
  const result = spawnSync(vmRuntime, ["run", "--stats-json", "-", imagePath], {
    cwd,
    encoding: "utf8",
  });
  if (result.status !== 0) {
    throw new Error(
      `${benchmark} (vm --stats-json) exited with ${result.status}:\n${result.stderr || result.stdout}`,
    );
  }
  assertChecksum(benchmark, "vm --stats-json", result.stdout, expected);
  return parseVmStats(benchmark, result.stderr);
};

/** Stages `vm/bench/perf/vm-benches/mtl` together with `examples/mtl/src` without duplicating sources. */
const stageMtlProject = (root) => {
  const dir = path.join(root, "target/perf/vm-benches/mtl-project");
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(path.join(dir, "src/App"), { recursive: true });
  mkdirSync(path.join(dir, "src/Bench"), { recursive: true });
  cpSync(path.join(root, "vm/bench/perf/vm-benches/mtl/flick.toml"), path.join(dir, "flick.toml"));
  cpSync(path.join(root, "vm/bench/perf/vm-benches/mtl/src/Bench/Mtl.fl"), path.join(dir, "src/Bench/Mtl.fl"));
  cpSync(path.join(root, "examples/mtl/src/Mtl"), path.join(dir, "src/Mtl"), { recursive: true });
  cpSync(path.join(root, "examples/mtl/src/App/Plan.fl"), path.join(dir, "src/App/Plan.fl"));
  return dir;
};

/** Builds and measures each workload across VM, JS, Go, and TS+Effect. */
export const runVmBenchmarks = ({ root, flick, vmRuntime, withGo, vmRuns = 11, compareRuns = 5 }) => {
  const mtlProject = stageMtlProject(root);
  const workloads = [
    {
      name: "numeric",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/numeric"),
      expected: expectedNumericChecksum(),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/numeric.mts"),
    },
    {
      name: "validation",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/validation"),
      expected: expectedValidationChecksum(),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/validation.mts"),
    },
    {
      name: "mtl",
      projectDir: mtlProject,
      expected: expectedMtlChecksum(),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/mtl.mts"),
    },
    {
      name: "rows",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/rows"),
      expected: expectedRowsChecksum(),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/rows.mts"),
    },
    {
      name: "stream",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/stream"),
      expected: expectedStreamChecksum(),
      // the Effect adapter runs no handlers of `control` operations
      jsRuntime: "rt",
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/stream.mts"),
    },
    // `operations` is the count a program runs by default; run with 0, it prints `idle`
    {
      name: "queue",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/queue"),
      expected: expectedQueueChecksum(),
      operations: 200_000,
      idle: expectedQueueChecksum(0),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/queue.mts"),
    },
    {
      name: "queue_ready",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/queue_ready"),
      expected: expectedQueueChecksum(),
      operations: 200_000,
      idle: expectedQueueChecksum(0),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/queue_ready.mts"),
    },
    {
      name: "ensuring",
      projectDir: path.join(root, "vm/bench/perf/vm-benches/ensuring"),
      expected: expectedEnsuringChecksum(),
      operations: 200_000,
      idle: expectedEnsuringChecksum(0),
      tsEffect: path.join(root, "vm/bench/perf/vm-benches/ts-effect/ensuring.mts"),
    },
  ];

  const values = {};
  const comparisons = [];

  for (const w of workloads) {
    const outBase = path.join(root, "target/perf/vm-benches", w.name);
    const vmOut = path.join(outBase, "vm");
    const jsOut = path.join(outBase, "js");
    const goOut = path.join(outBase, "go");
    rmSync(outBase, { recursive: true, force: true });

    const buildTarget = (args, env = process.env) =>
      execFileSync(flick, ["build", ...args, "--profile", "release", "--quiet", "--color", "never"], {
        cwd: w.projectDir,
        stdio: "inherit",
        env,
      });

    buildTarget(["--target", "vm", "--out-dir", vmOut]);
    buildTarget(["--target", "js", "--runtime", w.jsRuntime ?? "effect", "--out-dir", jsOut]);
    buildTarget(["--target", "go", "--out-dir", goOut], withGo);

    const fvmPath = path.join(vmOut, "main.fvm");
    const jsPath = path.join(jsOut, "flick-main.js");
    const goPath = path.join(goOut, `flick-main${BIN_EXT}`);

    // Timed VM runs use the zero-overhead uninstrumented path (no `--stats-json`).
    const vmMs = measureCommand(w.name, "vm", vmRuntime, ["run", fvmPath], w.expected, {
      cwd: root,
      runs: vmRuns,
    });
    const stats = collectVmStats(w.name, vmRuntime, fvmPath, w.expected, { cwd: root });
    if (stats.loop_bailouts !== 0) {
      throw new Error(`${w.name}: unexpected native loop bailouts (loop_bailouts=${stats.loop_bailouts})`);
    }

    const jsMs = measureCommand(w.name, "js", process.execPath, [jsPath], w.expected, {
      cwd: root,
      runs: compareRuns,
    });
    const goMs = measureCommand(w.name, "go", goPath, [], w.expected, {
      cwd: root,
      runs: compareRuns,
    });
    const tsEffectMs = measureCommand(w.name, "ts+effect", process.execPath, [w.tsEffect], w.expected, {
      cwd: root,
      runs: compareRuns,
    });

    // the same programs with nothing to do: what is left of the times is the operations
    const idle = (target, command, args) =>
      measureCommand(w.name, `${target}, idle`, command, args, w.idle, { cwd: root, runs: compareRuns });
    const perOperation = w.operations && {
      operations: w.operations,
      vm: nsPerOperation(vmMs, idle("vm", vmRuntime, ["run", fvmPath, "--", "0"]), w.operations),
      js: nsPerOperation(jsMs, idle("js", process.execPath, [jsPath, "0"]), w.operations),
      go: nsPerOperation(goMs, idle("go", goPath, ["0"]), w.operations),
      tsEffect: nsPerOperation(tsEffectMs, idle("ts+effect", process.execPath, [w.tsEffect, "0"]), w.operations),
    };

    values[`vm.bench.${w.name}`] = vmMs;
    Object.assign(values, benchCounterValues(w.name, stats));
    comparisons.push({
      name: w.name,
      checksum: w.expected,
      vmMs,
      jsMs,
      goMs,
      tsEffectMs,
      stats,
      perOperation,
    });
  }

  return { values, comparisons };
};

/** Formats a Markdown comparison table (non-budgeted comparison reference). */
export const formatVmComparisonTable = (comparisons, loadJson = null) => {
  const lines = [
    "| workload | VM (ms) | JS release (ms) | Go (ms) | TS + Effect (ms) | dispatches | allocs | frames | native+region |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
  ];
  for (const row of comparisons) {
    const s = row.stats;
    lines.push(
      `| ${row.name} | ${row.vmMs} | ${row.jsMs} | ${row.goMs} | ${row.tsEffectMs} | ${s.instructions_dispatched} | ${s.allocations} | ${s.frames} | ${s.native_calls + s.region_calls} |`,
    );
  }
  const counted = comparisons.filter((row) => row.perOperation);
  if (counted.length) {
    lines.push(
      "",
      "| one operation, start-up not counted | VM (ns) | JS release (ns) | Go (ns) | TS + Effect (ns) | VM / Go | dispatches | allocs | frames |",
      "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    );
    for (const { name, stats: s, perOperation: p } of counted) {
      const each = (count) => (count / p.operations).toFixed(1);
      lines.push(
        `| ${name} | ${p.vm} | ${p.js} | ${p.go} | ${p.tsEffect} | ${(p.vm / p.go).toFixed(1)} | ${each(s.instructions_dispatched)} | ${each(s.allocations)} | ${each(s.frames)} |`,
      );
    }
  }
  if (loadJson) {
    lines.push(
      "",
      "| Load.Json target | RPS (req/s) | cold start (ms) | peak RSS (MiB) |",
      "|---|---:|---:|---:|",
    );
    for (const [label, data] of Object.entries(loadJson)) {
      if (!data) continue;
      lines.push(`| ${label} | ${data.rps} | ${data.coldStart} | ${data.rss} |`);
    }
  }
  return lines.join("\n");
};
