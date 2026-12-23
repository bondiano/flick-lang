// Runs the Flick and Rust implementations of the flick-bench corpus
// (github.com/bondiano/flick-bench, pinned in bench-pin.json) with this
// checkout's compiler and VM, and returns the gated aggregates:
//
// - `bench.vm.ns_per_instr`: geometric mean over tasks of the VM
//   interpreter's nanoseconds per dispatched instruction, from the slope
//   between the small and small2 scales (cancels startup and image load);
//   the runner computes the slope and keys it by the pair's first scale,
//   `<task>/<level>@small`;
// - `bench.<variant>.ratio`: geometric mean over single-threaded tasks of
//   Flick's CPU time relative to Rust at the same level, for the VM
//   interpreter, the VM with native regions, the Go and the JS targets;
// - `bench.vm.dispatches`: instructions the interpreter dispatches over the
//   whole corpus at small scale, deterministic.
//
// The small scales give Rust ~10–40 ms: the VM does not finish the bench
// scales yet.
//
// Per-task numbers go to target/perf-flick-bench.md, report only.
import { execFileSync } from "node:child_process";
import { appendFileSync, cpSync, existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import path from "node:path";

const VARIANTS = { "vm-interp": "vm.interp", "vm-native": "vm.native", go: "go", js: "js" };

const GATED_TASKS = ["aoc2024-d06", "render-keyed-diff", "mt-histogram"];

const geomean = (xs) => Math.exp(xs.reduce((a, x) => a + Math.log(x), 0) / xs.length);

/** The checkout of flick-bench at the pinned revision, cloned into target/ unless FLICK_BENCH_DIR is set. */
export const flickBenchDir = (root) => {
  if (process.env.FLICK_BENCH_DIR) return path.resolve(process.env.FLICK_BENCH_DIR);
  const { repo, rev } = JSON.parse(readFileSync(path.join(root, "tools/perf/bench-pin.json"), "utf8"));
  // Inside the checkout, so Node resolves the JS runtime from its node_modules.
  const dir = path.join(root, "target/flick-bench");
  if (!existsSync(path.join(dir, ".git"))) execFileSync("git", ["clone", "--quiet", repo, dir], { stdio: "inherit" });
  execFileSync("git", ["-C", dir, "fetch", "--quiet", "origin", rev], { stdio: "inherit" });
  execFileSync("git", ["-C", dir, "checkout", "--quiet", "--detach", rev], { stdio: "inherit" });
  return dir;
};

// Only stage the Rust workspace and its tasks. The corpus's own go.mod
// selects Go 1.25, which would override the compiler's pinned Go toolchain.
export const prepareFlickBench = (source, dir, env) => {
  for (const file of ["Cargo.toml", "Cargo.lock", "runner", "tasks"]) {
    cpSync(path.join(source, file), path.join(dir, file), {
      recursive: true,
      filter: (src) => !/[\\/](\.flick|dist|node_modules|target)$/.test(src),
    });
  }
  // The runner builds both levels before filtering the measured rows.
  // Pin 1327182 predates explicit std and the `Alloc` and `State` services of
  // `Ref`, and uses let assert to unpack inputs.
  for (const task of GATED_TASKS) {
    for (const level of ["fast", "idiomatic"]) {
      const cwd = path.join(dir, "tasks", task, "flick", level);
      const manifest = path.join(cwd, "flick.toml");
      const assertsInput = task === "mt-histogram" || task === "render-keyed-diff";
      if (assertsInput && !/^\[lint\]/m.test(readFileSync(manifest, "utf8"))) {
        appendFileSync(manifest, "\n[lint]\nno-let-assert = false\n");
      }
      for (const migration of ["explicit-std", "unified-effects"]) {
        execFileSync(env.FLICK, ["migrate", migration, "--write"], { cwd, env, stdio: "inherit" });
      }
    }
  }
};

/** Aggregates of one flick-bench result document (see the module comment). */
export const aggregate = (doc) => {
  const good = (r) => r.status === "ok" || r.status === "unverified";
  const rows = doc.rows.filter((r) => good(r) && r.threads == null && r.scale === "small");
  const values = {};
  for (const [variant, metric] of Object.entries(VARIANTS)) {
    const ratios = rows
      .filter((r) => r.lang === "flick" && r.variant === variant)
      .flatMap((r) => {
        const base = rows.find((b) => b.lang === "rust" && b.task === r.task && b.level === r.level);
        return base && base.min_cpu_ms > 0 ? [r.min_cpu_ms / base.min_cpu_ms] : [];
      });
    if (ratios.length) values[`bench.${metric}.ratio`] = Number(geomean(ratios).toFixed(2));
  }
  const ns = Object.entries(doc.vm_ns_per_instr ?? {})
    .filter(([key, v]) => key.endsWith("@small") && v > 0)
    .map(([, v]) => v);
  if (ns.length) values["bench.vm.ns_per_instr"] = Number(geomean(ns).toFixed(2));
  const dispatches = rows
    .filter((r) => r.lang === "flick" && r.variant === "vm-interp")
    .reduce((sum, r) => sum + (r.vm_stats?.instructions_dispatched ?? 0), 0);
  if (dispatches) values["bench.vm.dispatches"] = dispatches;
  return values;
};

/** Builds the runner, measures the corpus (the runner writes the Markdown report beside the JSON) and returns the aggregates. */
export const runFlickBench = ({ root, flick, vmRuntime, withGo = process.env }) => {
  const source = flickBenchDir(root);
  const out = path.join(root, "target/perf-flick-bench.json");
  const env = {
    ...withGo,
    FLICK: flick,
    FLICK_VM: vmRuntime,
    FLICK_STD_PATH: withGo.FLICK_STD_PATH ?? path.join(root, "packages/std"),
    FLICK_BACKENDS_PATH: withGo.FLICK_BACKENDS_PATH ?? path.join(root, "backends"),
    FLICK_LABEL: "checkout",
  };
  // Fast level only: the VM needs minutes for some idiomatic programs (#1835).
  // The budgets were calibrated on these three tasks; gating more of the
  // corpus needs new budgets.
  const args = [
    "run", "--task", GATED_TASKS.join(","), "--scale", "small,small2", "--lang", "rust,flick",
    "--level", "fast", "--threads", "1",
    "--min-runs", "1", "--max-runs", "3", "--budget-secs", "30", "--timeout-secs", "600", "--out", out,
  ];
  const dir = mkdtempSync(path.join(root, "target/perf-flick-bench-"));
  try {
    prepareFlickBench(source, dir, env);
    execFileSync("cargo", ["build", "--release", "--quiet", "-p", "flick-bench"], { cwd: dir, stdio: "inherit" });
    execFileSync(path.join(dir, "target/release/flick-bench"), args, { cwd: dir, env, stdio: ["ignore", "ignore", "inherit"] });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  return aggregate(JSON.parse(readFileSync(out, "utf8")));
};
