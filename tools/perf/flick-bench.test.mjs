import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { aggregate, prepareFlickBench } from "./flick-bench.mjs";

const row = (lang, variant, task, cpu, extra = {}) => ({
  lang, variant, task, level: "fast", scale: "small", threads: null, status: "ok", min_cpu_ms: cpu, ...extra,
});

test("aggregate takes geometric means of ratios to Rust at small scale", () => {
  const doc = {
    rows: [
      row("rust", "default", "a", 10),
      row("rust", "default", "b", 20),
      row("flick", "vm-interp", "a", 1000, { vm_stats: { instructions_dispatched: 5 } }),
      row("flick", "vm-interp", "b", 8000, { vm_stats: { instructions_dispatched: 7 } }),
      row("flick", "go", "a", 20),
      row("flick", "go", "b", 20, { status: "wrong" }),
      row("flick", "js", "a", 30, { scale: "small2" }),
      row("flick", "vm-native", "a", 50, { threads: 1 }),
    ],
    vm_ns_per_instr: { "a/fast@small": 40, "b/fast@small": 90, "a/fast@bench": 1 },
  };
  assert.deepEqual(aggregate(doc), {
    "bench.vm.interp.ratio": 200,
    "bench.go.ratio": 2,
    "bench.vm.ns_per_instr": 60,
    "bench.vm.dispatches": 12,
  });
});

test("the pinned corpus migrates both levels without changing its source checkout", (t) => {
  const root = mkdtempSync(path.join(tmpdir(), "flick-bench-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const source = path.join(root, "source");
  const dir = path.join(root, "run");
  mkdirSync(path.join(source, "runner"), { recursive: true });
  for (const file of ["Cargo.toml", "Cargo.lock", "go.mod"]) writeFileSync(path.join(source, file), "");
  const projects = [];
  for (const task of ["aoc2024-d06", "render-keyed-diff", "mt-histogram"]) {
    for (const level of ["fast", "idiomatic"]) {
      const project = path.join("tasks", task, "flick", level);
      projects.push(project);
      const cwd = path.join(source, project);
      mkdirSync(cwd, { recursive: true });
      writeFileSync(path.join(cwd, "flick.toml"), "[project]\n");
      // Use Node as the compiler and record the migration commands in each project.
      writeFileSync(path.join(cwd, "migrate"), 'require("node:fs").appendFileSync("args", `${process.argv.slice(2).join(" ")}\\n`)');
    }
  }

  prepareFlickBench(source, dir, { ...process.env, FLICK: process.execPath });
  assert.equal(existsSync(path.join(dir, "go.mod")), false);
  for (const project of projects) {
    const cwd = path.join(dir, project);
    assert.equal(readFileSync(path.join(cwd, "args"), "utf8"), "explicit-std --write\nunified-effects --write\n");
    assert.equal(readFileSync(path.join(source, project, "flick.toml"), "utf8"), "[project]\n");
    const manifest = readFileSync(path.join(cwd, "flick.toml"), "utf8");
    if (project.includes("aoc2024-d06")) assert.equal(manifest, "[project]\n");
    else assert.match(manifest, /\[lint\]\nno-let-assert = false/);
  }
});
