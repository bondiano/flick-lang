import assert from "node:assert/strict";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { runContentionCase } from "./incremental/contention.mjs";
import { buildCounters, diskUsage } from "./incremental/measure-build.mjs";
import { projectionWitness, withCleanState, writeSnapshot } from "./incremental/projects.mjs";

test("the trace counts repeated backend calls and each module decision independently", () => {
  const traces = {
    stages: [{ label: "Emitting backend output" }, { label: "Emitting backend output" }],
    modules: [{ module: "Leaf", micros: 0 }],
    "module-cache": [{ module: "Leaf", reason: "sources changed" },
      { module: "Other", reason: "taken from the store" }, { module: "Common", reason: "reused" }],
    specializations: [{ definition: "Geo.repeat", built: 1, reused: 0 }, { definition: "Geo.echo", built: 0, reused: 2 }],
  };
  assert.deepEqual(buildCounters(traces), {
    backendEmits: 2, buildCacheHits: 0, modulesChecked: 1, modulesReused: 1, modulesRestored: 1,
    specializationsBuilt: 1, specializationsReused: 2,
  });
  const old = buildCounters({ stages: [{ label: "Restoring cached artifacts" }], modules: [], "module-cache": [] });
  assert.equal(old.buildCacheHits, 1);
  assert.equal(old.modulesChecked, 0);
  assert.equal(old.specializationsReused, null);
});

test("a failed clean build restores the measured cache, outputs and file-backed index", (t) => {
  const root = mkdtempSync(path.join(tmpdir(), "flick-perf-clean-"));
  t.after(() => rmSync(root, { force: true, recursive: true }));
  const project = path.join(root, "project"), cache = path.join(root, "cache");
  const original = { ".flick/cache-inputs.json": "idx", "dist/app": "measured", "src/App.fl": "source" };
  writeSnapshot(project, original);
  writeSnapshot(cache, { "flick/module-inputs/hint": "meta", "flick/modules/result": "x" });
  assert.deepEqual(diskUsage(project, cache), { entries: 3, bytes: 8, indexBytes: 7 });
  const packages = path.join(root, "packages");
  const sourcePackage = "fixed-package";
  writeSnapshot(packages, { "fixed-package/Geo.fl": "immutable", "descriptors/js": "wasm" });
  assert.deepEqual(diskUsage(project, cache, packages, sourcePackage), { entries: 4, bytes: 12, indexBytes: 7 });
  const reserve = path.join(root, "backup");
  assert.throws(() => withCleanState(project, cache, reserve, () => {
    assert.equal(existsSync(path.join(project, ".flick")), false);
    assert.equal(existsSync(path.join(project, "dist")), false);
    assert.equal(existsSync(cache), false);
    assert.equal(readFileSync(path.join(project, "src/App.fl"), "utf8"), "source");
    assert.equal(existsSync(path.join(packages, "descriptors")), false);
    assert.equal(readFileSync(path.join(packages, sourcePackage, "Geo.fl"), "utf8"), "immutable");
    mkdirSync(path.join(project, "dist"));
    writeFileSync(path.join(project, "dist", "other"), "partial output");
    throw new Error("compiler failed");
  }, packages, sourcePackage), /compiler failed/);
  assert.equal(existsSync(reserve), false);
  assert.equal(readFileSync(path.join(packages, "descriptors", "js"), "utf8"), "wasm");
  assert.equal(existsSync(path.join(project, "dist", "other")), false);
  assert.equal(readFileSync(path.join(project, "dist", "app"), "utf8"), "measured");
  assert.deepEqual(diskUsage(project, cache), { entries: 3, bytes: 8, indexBytes: 7 });
});

test("the concurrent pair overlaps and both schedules compare each output with an isolated oracle",
  { skip: process.platform === "win32" && "test fixture uses a POSIX shebang" }, async (t) => {
    const dir = mkdtempSync(path.join(tmpdir(), "flick-perf-contention-"));
    t.after(() => rmSync(dir, { force: true, recursive: true }));
    const root = path.join(dir, "run");
    mkdirSync(root);
    const runtime = path.join(dir, "runtime");
    writeSnapshot(runtime, { "dist/rt/index.js": "" });
    const previous = process.env.FLICK_RUNTIME_PATH;
    process.env.FLICK_RUNTIME_PATH = runtime;
    t.after(() => {
      if (previous === undefined) delete process.env.FLICK_RUNTIME_PATH;
      else process.env.FLICK_RUNTIME_PATH = previous;
    });
    const binary = path.join(dir, "compiler.cjs");
    // On each copy's third build the two compilers rendezvous outside the
    // measured stores. A sequential implementation cannot clear the barrier.
    writeFileSync(binary, `#!/usr/bin/env node
const fs = require("node:fs"), path = require("node:path");
(async () => {
  const name = path.basename(process.cwd()), own = path.join(__dirname, name);
  const visits = fs.existsSync(own) ? Number(fs.readFileSync(own)) + 1 : 1;
  fs.writeFileSync(own, String(visits));
  if (fs.existsSync(".flick")) throw new Error("project cache was retained between schedules");
  fs.mkdirSync(".flick");
  if (visits === 3) {
    const peer = path.join(__dirname, name === "a" ? "b" : "a");
    const start = Date.now();
    while (!fs.existsSync(peer) || Number(fs.readFileSync(peer)) !== 3) {
      if (Date.now() - start > 5000) throw new Error("other compiler was not started concurrently");
      await new Promise(resolve => setTimeout(resolve, 5));
    }
  }
  fs.mkdirSync("dist");
  fs.writeFileSync("dist/flick-main.js", "console.log(42)\\n");
  console.error(JSON.stringify({type:"timings",stages:[{label:"Emitting backend output",micros:1}],phases:[]}));
})().catch(error => { console.error(error); process.exitCode = 1; });
`);
    chmodSync(binary, 0o755);
    const sample = await runContentionCase({ binary, root });
    assert.equal(sample.name, "contention");
    assert.deepEqual(sample.steps.map((s) => s.label), ["serial", "concurrent"]);
    for (const step of sample.steps) {
      assert.equal(step.cleanMatch, true);
      assert.ok(step.wallMs > 0);
      assert.deepEqual(step.processes.map((p) => p.project), ["a", "b"]);
      assert.deepEqual(step.processes.map((p) => p.observation.stdout), ["42", "42"]);
    }
  });

test("the optimizer switch witnesses the projection or its imported getter inside main", () => {
  const js = (body) => 'import * as $m_App$Lib from "./Lib.js";\n' +
    'export const main = function* ($_) {\n' + body + '\n};\n';
  assert.equal(projectionWitness(js("  result.push(row.name);"), true), "result.push(row.name);");
  assert.equal(projectionWitness(js("  return map($m_App$Lib.get, rows);"), false), "return map($m_App$Lib.get, rows);");
  assert.throws(() => projectionWitness(js("  // $m_App$Lib.get\n  return other.get;"), false), /imported getter/);
  assert.throws(() => projectionWitness(js("  return rows;") + "const x = row.name;", true), /embedded .name/);
});
