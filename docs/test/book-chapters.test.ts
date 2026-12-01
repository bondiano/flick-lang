import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { errorCodes, flick, repo } from "./helpers/verify-example.ts";

const chaptersRoot = path.join(repo, "tests/book/chapters");
const targets = ["js", "go"] as const;
const seed = 42;
const runtimeName = "@flick-lang/runtime";
const text = (dir: string, file: string) => readFileSync(path.join(dir, file), "utf8");

function installRuntime(project: string): void {
  const runtime = path.join(repo, "runtime");
  const manifest: { dependencies: Record<string, string> } = JSON.parse(text(project, "package.json"));
  const { version }: { version: string } = JSON.parse(text(runtime, "package.json"));
  assert.equal(manifest.dependencies[runtimeName], version, `pin ${runtimeName} at ${version}`);
  const installed = path.join(project, "node_modules", runtimeName);
  mkdirSync(installed, { recursive: true });
  cpSync(path.join(runtime, "package.json"), path.join(installed, "package.json"));
  cpSync(path.join(runtime, "dist"), path.join(installed, "dist"), { recursive: true });
}

test("book chapters build and run as layered projects", async (t) => {
  const chapters = readdirSync(chaptersRoot, { withFileTypes: true })
    .filter((entry) => entry.isDirectory())
    .map((entry) => entry.name)
    .sort();
  assert.ok(chapters.length >= 2, "the book needs at least two chapter overlays");
  const scratch = mkdtempSync(path.join(tmpdir(), "flick-book-"));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const project = path.join(scratch, "project");
  mkdirSync(project);

  const env = Object.fromEntries(Object.entries(process.env)
    .filter(([key]) => !/KEY|SECRET|TOKEN|PASSWORD|^FLICK_|^NODE_|^GO/i.test(key)));
  Object.assign(env, {
    FLICK_STD_PATH: path.join(repo, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(repo, "backends"),
    FLICK_STORE: path.join(scratch, "store"),
    FLICK_WASMTIME_CACHE_DIR: process.env.FLICK_WASMTIME_CACHE_DIR || path.join(scratch, "wasmtime"),
    XDG_CACHE_HOME: path.join(scratch, "cache"),
    GOENV: "off",
    GOWORK: "off",
    GOTOOLCHAIN: "local",
    GOMODCACHE: path.join(scratch, "gomod"),
    GOPROXY: "off",
    GOSUMDB: "off",
  });

  const run = (command: string, ...args: string[]) => {
    const invocation = `flick ${[command, ...args].join(" ")}`;
    const out = spawnSync(path.resolve(flick), [command, "--quiet", "--offline", ...args], {
      cwd: project,
      env,
      encoding: "utf8",
      timeout: 120_000,
    });
    const details = `${invocation}\n${out.stdout}\n${out.stderr}`;
    assert.ifError(out.error);
    assert.equal(out.signal, null, details);
    assert.notEqual(out.status, null, details);
    return { ...out, details };
  };

  for (const chapter of chapters) {
    await t.test(chapter, () => {
      const fixture = path.join(chaptersRoot, chapter);
      cpSync(path.join(fixture, "overlay"), project, { recursive: true });
      installRuntime(project);

      const checked = run("check", "--warnings-as-errors");
      assert.equal(checked.status, 0, checked.details);

      const probe = path.join(project, "src/Diagnostic.fl");
      cpSync(path.join(fixture, "diagnostic.fl"), probe, { force: false, errorOnExist: true });
      try {
        const rejected = run("check", "--diagnostics", "json");
        assert.notEqual(rejected.status, 0, rejected.details);
        assert.deepEqual(errorCodes(rejected.stderr), [text(fixture, "diagnostic.code").trim()], rejected.details);
      } finally {
        rmSync(probe);
      }

      const names = text(fixture, "expected.tests").trim().split(/\r?\n/).sort();
      assert.ok(names[0], "expected.tests must name at least one test");
      const expectedExit = text(fixture, "expected.exit").trim();
      const expectedStdout = text(fixture, "expected.stdout");
      for (const target of targets) {
        const tested = run("test", "--target", target, "--forbid-only", "--seed", String(seed), "--reporter", "json");
        assert.equal(tested.status, 0, tested.details);
        const report: {
          seed: number;
          passed: number;
          failed: number;
          tests: { name: string; status: string }[];
        } = JSON.parse(tested.stdout);
        assert.equal(report.seed, seed, tested.details);
        assert.equal(report.passed, names.length, tested.details);
        assert.equal(report.failed, 0, tested.details);
        assert.deepEqual(report.tests.map(({ name }) => name).sort(), names, tested.details);
        for (const result of report.tests) assert.equal(result.status, "passed", tested.details);

        const executed = run("run", "--target", target);
        assert.equal(String(executed.status), expectedExit, executed.details);
        assert.equal(executed.stdout, expectedStdout, executed.details);
      }
    });
  }
});
