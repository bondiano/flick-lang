// Verifies `examples/lishp` builds, passes its test suite, and runs `demo.lsp`
// identically across Flick VM, Go, and Node.js (`rt` with adapter and `effect`).
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, symlinkSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { flick, repo } from "./helpers/verify-example.ts";

const exampleRoot = path.join(repo, "examples/lishp");
const expectedDemo =
  "\"squares(5) = (1 4 9 16 25)\"\n\"25! = 15511210043330985984000000\"\n";

test("examples/lishp checks, tests, and runs demo.lsp on vm, go, and js", (t) => {
  const scratch = mkdtempSync(path.join(tmpdir(), "flick-lishp-"));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const project = path.join(scratch, "lishp");
  cpSync(exampleRoot, project, {
    recursive: true,
    filter: (src) => !src.includes("/.flick") && !src.includes("/dist") && !src.includes("/node_modules"),
  });
  symlinkSync(path.join(repo, "docs/node_modules"), path.join(project, "node_modules"), "dir");

  const env: Record<string, string> = {
    ...Object.fromEntries(
      Object.entries(process.env)
        .filter(([key, val]) => val !== undefined && !/^FLICK_/i.test(key))
        .map(([k, v]) => [k, v as string]),
    ),
    FLICK_STD_PATH: path.join(repo, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(repo, "backends"),
    FLICK_WASMTIME_CACHE_DIR: process.env.FLICK_WASMTIME_CACHE_DIR || path.join(scratch, "wasmtime"),
  };

  const run = (...args: string[]) => {
    const out = spawnSync(path.resolve(flick), args, {
      cwd: project,
      env,
      encoding: "utf8",
      timeout: 180_000,
    });
    const details = `flick ${args.join(" ")}\nstdout:\n${out.stdout}\nstderr:\n${out.stderr}`;
    assert.ifError(out.error);
    assert.equal(out.status, 0, details);
    return out;
  };

  // Strict check & format
  run("fmt", "--check");
  run("check", "--warnings-as-errors");

  // Flick VM
  run("test", "--target", "vm");
  const vmRun = run("run", "--target", "vm", "--", "run", "demo.lsp");
  assert.equal(vmRun.stdout, expectedDemo);

  // Node.js (`effect` runtime for the `cli`-backed binary)
  run("test", "--target", "js", "--runtime", "effect");
  const jsEffRun = run("run", "--target", "js", "--runtime", "effect", "--", "run", "demo.lsp");
  assert.equal(jsEffRun.stdout, expectedDemo);

  // Go native binary
  run("test", "--target", "go");
  const goRun = run("run", "--target", "go", "--", "run", "demo.lsp");
  assert.equal(goRun.stdout, expectedDemo);

  // Confirm `docs/src/widgets/Lishp` stays in sync with `examples/lishp/src/Lishp`
  for (const mod of ["Value.fl", "Parser.fl", "Parameters.fl", "Operators.fl", "Eval.fl"]) {
    assert.equal(
      readFileSync(path.join(repo, "docs/src/widgets/Lishp", mod), "utf8"),
      readFileSync(path.join(exampleRoot, "src/Lishp", mod), "utf8"),
      `widget copy of Lishp/${mod} drifted from examples/lishp`,
    );
  }
});
