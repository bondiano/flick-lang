import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { runMutationChecks, verifyOracleOutcome } from "./cross_engine.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const corpusDir = path.resolve(here, "../../tests/conformance/cross_engine");

test("cross-engine manifest references existing fixtures with independent expectations", () => {
  const manifest = JSON.parse(readFileSync(path.join(corpusDir, "manifest.json"), "utf8"));
  assert.ok(manifest.cases.length >= 5);
  assert.ok(manifest.expectedRefusals.length >= 1);
  for (const c of manifest.cases) {
    assert.ok(existsSync(path.join(corpusDir, c.file)), `missing ${c.file}`);
    if (c.wasmFile) {
      assert.ok(existsSync(path.join(corpusDir, c.wasmFile)), `missing ${c.wasmFile}`);
    }
    assert.ok(typeof c.expectedStdout === "string" && c.expectedStdout.length > 0);
  }
});

test("all four #2528 fault-injection mutations are reliably detected", () => {
  const results = runMutationChecks();
  assert.equal(results.length, 4);
  for (const r of results) {
    assert.equal(r.detected, true, `expected mutation ${r.mutation} to be detected`);
  }
});

test("verifyOracleOutcome enforces stdout parity and execution mode strictly", () => {
  assert.doesNotThrow(() =>
    verifyOracleOutcome(
      "numeric_edges",
      "llvmNativeRelease",
      { status: "passed", stdout: "42\n", executionMode: "native-compiled" },
      "42\n",
      "native-compiled",
    ),
  );
  assert.throws(
    () =>
      verifyOracleOutcome(
        "numeric_edges",
        "llvmNativeRelease",
        { status: "passed", stdout: "42\n", executionMode: "interpreter-fallback" },
        "42\n",
        "native-compiled",
      ),
    /unexpected execution mode fallback/,
  );
});
