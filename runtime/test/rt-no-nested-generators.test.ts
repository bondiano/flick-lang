// Ensures no per-call `function*` expression or nested generator declaration
// sneaks back into `runtime/src/rt` outside the explicit allow-list (#1074).
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join, relative } from "node:path";
import { test } from "node:test";

const RT_DIR = new URL("../src/rt", import.meta.url).pathname;

// Short allow-list: the generator prototype probe in fiber.ts, plus one-time
// layer and schedule builders (out of scope per #1074).
const ALLOWED_FILES = new Set([
  "fiber.ts",
  "layer.ts",
  "effect/Layer.ts",
  "effect/Schedule.ts",
]);

const collectTs = (dir: string, out: Array<string>): void => {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) collectTs(full, out);
    else if (entry.name.endsWith(".ts")) out.push(full);
  }
};

const GEN_EXPR_RE = /(?:\(|=>|=|,|return)\s*function\s*\*/;
const NESTED_GEN_DECL_RE = /^\s+function\s*\*/;

test("runtime/src/rt has no per-call function* expressions outside the allow-list", () => {
  const files: Array<string> = [];
  collectTs(RT_DIR, files);
  const violations: Array<string> = [];

  for (const file of files) {
    const rel = relative(RT_DIR, file).replaceAll("\\", "/");
    if (ALLOWED_FILES.has(rel)) continue;
    const lines = readFileSync(file, "utf8").split("\n");
    for (let i = 0; i < lines.length; i++) {
      const line = lines[i] ?? "";
      if (GEN_EXPR_RE.test(line) || NESTED_GEN_DECL_RE.test(line)) {
        violations.push(`${rel}:${i + 1}: ${line.trim()}`);
      }
    }
  }

  assert.deepEqual(violations, [], `unexpected nested/per-call function* in runtime/src/rt:\n${violations.join("\n")}`);

  // Also ensure fiber.ts only contains the single prototype probe.
  const fiberLines = readFileSync(join(RT_DIR, "fiber.ts"), "utf8").split("\n");
  const fiberMatches = fiberLines
    .map((line, i) => ({ line, num: i + 1 }))
    .filter(({ line }) => GEN_EXPR_RE.test(line) || NESTED_GEN_DECL_RE.test(line));
  assert.equal(fiberMatches.length, 1, `expected only prototype probe in fiber.ts, found: ${JSON.stringify(fiberMatches)}`);
});
