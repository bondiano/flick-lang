// Build each size once, then measure fresh VM processes, including startup at n = 0.
// Usage: node vm/bench/local-array.mjs target/e2e/flick target/e2e/flick-vm
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const [compiler, vm] = process.argv.slice(2);
assert.ok(compiler && vm, "supply the compiler and standalone VM paths");
const source = readFileSync(new URL("./local-array.fl", import.meta.url), "utf8");
assert.equal(source.split("written 8000").length, 2);
const work = realpathSync(mkdtempSync(join(tmpdir(), "flick-array-")));
try {
  for (const n of [0, 2000, 4000, 8000]) {
    const input = join(work, "Main.fl");
    writeFileSync(input, source.replace("written 8000", `written ${n}`));
    execFileSync(compiler, ["build", input, "--offline", "--quiet", "--target", "vm",
      "--profile", "release", "--out-dir", work]);
    for (const tier of ["reference", "engine"]) {
      const args = ["run", "--vm-tier", tier, join(work, "main.fvm")];
      const samples = [];
      for (let i = 0; i < 3; i++) {
        const start = performance.now();
        const out = execFileSync(vm, args, { encoding: "utf8" });
        samples.push(performance.now() - start);
        assert.equal(out.trim(), String(n * (n + 1) / 2));
      }
      console.log(JSON.stringify({ n, tier, bestMs: Math.min(...samples), samples }));
    }
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}
