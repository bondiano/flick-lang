import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const workflow = readFileSync(new URL("../workflows/ci-e2e.yml", import.meta.url), "utf8");
const justfile = readFileSync(new URL("../../justfile", import.meta.url), "utf8");

test("the VM matrix covers every nextest partition and keeps the 30-minute limit", () => {
  const ci = readFileSync(new URL("../workflows/ci.yml", import.meta.url), "utf8");
  const vm = ci.split("  unit-vm:\n")[1]?.split("\n  features-core:")[0];
  assert.ok(vm);
  assert.match(vm, /timeout-minutes: 30\n/);
  const count = Number(vm.match(/run: just unit-vm-fast \$\{\{ matrix.shard \}\}\/(\d+)/)?.[1]);
  assert.ok(count >= 3, "the two-way VM split timed out during nextest");
  const matrix = JSON.parse(vm.match(/shard: (\[.*\])/)[1]);
  assert.deepEqual(matrix, Array.from({ length: count }, (_, i) => i + 1));
});

test("compiler E2E shards reuse the VM and guests and run all recipe prerequisites", () => {
  const fixtures = workflow.split("  e2e-fixtures:\n")[1]?.split("\n  e2e-tests:")[0];
  const shards = workflow.split("  e2e-tests:\n")[1]?.split("\n  e2e-cases:")[0];
  assert.ok(fixtures && shards);
  assert.match(fixtures, /run: just backend-fixtures\n/);
  assert.match(fixtures, /if: inputs.run_e2e_tests == 'true'\n +run: just e2e-vm\n/);
  assert.match(fixtures, /path: \|\n +target\/e2e\/flick-vm\n/);
  assert.match(shards, /needs: e2e-fixtures\n/);
  assert.match(shards, /run: just e2e-js-prepare\n/);
  assert.match(shards, /name: e2e-backend-fixtures\n +path: target\n +- run: chmod \+x target\/e2e\/flick-vm\n/);
  // --no-deps bypasses these recipes. Keep new dependencies in sync.
  assert.match(justfile, /^e2e-compiler: e2e-cli e2e-vm$/m);
  assert.match(justfile, /^e2e-js-prepare: e2e-cli$/m);
  assert.match(justfile, /^e2e-prepare: e2e-compiler e2e-js-prepare$/m);
  assert.match(justfile, /^e2e-tests part="": e2e-prepare backend-fixtures$/m);
  const count = shards.match(/run: just --no-deps e2e-tests \$\{\{ matrix.shard \}\}\/(\d+)/)?.[1];
  assert.ok(count);
  const matrix = JSON.parse(shards.match(/shard: (\[.*\])/)[1]);
  assert.deepEqual(matrix, Array.from({ length: Number(count) }, (_, i) => i + 1));
});

test("plugin host tests reuse the guests even when compiler E2E is skipped", () => {
  const fixtures = workflow.split("  e2e-fixtures:\n")[1]?.split("\n  e2e-tests:")[0];
  const plugins = workflow.split("  plugins-host:\n")[1]?.split("\n  plugins-sdk-examples:")[0];
  assert.ok(fixtures && plugins);
  assert.match(fixtures, /if: inputs.run_e2e_tests == 'true' \|\| inputs.run_plugins == 'true'/);
  assert.match(plugins, /needs: e2e-fixtures\n/);
  assert.match(plugins, /run: just backend-test-runtimes\n/);
  assert.match(plugins, /name: e2e-backend-fixtures\n +path: target\n/);
  assert.match(plugins, /run: just --no-deps wasm-plugin-host-tests\n/);
  assert.match(justfile, /^wasm-plugin-host-tests: backend-fixtures backend-test-runtimes$/m);
  assert.match(justfile, /^ +cargo build -p flick --profile e2e --features wasm-plugins --test plugins$/m);
});
