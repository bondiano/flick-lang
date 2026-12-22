import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const workflow = readFileSync(new URL("../workflows/ci-e2e.yml", import.meta.url), "utf8");
const justfile = readFileSync(new URL("../../justfile", import.meta.url), "utf8");

test("compiler E2E shards share one guest build and still run all recipe prerequisites", () => {
  const fixtures = workflow.split("  e2e-fixtures:\n")[1]?.split("\n  e2e-tests:")[0];
  const shards = workflow.split("  e2e-tests:\n")[1]?.split("\n  e2e-cases:")[0];
  assert.ok(fixtures && shards);
  assert.match(fixtures, /run: just backend-fixtures\n/);
  assert.match(shards, /needs: e2e-fixtures\n/);
  assert.match(shards, /run: just e2e-prepare\n/);
  // --no-deps skips precisely the two recipes above. Keep new dependencies in sync.
  assert.match(justfile, /^e2e-tests part="": e2e-prepare backend-fixtures$/m);
  const count = shards.match(/run: just --no-deps e2e-tests \$\{\{ matrix.shard \}\}\/(\d+)/)?.[1];
  assert.ok(count);
  const matrix = JSON.parse(shards.match(/shard: (\[.*\])/)[1]);
  assert.deepEqual(matrix, Array.from({ length: Number(count) }, (_, i) => i + 1));
});
