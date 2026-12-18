import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

for (const name of ["ci", "vm", "semantic-identity"]) {
  test(`${name} supersedes old main and PR checks but keeps release tags separate`, () => {
    const yaml = readFileSync(new URL(`../workflows/${name}.yml`, import.meta.url), "utf8");
    const block = yaml.match(/^concurrency:\n((?:  .+\n)+)/m)?.[1];
    // github.ref is stable across pushes to a branch or PR, and unique per tag.
    assert.equal(block.match(/^  group: (.+)$/m)?.[1], 'ci-${{ github.workflow }}-${{ github.ref }}');
    assert.equal(
      block.match(/^  cancel-in-progress: (.+)$/m)?.[1],
      "${{ github.event_name == 'pull_request' || github.ref == 'refs/heads/main' }}",
    );
  });
}
