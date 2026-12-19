import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const read = (file) => readFileSync(new URL(`../../${file}`, import.meta.url), "utf8");

test("perf measures the same standalone VM that release packages", () => {
  const alias = read(".cargo/config.toml").match(/^build-vm-release\s*=\s*"([^"]+)"/m)?.[1];
  assert.ok(alias, "missing cargo build-vm-release alias");
  assert.match(alias, /--config vm\/flick-vm\/release\.toml\b/);
  assert.match(alias, /--release\b/);
  assert.match(alias, /-p flick-vm\b/);
  assert.match(alias, /--bin flick-vm\b/);
  assert.doesNotMatch(alias, /--(?:no-default-|all-)?features\b/);

  const release = read(".github/workflows/release.yml");
  assert.match(release, /cargo build-vm-release --locked --target \$\{\{ matrix\.target \}\}/);
  const perf = read("justfile").match(/^perf:\n((?: +.+\n)+)/m)?.[1];
  assert.match(perf, /^ +cargo build-vm-release$/m);
  assert.match(read("tools/perf/index.mjs"), /execFileSync\("cargo", \["build-vm-release"\]/);
});
