import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const read = (file) => readFileSync(new URL(`../../${file}`, import.meta.url), "utf8");

test("perf measures the same standalone VM that release packages", () => {
  const config = read(".cargo/config.toml");
  const alias = config.match(/^build-vm-release\s*=\s*"([^"]+)"/m)?.[1];
  assert.ok(alias, "missing cargo build-vm-release alias");
  assert.match(alias, /--config vm\/flick-vm\/release\.toml\b/);
  assert.match(alias, /--release\b/);
  assert.match(alias, /-p flick-vm\b/);
  assert.match(alias, /--bin flick-vm\b/);
  assert.doesNotMatch(alias, /--(?:no-default-|all-)?features\b/);

  for (const dist of ["server", "client", "dev"]) {
    const distAlias = config.match(new RegExp(`^build-vm-${dist}\\s*=\\s*"([^"]+)"`, "m"))?.[1];
    assert.ok(distAlias, `missing cargo build-vm-${dist} alias`);
    assert.match(distAlias, /--config vm\/flick-vm\/release\.toml\b/);
    assert.match(distAlias, /--release\b/);
    assert.match(distAlias, /-p flick-vm\b/);
    assert.match(distAlias, /--bin flick-vm\b/);
    assert.match(distAlias, new RegExp(`--no-default-features --features dist-${dist}\\b`));
  }

  const release = read(".github/workflows/release.yml");
  assert.match(release, /node tools\/release\/vm-archives\.mjs stage/);
  assert.match(release, /--target "\$\{\{ matrix\.target \}\}"/);
  const built = [...release.matchAll(/--distributions ([\w,]+)/g)].flatMap((found) => found[1].split(","));
  assert.deepEqual(built.sort(), ["client", "dev", "server"]);
  const archivesScript = read("tools/release/vm-archives.mjs");
  assert.match(archivesScript, /`build-vm-\$\{distribution\}`/);

  const perf = read("justfile").match(/^perf:\n((?: +.+\n)+)/m)?.[1];
  assert.match(perf, /^ +cargo build-vm-release$/m);
  assert.match(read("tools/perf/index.mjs"), /execFileSync\("cargo", \["build-vm-release"\]/);
});

test("a release step that Windows runs too does not continue a line in PowerShell", () => {
  const jobs = read(".github/workflows/release.yml").split(/^ {2}(?=[\w-]+:$)/m);
  const windows = jobs.filter((job) => /os: windows-/.test(job));
  assert.equal(windows.length, 2);
  for (const step of windows.flatMap((job) => job.split(/^ {6}- /m))) {
    if (/\\$/m.test(step)) assert.match(step, /^ {8}shell: bash$/m, step);
  }
});
