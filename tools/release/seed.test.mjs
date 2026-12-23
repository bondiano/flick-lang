import assert from "node:assert/strict";
import fs from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { buildSeed, parsePackageVersion, treeHash } from "./seed.mjs";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));

test("parsePackageVersion reads [package] version and ignores other sections", () => {
  const sample = `
schema-version = 1

[other]
version = "9.9.9"

[package]
name = "std"
version = "0.4.2" # trailing comment
roles = 1
`;
  assert.equal(parsePackageVersion(sample), "0.4.2");
  assert.throws(() => parsePackageVersion("[project]\nkind = \"lib\"\n"), /missing \[package\] version/);
});

test("buildSeed bundles every implicit package with valid sha256 tree hashes", () => {
  const dir = fs.mkdtempSync(path.join(tmpdir(), "flick-seed-test-"));
  try {
    const outDir = path.join(dir, "seed");
    const manifest = buildSeed({
      packagesDir: path.join(repoRoot, "packages"),
      outDir,
    });
    assert.equal(manifest.version, 1);
    const compiler = fs.readFileSync(path.join(repoRoot, "flick-core/src/implicit_packages.rs"), "utf8");
    const implicitList = compiler.match(/pub const IMPLICIT_PACKAGES: &\[&str\] = &\[([^\]]+)\];/)[1];
    const sourceList = compiler.match(/pub const OFFICIAL_SOURCE_PACKAGES: &\[&str\] = &\[([^\]]+)\];/)[1];
    const expected = new Set([
      ...[...implicitList.matchAll(/"([^"]+)"/g)].map((match) => match[1]),
      ...[...sourceList.matchAll(/"([^"]+)"/g)].map((match) => match[1]),
    ]);
    assert.deepEqual(new Set(manifest.packages.map((p) => p.name)), expected);
    for (const entry of manifest.packages) {
      assert.match(entry.tree_hash, /^[0-9a-f]{64}$/);
      assert.ok(entry.source.endsWith(`&subdir=packages/${entry.name}`), entry.source);
      assert.ok(fs.existsSync(path.join(outDir, "packages", entry.name, "flick.toml")));
      // Re-hashing from a virtual root matches the recorded hash.
      const recomputed = treeHash(path.join(outDir, "packages", entry.name), `packages/${entry.name}`);
      assert.equal(recomputed, entry.tree_hash);
    }
    const written = JSON.parse(fs.readFileSync(path.join(outDir, "seed.json"), "utf8"));
    assert.deepEqual(written, manifest);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test("buildSeed refuses symlinks inside package directories", () => {
  const dir = fs.mkdtempSync(path.join(tmpdir(), "flick-seed-symlink-"));
  try {
    const pkgDir = path.join(dir, "packages", "std");
    fs.mkdirSync(path.join(pkgDir, "src"), { recursive: true });
    fs.writeFileSync(
      path.join(pkgDir, "flick.toml"),
      '[package]\nname = "std"\nversion = "0.3.0"\n',
    );
    fs.symlinkSync("/etc/hosts", path.join(pkgDir, "src", "link.fl"));
    assert.throws(
      () =>
        buildSeed({
          packagesDir: path.join(dir, "packages"),
          outDir: path.join(dir, "out"),
          packages: ["std"],
        }),
      /refusing symlink/,
    );
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
