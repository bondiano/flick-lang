// Fetch an ordinary tagged package through a Git URL while keeping the
// integration test independent of a published release or external network.
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

import { parsePackageVersion } from "../../../../tools/release/seed.mjs";

const manifest = resolve(import.meta.dirname, "../../../../packages/std/flick.toml");
export const version = parsePackageVersion(readFileSync(manifest, "utf8"), manifest);

export function taggedPackage(root, env, sources) {
  const source = "https://example.invalid/test-dependency";
  const pkg = join(root, "origin");
  mkdirSync(pkg);
  writeFileSync(join(pkg, "flick.toml"), `schema-version = 1
[package]
name = "test-dependency"
version = "0.1.0"
[project]
kind = "lib"
[dependencies]
std = "${version}"
`);
  for (const [file, text] of Object.entries(sources)) {
    const path = join(pkg, "src", file);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, text);
  }
  const git = (...args) => execFileSync("git", args, { cwd: pkg, encoding: "utf8" }).trim();
  git("init", "--quiet");
  git("add", ".");
  git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
    "commit", "--quiet", "-m", "test(cli): package the fixture");
  git("tag", "v0.1.0");
  const installEnv = {
    ...env, GIT_CONFIG_COUNT: "1",
    GIT_CONFIG_KEY_0: "url." + pathToFileURL(pkg).href + ".insteadOf",
    GIT_CONFIG_VALUE_0: source,
  };
  return {
    source,
    dependency: `test-dependency = { git = "${source}", tag = "v0.1.0" }`,
    rev: git("rev-parse", "HEAD"),
    installEnv,
    remove: () => rmSync(pkg, { recursive: true, force: true }),
  };
}
