// Fetch an ordinary tagged package through a Git URL while keeping the
// integration test independent of a published release or external network.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

import { buildSeed } from "../../tools/release/seed.mjs";

const repo = resolve(import.meta.dirname, "../..");
const read = path => readFileSync(path, "utf8");
export const binary = resolve(process.env.FLICK_BIN ?? join(repo, "target/e2e/flick"));

export function voidFixture(root, env) {
  const source = "https://example.invalid/void-app";
  const pkg = join(root, "origin");
  mkdirSync(pkg);
  for (const file of ["src", "flick.toml"]) {
    cpSync(join(repo, "packages/void-app", file), join(pkg, file), { recursive: true });
  }
  const git = (...args) => execFileSync("git", args, { cwd: pkg, encoding: "utf8" }).trim();
  git("init", "--quiet");
  git("add", ".");
  git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
    "commit", "--quiet", "-m", "test(void): package the fixture");
  git("tag", "v0.1.0");
  const installEnv = {
    ...env, GIT_CONFIG_COUNT: "1",
    GIT_CONFIG_KEY_0: "url." + pathToFileURL(pkg).href + ".insteadOf",
    GIT_CONFIG_VALUE_0: source,
  };
  return {
    source,
    rev: git("rev-parse", "HEAD"),
    installEnv,
    remove: () => rmSync(pkg, { recursive: true, force: true }),
  };
}

// Both consumers use the real backend component from a local release index.
// Its relative asset URL goes away with the seed after the initial install.
// Setting the index also disables discovery of the compiler's own checkout.
export function buildInstalled(root, dir, target) {
  const seed = join(root, "seed");
  const env = {
    ...process.env, FLICK_NO_CHECKOUT_STD: "1", NO_COLOR: "1",
    FLICK_SEED_DIR: seed, FLICK_STORE: join(root, "store"),
    XDG_CACHE_HOME: join(root, "cache"), FLICK_BACKENDS_INDEX: join(seed, "backends.json"),
  };
  for (const key of ["FLICK_STD_PATH", "FLICK_BACKENDS_PATH", "NODE_PATH", "PORT", "VOID_DEMO_TOKEN"]) {
    delete env[key];
  }
  const fixture = voidFixture(root, env);
  buildSeed({ packagesDir: join(repo, "packages"), outDir: seed });
  const backend = join(repo, "backends", target, "package");
  const { identity, sha256, backend_api, ir } = JSON.parse(read(join(backend, "backend.json")));
  cpSync(join(backend, "component.wasm"), join(seed, "component.wasm"));
  writeFileSync(env.FLICK_BACKENDS_INDEX, JSON.stringify({
    backends: [{ ...identity, sha256, backend_api, ir, url: "../seed/component.wasm" }],
  }));
  const manifest = join(dir, "flick.toml");
  writeFileSync(manifest, read(manifest).replace(
    /path = "(?:\.\.\/)+packages\/void-app"/, `git = "${fixture.source}", tag = "v0.1.0"`));
  execFileSync(binary, ["install"], { cwd: dir, env: fixture.installEnv });
  const lock = () => read(join(dir, "flick.lock"));
  const pinned = lock();
  assert.ok(pinned.includes(fixture.source) && pinned.includes(fixture.rev));
  assert.ok(!pinned.includes(repo) && !pinned.includes(root));
  assert.ok(pinned.includes(`id = "flick/${target}"`) && pinned.includes(sha256));
  for (const name of ["void-http", "void-rpc"]) {
    assert.ok(pinned.includes(`subdir=packages/${name}`), name);
  }
  fixture.remove();
  for (const path of [seed, join(dir, ".flick")]) rmSync(path, { recursive: true, force: true });
  // As in the compiler's own Go tests, the modules from runtime-go/go.mod
  // must already be in the Go cache. Deny network on the rebuild.
  if (target === "go") {
    env.GOPROXY = "off";
    env.GONOPROXY = "none";
  }
  execFileSync(binary, ["install", "--locked", "--offline"], { cwd: dir, env });
  execFileSync(binary, ["build", "--offline", "--warnings-as-errors"], { cwd: dir, env });
  assert.equal(lock(), pinned);
  return env;
}
