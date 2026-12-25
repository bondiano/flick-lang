// Fetch an ordinary tagged package through a Git URL while keeping the
// integration test independent of a published release or external network.
import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

export function voidFixture(root, env) {
  const repo = resolve(import.meta.dirname, "../..");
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
