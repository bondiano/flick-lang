import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, readFileSync, renameSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import path from "node:path";

export function writeSnapshot(project, next, previous = {}) {
  for (const relative of Object.keys(previous)) {
    if (!Object.hasOwn(next, relative)) rmSync(path.join(project, relative));
  }
  for (const [relative, source] of Object.entries(next)) {
    if (previous[relative] === source) continue;
    const dest = path.join(project, relative);
    mkdirSync(path.dirname(dest), { recursive: true });
    writeFileSync(dest, source);
  }
}

// Each clean evaluation uses the same absolute paths and starts with empty
// Flick caches and outputs. Restore the measured state even on a failed oracle.
export function withCleanState(project, cacheHome, reserve, action, packageStore, sourcePackage) {
  const paths = [path.join(project, ".flick"), path.join(project, "dist"), cacheHome];
  if (packageStore) paths.push(packageStore);
  mkdirSync(reserve);
  try {
    paths.forEach((source, i) => {
      if (existsSync(source)) renameSync(source, path.join(reserve, String(i)));
    });
    try {
      if (sourcePackage) {
        const original = path.join(reserve, String(paths.length - 1), sourcePackage);
        mkdirSync(packageStore, { recursive: true });
        cpSync(original, path.join(packageStore, sourcePackage), { recursive: true });
      }
      return action();
    } finally {
      for (const source of paths) rmSync(source, { force: true, recursive: true });
    }
  } finally {
    paths.forEach((source, i) => {
      const saved = path.join(reserve, String(i));
      if (existsSync(saved)) renameSync(saved, source);
    });
    rmSync(reserve, { recursive: true });
  }
}

export function linkRuntime(root, runtime) {
  if (!existsSync(path.join(runtime, "dist", "rt", "index.js"))) {
    throw new Error("Build the JS runtime with pnpm -C runtime build, or set FLICK_RUNTIME_PATH to its built package");
  }
  const scope = path.join(root, "node_modules", "@flick-lang");
  mkdirSync(scope, { recursive: true });
  symlinkSync(runtime, path.join(scope, "runtime"), process.platform === "win32" ? "junction" : "dir");
}

// The lock and installed Geo library exercise the same cross-project candidate
// as independent_projects_reuse_a_native_specialization_template in flick/tests/cli.
export function lockedCopies(root, manifest) {
  const lib = {
    "lib/flick.toml": 'schema-version = 1\n[package]\nname = "geo"\nversion = "1.0.0"\n[project]\nkind = "lib"\n',
    "lib/src/Geo.fl": "module Geo exposing (repeat)\n\nrepeat : a -> List a\nlet repeat x = [" +
      Array(80).fill("x").join(", ") + "]\n",
  };
  // Frame every file exactly as flick/src/fetch/download.rs::tree_hash does.
  const hash = createHash("sha256");
  for (const name of Object.keys(lib).sort()) {
    const size = Buffer.alloc(8);
    size.writeBigUInt64LE(BigInt(Buffer.byteLength(lib[name])));
    hash.update(name).update(Buffer.from([0])).update(size).update(lib[name]);
  }
  const checksum = hash.digest("hex");
  writeSnapshot(path.join(root, "packages", checksum), lib);
  const dependency = 'geo = { git = "https://example.invalid/geo", tag = "v1.0.0", subdir = "lib" }';
  const lock = 'version = 1\n[[package]]\nname = "geo"\nversion = "1.0.0"\n' +
    'source = "git+https://example.invalid/geo?tag=v1.0.0&subdir=lib#0123abcd"\nchecksum = "sha256:' + checksum + '"\n';
  const app = (value) => ({
    "flick.toml": manifest.replace("[dependencies]\n", "[dependencies]\n" + dependency + "\n"),
    "flick.lock": lock,
    "src/App/Main.fl": "module App.Main exposing (main)\nimport Geo exposing (repeat)\nimport Host\nimport Platform\n\n" +
      "main : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (show " +
      "(Option.with_default 0 (List.head (repeat " + value + "))))\n",
  });
  return { before: app(11), after: app(37), expectedBefore: "11", expectedAfter: "37", sourcePackage: checksum };
}

export function prepareBranches(project, fixture) {
  const git = (...args) => execFileSync("git",
    ["-c", "core.hooksPath=" + path.join(project, ".git", "unused-hooks"), "-c", "user.name=Flick benchmark",
      "-c", "user.email=benchmark@localhost", "-c", "commit.gpgsign=false", ...args],
    { cwd: project, stdio: "pipe" });
  git("init", "--quiet", "--initial-branch=a");
  git("add", "--", ...Object.keys(fixture.before));
  git("commit", "--quiet", "-m", "fixture A");
  git("switch", "--quiet", "-c", "b");
  writeSnapshot(project, fixture.after, fixture.before);
  git("add", "-u");
  git("add", "--", ...Object.keys(fixture.after));
  git("commit", "--quiet", "-m", "fixture B");
  const select = (name) => git("switch", "--quiet", name);
  select("a");
  return select;
}

// The host verifies the same package pin when it loads the JS component.
export function jsComponentDigest(backends) {
  const pkg = path.join(backends, "js", "package");
  const pin = JSON.parse(readFileSync(path.join(pkg, "backend.json"), "utf8"));
  const sha256 = createHash("sha256").update(readFileSync(path.join(pkg, "component.wasm"))).digest("hex");
  if (pin.identity.id !== "flick/js" || pin.sha256 !== sha256) throw new Error("invalid JS component pin in " + pkg);
  return sha256;
}

export function projectionWitness(source, embedded) {
  const main = /^export const main = [\s\S]*?^};/m.exec(source)?.[0];
  if (!main) throw new Error("could not locate the emitted App.Main.main function");
  const lines = main.split("\n").map((line) => line.trim()).filter((line) => line && !line.startsWith("//"));
  const namespace = /^import \* as ([\w$]+) from "\.\/Lib\.js";$/m.exec(source)?.[1];
  const projection = lines.find((line) => /[\w$]+\.name\b/.test(line));
  const getter = namespace && lines.find((line) =>
    Array.from(line.matchAll(/([\w$]+)\.get(?:\$\d+)?\b/g)).some((read) => read[1] === namespace));
  if (embedded ? !projection || getter : !getter || projection) {
    throw new Error("expected " + (embedded ? "an embedded .name projection" : "a call using the imported getter") +
      " in App.Main.main:\n" + lines.join("\n"));
  }
  return embedded ? projection : getter;
}
