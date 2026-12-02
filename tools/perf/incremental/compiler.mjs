// Build and verify the release compiler together with its measured checkout.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { constants, copyFileSync, cpSync, existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync,
  readdirSync, realpathSync, writeFileSync } from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";

const buildArgs = ["build", "--locked", "--release", "-p", "flick", "--bin", "flick"];
const text = (cwd, command, args) => execFileSync(command, args, { cwd, encoding: "utf8" }).trim();
const digest = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");

function runtimeDigest(root) {
  // Node also uses package.json to resolve the exports of the built runtime.
  const hash = createHash("sha256");
  function include(bytes) {
    const length = Buffer.alloc(8);
    length.writeBigUInt64BE(BigInt(bytes.length));
    hash.update(length).update(bytes);
  }
  function visit(name) {
    const absolute = path.join(root, ...name.split("/"));
    const entry = lstatSync(absolute);
    if (entry.isDirectory()) {
      for (const child of readdirSync(absolute).sort()) visit(name + "/" + child);
    } else {
      assert.ok(entry.isFile(), "expected a regular runtime file: " + name);
      include(Buffer.from(name));
      include(readFileSync(absolute));
    }
  }
  const entryPoint = path.join(root, "dist/rt/index.js");
  assert.ok(existsSync(entryPoint) && lstatSync(entryPoint).isFile(), "build the JavaScript runtime in " + root);
  visit("package.json");
  visit("dist");
  return hash.digest("hex");
}

function sourceInfo(checkout) {
  const git = (...args) => text(checkout, "git", args);
  assert.equal(realpathSync(git("rev-parse", "--show-toplevel")), realpathSync(checkout), "supply the checkout root");
  const dirty = git("status", "--porcelain=v1", "--untracked-files=all", "--ignore-submodules=none");
  assert.equal(dirty, "", "compiler checkout has modified or untracked inputs");
  const object = (name) => git("rev-parse", "--verify", name);
  return {
    revision: object("HEAD"), tree: object("HEAD^{tree}"),
    optimizerTree: object("HEAD:flick-backend-support/src/opt"), standardLibraryTree: object("HEAD:packages/std"),
    backends: Object.fromEntries(["js", "go"].map((id) =>
      [id, digest(path.join(checkout, "backends", id, "package", "component.wasm"))])),
    runtimeSha256: runtimeDigest(path.join(checkout, "runtime")),
  };
}

function identify(checkout, binary, source, binarySha256 = digest(binary)) {
  return { schema: 1, ...source, binarySha256, version: text(checkout, binary, ["--version"]),
    rustc: text(checkout, process.env.RUSTC || "rustc", ["-Vv"]) };
}

export function verifyCompiler(checkout, binary) {
  const file = path.resolve(binary);
  const manifest = file + ".provenance.json";
  assert.ok(existsSync(manifest), "missing compiler provenance at " + manifest);
  const recorded = JSON.parse(readFileSync(manifest, "utf8"));
  const binarySha256 = digest(file);
  assert.equal(binarySha256, recorded.binarySha256, "compiler binary digest differs from its manifest");
  const observed = identify(checkout, file, sourceInfo(checkout), binarySha256);
  assert.deepEqual(observed, recorded, "compiler provenance does not match the binary and checkout");
  return recorded;
}

function buildCompiler(checkout, target, out, seed) {
  const before = sourceInfo(checkout);
  assert.ok(!existsSync(out) && !existsSync(out + ".provenance.json"), "compiler output must be new");
  mkdirSync(target, { recursive: true });
  // Each invocation has a private target, including invocations for the same checkout.
  const privateTarget = mkdtempSync(path.join(target, before.revision.slice(0, 9) + "-"));
  const env = { ...process.env, CARGO_TARGET_DIR: privateTarget, CARGO_BUILD_BUILD_DIR: privateTarget };
  const cargo = (args) => execFileSync("cargo", args, { cwd: checkout, env, stdio: "inherit" });
  if (seed) {
    // Reuse only dependency artifacts. Remove compiled local packages and
    // build scripts before Cargo can consult their filesystem fingerprints.
    cpSync(path.join(seed, "release"), path.join(privateTarget, "release"), {
      recursive: true, verbatimSymlinks: true, preserveTimestamps: true, mode: constants.COPYFILE_FICLONE,
    });
    const metadata = JSON.parse(text(checkout, "cargo", ["metadata", "--locked", "--no-deps", "--format-version", "1"]));
    cargo(["clean", "--release", ...metadata.packages.flatMap((pkg) => ["-p", pkg.name])]);
  }
  cargo(buildArgs);
  const executable = path.join(privateTarget, "release", process.platform === "win32" ? "flick.exe" : "flick");
  assert.deepEqual(sourceInfo(checkout), before, "compiler inputs changed during the build");
  const provenance = identify(checkout, executable, before);
  mkdirSync(path.dirname(out), { recursive: true });
  copyFileSync(executable, out, constants.COPYFILE_EXCL);
  writeFileSync(out + ".provenance.json", JSON.stringify(provenance, null, 2) + "\n", { flag: "wx" });
  verifyCompiler(checkout, out);
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  const { values } = parseArgs({ options: {
    source: { type: "string" }, "target-dir": { type: "string" }, out: { type: "string" },
    "dependency-seed": { type: "string" },
  } });
  for (const key of ["source", "target-dir", "out"]) assert.ok(values[key], "missing --" + key);
  buildCompiler(path.resolve(values.source), path.resolve(values["target-dir"]), path.resolve(values.out),
    values["dependency-seed"] && path.resolve(values["dependency-seed"]));
}
