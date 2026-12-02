import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { verifyCompiler } from "./incremental/compiler.mjs";

const builder = fileURLToPath(new URL("./incremental/compiler.mjs", import.meta.url));

test("release provenance checks the built program, the clean source and the actual JavaScript runtime", () => {
  const scratch = mkdtempSync(path.join(tmpdir(), "flick-provenance-"));
  const source = path.join(scratch, "source");
  const target = path.join(scratch, "target");
  const file = (name, contents) => {
    const dest = path.join(source, name);
    mkdirSync(path.dirname(dest), { recursive: true });
    writeFileSync(dest, contents);
  };
  const git = (...args) => execFileSync("git", [
    "-c", "core.hooksPath=" + path.join(scratch, "no-hooks"), "-c", "commit.gpgsign=false",
    "-c", "user.name=Flick benchmark", "-c", "user.email=benchmark@localhost", ...args,
  ], { cwd: source, stdio: "pipe" });
  const code = (revision) => file("src/main.rs", 'fn main() { println!("' + revision + '"); }\n');
  const build = (name, args = []) => {
    const binary = path.join(scratch, name + (process.platform === "win32" ? ".exe" : ""));
    execFileSync(process.execPath, [builder, "--source", source, "--target-dir", target, "--out", binary, ...args],
      { stdio: "pipe", env: { ...process.env, RUSTC_WRAPPER: "", RUSTC_WORKSPACE_WRAPPER: "" } });
    return binary;
  };

  try {
    file(".gitignore", "/runtime/dist\n");
    file("Cargo.toml", '[package]\nname="flick"\nversion="1.0.0"\nedition="2021"\n');
    for (const name of ["packages/std/std.fl", "flick-backend-support/src/opt/pass.rs",
      "backends/js/package/component.wasm", "backends/go/package/component.wasm"]) file(name, name);
    file("runtime/package.json", "{}\n");
    file("runtime/dist/rt/index.js", "export const version = 1;\n");
    file("runtime/dist/aux.js", "constant\n");
    code("first");
    execFileSync("cargo", ["generate-lockfile"], { cwd: source, stdio: "pipe" });
    git("init", "--quiet");
    git("add", ".");
    git("commit", "--quiet", "-m", "Fixture");
    const a = build("first");
    assert.equal(verifyCompiler(source, a).version, "first");
    const [seed] = readdirSync(target);
    const runtime = path.join(source, "runtime/dist");
    renameSync(path.join(runtime, "aux.js"), path.join(runtime, "renamed.js"));
    assert.throws(() => verifyCompiler(source, a), /compiler provenance/);
    renameSync(path.join(runtime, "renamed.js"), path.join(runtime, "aux.js"));
    file("runtime/dist/aux.js", "modified\n");
    assert.throws(() => verifyCompiler(source, a), /compiler provenance/);
    file("runtime/dist/aux.js", "constant\n");
    code("second");
    assert.throws(() => verifyCompiler(source, a), /modified or untracked/);
    git("commit", "--quiet", "-am", "Change output");
    assert.throws(() => verifyCompiler(source, a), /compiler provenance/);
    const b = build("second", ["--dependency-seed", path.join(target, seed)]);
    const second = verifyCompiler(source, b);
    assert.equal(second.version, "second");
    assert.notEqual(second.binarySha256, JSON.parse(readFileSync(a + ".provenance.json")).binarySha256);
    writeFileSync(b, "invalid executable");
    assert.throws(() => verifyCompiler(source, b), /binary digest/);
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
});
