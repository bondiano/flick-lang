// Run from the isolated distribution matrix with the exact staged binaries.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { appendFileSync, copyFileSync, mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { join } from "node:path";

export function verifyQuickbins(stage, flick, reduced, env) {
  const suffix = process.platform === "win32" ? ".exe" : "";
  const project = join(stage, "quickbin project");
  const isolated = join(stage, "relocated");
  mkdirSync(join(project, "src"), { recursive: true });
  mkdirSync(isolated);
  writeFileSync(join(project, "flick.toml"), `schema-version = 1
[project]
kind = "app"
entry = "Main"
[dependencies]
std = "0.4.0"
`);
  writeFileSync(join(project, "src/Main.fl"), `module Main exposing (main)
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "shipped"
`);
  const runtime = dist => join(stage, "runtimes", dist, "flick-vm" + suffix);
  const artifact = join(project, "out", "flick-main" + suffix);
  function build(dist, override, compiler = flick) {
    const args = ["build", "--offline", "--target", "vm", "--exe", "--out-dir", "out", "--tier", "reference", "--capabilities", "pure", "--fuel", "1000000"];
    if (dist) args.push("--runtime", dist);
    const vars = { ...env, PATH: "" };
    if (override) vars.FLICK_VM_BIN = override;
    return spawnSync(compiler, args, { cwd: project, env: vars, encoding: "utf8", timeout: 90_000 });
  }
  function ship(dist, label, selection = dist) {
    const result = build(selection);
    assert.equal(result.status, 0, result.stderr);
    const bytes = readFileSync(artifact);
    const expected = readFileSync(runtime(dist));
    assert(bytes.subarray(0, expected.length).equals(expected), "cached binary belongs to another distribution");
    const executable = join(isolated, label + suffix);
    copyFileSync(artifact, executable);
    const run = spawnSync(executable, [], { cwd: isolated, env: { PATH: "" }, encoding: "utf8", timeout: 30_000 });
    assert.equal(run.status, 0, run.stderr);
    assert.equal(run.stdout, "shipped\n");
    return bytes;
  }

  for (const dist of ["server", "client", "mobile", "dev"]) ship(dist, dist);
  ship("dev", "default-dev", null);
  // A sibling is a fallback path, never a fallback distribution. Even a
  // cached pure app must reject a client binary for the implicit dev choice.
  const sibling = join(stage, "flick-vm" + suffix);
  renameSync(runtime("dev"), sibling);
  const legacy = build();
  assert.equal(legacy.status, 0, legacy.stderr);
  const dev = readFileSync(sibling);
  assert(readFileSync(artifact).subarray(0, dev.length).equals(dev));
  renameSync(sibling, runtime("dev"));
  copyFileSync(runtime("client"), sibling);
  renameSync(runtime("dev"), runtime("dev") + ".bak");
  const wrongSibling = build();
  assert.equal(wrongSibling.status, 1, wrongSibling.stderr);
  assert.match(wrongSibling.stderr, /requested .dev., found .client./);
  renameSync(runtime("dev") + ".bak", runtime("dev"));
  // The reduced CLI lacks a listener itself but can ship an installed server.
  const external = build("server", runtime("server"), reduced);
  assert.equal(external.status, 0, external.stderr);
  const server = readFileSync(runtime("server"));
  assert(readFileSync(artifact).subarray(0, server.length).equals(server));
  const before = ship("client", "client-again");
  assert(ship("client", "unchanged").equals(before));
  // The same executable with trailing padding is still a valid runtime.
  appendFileSync(runtime("client"), Buffer.from("changed runtime bytes"));
  assert(!ship("client", "replaced").equals(before));
  const saved = readFileSync(artifact);
  const missing = build("client", join(stage, "missing binary" + suffix));
  assert.notEqual(missing.status, 0);
  assert.match(missing.stderr, /FLICK-P013/);
  assert(readFileSync(artifact).equals(saved));
  for (const selection of ["server", "client", "mobile", undefined]) {
    const wrong = selection === "client" ? "dev" : "client";
    const failed = build(selection, runtime(wrong));
    assert.notEqual(failed.status, 0);
    for (const part of ["FLICK_VM_BIN", selection ?? "dev", wrong]) {
      assert(failed.stderr.includes(part), failed.stderr);
    }
    assert(readFileSync(artifact).equals(saved), "failed preflight replaced existing output");
  }

  appendFileSync(join(project, "flick.toml"), '\n[target.vm]\nruntime = "client"\n');
  ship("client", "configured", null);
  ship("server", "explicit");
}
