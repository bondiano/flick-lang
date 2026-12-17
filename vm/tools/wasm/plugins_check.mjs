#!/usr/bin/env node
// The fixture VM plugin in the browser build of the VM, through jco: the
// pinned component of vm/tests/plugin-fixture, transpiled, runs the
// fixture's image on Reference and the Engine with the results the native VM gives
// (vm/flick-vm/tests/vm_plugins.rs), and a sandbox without `plugins` loads
// none of it. Both runs call one instance, so the second counts on.
//
// Usage: node vm/tools/wasm/plugins_check.mjs <flick> <flick_vm_wasm.wasm> [wasm-bindgen]
// where the VM is built with `--features vm-plugins`.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { transpile, writeFiles } from "@bytecodealliance/jco-transpile";

import { findSingleFvm } from "./checks.mjs";
import { vmPlugin } from "./plugin_bridge.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");
const fixture = path.join(root, "vm/tests/plugin-fixture");
const [flick, wasm, wasmBindgen = "wasm-bindgen"] = process.argv.slice(2);
assert.ok(flick && wasm, "usage: plugins_check.mjs <flick> <flick_vm_wasm.wasm> [wasm-bindgen]");

function run(cmd, args, options = {}) {
  const result = spawnSync(cmd, args, { encoding: "utf8", ...options });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, `${cmd} ${args.join(" ")}\n${result.stdout}\n${result.stderr}`);
}

const work = mkdtempSync(path.join(tmpdir(), "flick-vm-plugins-"));
try {
  const app = path.join(work, "app");
  cpSync(path.join(fixture, "src"), path.join(app, "src"), { recursive: true });
  cpSync(path.join(fixture, "flick.toml"), path.join(app, "flick.toml"));
  // the package the app depends on by path: its bindings and component
  for (const part of ["flick.toml", "flick", "package"]) {
    cpSync(path.join(fixture, "plugin", part), path.join(app, "plugin", part), { recursive: true });
  }
  const env = { ...process.env, FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? path.join(root, "packages/std") };
  run(flick, ["build", "--target", "vm", "--out-dir", "dist"], { cwd: app, env });
  const image = readFileSync(findSingleFvm(path.join(app, "dist")));

  const pkg = path.join(work, "pkg");
  run(wasmBindgen, ["--target", "nodejs", "--out-dir", pkg, wasm]);
  const vm = createRequire(import.meta.url)(path.join(pkg, "flick_vm_wasm.js"));

  const component = path.join(fixture, "plugin/package/component.wasm");
  const jco = path.join(work, "jco");
  const { files } = await transpile(component, { outDir: jco, name: "vm_fixture", noTypescript: true });
  await writeFiles(files);
  const { runtime } = await import(pathToFileURL(path.join(jco, "vm_fixture.js")).href);
  const plugin = vmPlugin(runtime);

  const config = JSON.stringify({ capabilities: ["plugins"], hostMode: "deterministic" });
  const expected = {
    0: "unprepared: hello, vm, 159, calls 1 2\n",
    1: "prepared: hello, vm, 159, calls 3 4\n",
  };
  for (const [tier, stdout] of Object.entries(expected)) {
    const result = JSON.parse(vm.run_image_with_plugins(image, Number(tier), [plugin], config));
    assert.deepEqual(result, { ok: true, stdout }, `tier ${tier}`);
  }

  const denied = JSON.parse(vm.run_image_with_plugins(image, 1, [plugin], JSON.stringify({ capabilities: [] })));
  assert.equal(denied.ok, false);
  assert.match(denied.message, /does not grant the capability `plugins`/);
  console.log("vm-wasm plugins: the fixture plugin through jco on Reference and the Engine, and the sandbox denying it: passed");
} finally {
  rmSync(work, { recursive: true, force: true });
}
