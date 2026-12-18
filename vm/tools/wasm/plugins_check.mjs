#!/usr/bin/env node
// The fixture VM plugin in the browser build of the VM, through jco: the
// pinned component of vm/tests/plugin-fixture, transpiled, runs the
// fixture's image on Reference and the Engine with the results the native VM gives
// (vm/flick-vm/tests/vm_plugins.rs), and a sandbox without `plugins` loads
// none of it. Both runs call one instance, so the second counts on. The
// bytes sample of vm/tests/plugin-bytes passes its buffers by handle.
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
const [flick, wasm, wasmBindgen = "wasm-bindgen"] = process.argv.slice(2);
assert.ok(flick && wasm, "usage: plugins_check.mjs <flick> <flick_vm_wasm.wasm> [wasm-bindgen]");

function run(cmd, args, options = {}) {
  const result = spawnSync(cmd, args, { encoding: "utf8", ...options });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, `${cmd} ${args.join(" ")}\n${result.stdout}\n${result.stderr}`);
}

const work = mkdtempSync(path.join(tmpdir(), "flick-vm-plugins-"));
const env = { ...process.env, FLICK_STD_PATH: process.env.FLICK_STD_PATH ?? path.join(root, "packages/std") };

// The image of the app of `vm/tests/<project>` and its plugin through jco.
async function prepare(project, name) {
  const source = path.join(root, "vm/tests", project);
  const app = path.join(work, project);
  cpSync(path.join(source, "src"), path.join(app, "src"), { recursive: true });
  cpSync(path.join(source, "flick.toml"), path.join(app, "flick.toml"));
  // the package the app depends on by path: its bindings and component
  for (const part of ["flick.toml", "flick", "package"]) {
    cpSync(path.join(source, "plugin", part), path.join(app, "plugin", part), { recursive: true });
  }
  run(flick, ["build", "--target", "vm", "--out-dir", "dist"], { cwd: app, env });
  const image = readFileSync(findSingleFvm(path.join(app, "dist")));
  const jco = path.join(work, `${project}-jco`);
  const component = path.join(source, "plugin/package/component.wasm");
  const { files } = await transpile(component, { outDir: jco, name, noTypescript: true });
  await writeFiles(files);
  const { runtime } = await import(pathToFileURL(path.join(jco, `${name}.js`)).href);
  return { image, plugin: vmPlugin(runtime) };
}

try {
  const pkg = path.join(work, "pkg");
  run(wasmBindgen, ["--target", "nodejs", "--out-dir", pkg, wasm]);
  const vm = createRequire(import.meta.url)(path.join(pkg, "flick_vm_wasm.js"));
  const { image, plugin } = await prepare("plugin-fixture", "vm_fixture");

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

  // with no arguments, which it reads, the sample mixes 1 KiB three times
  const bytes = await prepare("plugin-bytes", "vm_bytes");
  const withArgs = JSON.stringify({ capabilities: ["plugins", "env"], hostMode: "deterministic" });
  for (const tier of [0, 1]) {
    const result = JSON.parse(vm.run_image_with_plugins(bytes.image, tier, [bytes.plugin], withArgs));
    assert.deepEqual(result, { ok: true, stdout: "mix 1024 x3: 1024 bytes, Some 72 Some 97\n" }, `bytes, tier ${tier}`);
  }
  console.log("vm-wasm plugins: the fixture and bytes plugins through jco on Reference and the Engine, and the sandbox denying them: passed");
} finally {
  rmSync(work, { recursive: true, force: true });
}
