import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const wasmDir = fileURLToPath(new URL("../src/playground/wasm", import.meta.url));

test("the built compiler takes the interfaces saved beside it", async (t) => {
  if (!existsSync(path.join(wasmDir, "builtin-interfaces.json"))) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }
  const compiler = await import("../src/playground/wasm/flick_wasm.js");
  compiler.initSync({ module: readFileSync(path.join(wasmDir, "flick_wasm_bg.wasm")) });
  const saved = readFileSync(path.join(wasmDir, "builtin-interfaces.json"));
  const damaged = Uint8Array.from(saved);
  damaged[damaged.length - 10]! ^= 1;

  assert.equal(compiler.install_builtin_interfaces(damaged), false);
  assert.equal(compiler.install_builtin_interfaces(saved), true);
  assert.equal(compiler.install_builtin_interfaces(saved), false, "they are in use already");

  const session = new compiler.Session();
  const source = 'module Main exposing (answer)\n\nanswer : List Int\nlet answer = List.map (+ 1) [41]\n';
  assert.deepEqual(JSON.parse(session.update(source)), []);
  assert.match(session.update(source.replace("41", '"x"')), /FLICK-T/);
});
