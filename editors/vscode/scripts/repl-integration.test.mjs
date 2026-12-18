// Real-binary integration tests for the VS Code Flick REPL client (`#1024`).
//
//   FLICK_BIN=$PWD/target/e2e/flick node --test editors/vscode/scripts/repl-integration.test.mjs

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { createRequire } from "node:module";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { createMockVscode } from "./mock-vscode.mjs";

const require = createRequire(import.meta.url);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const { createReplClient } = require(path.join(root, "repl-client.js"));

test(
  "real FLICK_BIN integration: let + expr, type error at exact buffer line, loop () + interrupt, and restart",
  { skip: !process.env.FLICK_BIN },
  async (t) => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-e2e-"));
    const srcDir = path.join(tmpDir, "src", "App");
    fs.mkdirSync(srcDir, { recursive: true });
    t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));

    fs.writeFileSync(
      path.join(tmpDir, "flick.toml"),
      'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n',
    );
    const mainFl = path.join(srcDir, "Main.fl");
    // 0-based lines:
    // 0: module App.Main exposing (..)
    // 1:
    // 2: double : Int -> Int
    // 3: let double x = x + x
    // 4:
    // 5: double 21
    // 6: 1 + "oops"
    // 7: loop : Unit -> Unit
    // 8: let rec loop () = loop ()
    // 9: loop ()
    const content = [
      "module App.Main exposing (..)",
      "",
      "double : Int -> Int",
      "let double x = x + x",
      "",
      "double 21",
      '1 + "oops"',
      "loop : Unit -> Unit",
      "let rec loop () = loop ()",
      "loop ()",
      "",
    ].join("\n");
    fs.writeFileSync(mainFl, content);

    const mock = createMockVscode();
    const editor = mock.makeEditor(mainFl, content, 3);
    const repl = createReplClient(mock.vscode, () => process.env.FLICK_BIN, {
      env: process.env,
      preferStdio: true,
    });
    t.after(() => repl.dispose());

    // 1. Send top-level `let double`.
    editor.selection.active.line = 3;
    const letRes = await repl.sendPhrase(editor);
    assert.equal(letRes.ok, true);
    assert.match(mock.statusBars[0].text, /Flick REPL \[vm\]/);

    // 2. Send expression using `double` -> value + type inline and in output channel.
    editor.selection.active.line = 5;
    const exprRes = await repl.sendPhrase(editor);
    assert.equal(exprRes.ok, true);
    assert.equal(exprRes.display, "42 : Int");
    const decos = editor.decorations.get(repl.resultDecorationType);
    assert.ok(decos.some((d) => d.range.start.line === 5 && d.renderOptions.after.contentText === " => 42 : Int"));
    assert.ok(mock.channels[0].lines.some((l) => l.includes("=> 42 : Int")));

    // 3. Send type error on line 6 -> diagnostic mapped to exact 0-based line 6 (1-based line 7).
    editor.selection.active.line = 6;
    const errRes = await repl.sendPhrase(editor);
    assert.equal(errRes.ok, false);
    const diags = mock.diagnosticCollections[0].get(editor.document.uri);
    assert.ok(diags.length >= 1, "expected at least one REPL diagnostic");
    assert.equal(diags[0].range.start.line, 6);

    // 4. Define `loop ()`, run `loop ()`, observe busy status, and interrupt cleanly.
    editor.selection.active.line = 8;
    const defLoop = await repl.sendPhrase(editor);
    assert.equal(defLoop.ok, true);

    editor.selection.active.line = 9;
    const loopPromise = repl.sendPhrase(editor);
    // Wait briefly until the VM enters busy evaluation, then interrupt.
    await new Promise((resolve) => setTimeout(resolve, 100));
    assert.match(mock.statusBars[0].text, /busy/);
    await repl.interrupt(editor);
    const loopRes = await loopPromise;
    assert.equal(loopRes.ok, false);
    assert.equal(loopRes.interrupted, true);
    assert.match(mock.statusBars[0].text, /Flick REPL \[vm\]/);

    // 5. Restart clears stale diagnostics/decorations and restores top-level declarations!
    const restartRes = await repl.restart(editor);
    assert.equal(restartRes.ok, true);
    assert.equal(mock.diagnosticCollections[0].get(editor.document.uri).length, 0);
    assert.equal(editor.decorations.get(repl.resultDecorationType).length, 0);

    editor.selection.active.line = 5;
    const afterRestart = await repl.sendPhrase(editor);
    assert.equal(afterRestart.ok, true);
    assert.equal(afterRestart.display, "42 : Int");
  },
);
