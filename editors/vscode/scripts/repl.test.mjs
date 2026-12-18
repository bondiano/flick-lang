// Unit tests for the VS Code Flick REPL client (`#1024`).
//
//   node --test editors/vscode/scripts/repl.test.mjs

import assert from "node:assert/strict";
import fs from "node:fs";
import net from "node:net";
import os from "node:os";
import path from "node:path";
import { createRequire } from "node:module";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { createMockVscode } from "./mock-vscode.mjs";

const require = createRequire(import.meta.url);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const manifest = JSON.parse(fs.readFileSync(path.join(root, "package.json"), "utf8"));

const {
  encodeFrame,
  FrameDecoder,
  findProjectRoot,
  projectKey,
  defaultSocketPath,
  defaultDiscoveryPath,
  ReplConnection,
} = require(path.join(root, "repl-protocol.js"));
const { extractTopLevelPhrases, phraseAtLine } = require(path.join(root, "repl-phrase.js"));
const { createReplClient } = require(path.join(root, "repl-client.js"));

test("manifest contributes REPL commands and shift+enter keybinding", () => {
  const commands = manifest.contributes?.commands ?? [];
  for (const [id, title] of [
    ["flick.repl.start", "Start REPL"],
    ["flick.repl.sendPhrase", "Send Phrase"],
    ["flick.repl.sendSelection", "Send Selection"],
    ["flick.repl.sendFile", "Send File"],
    ["flick.repl.interrupt", "Interrupt"],
    ["flick.repl.restart", "Restart"],
  ]) {
    const found = commands.find((c) => c.command === id);
    assert.ok(found, `missing command ${id}`);
    assert.equal(found.title, title);
    assert.equal(found.category, "Flick");
  }

  const bindings = manifest.contributes?.keybindings ?? [];
  const sendKey = bindings.find((b) => b.command === "flick.repl.sendPhrase");
  assert.ok(sendKey, "missing shift+enter keybinding for flick.repl.sendPhrase");
  assert.equal(sendKey.key, "shift+enter");
  assert.equal(sendKey.when, "editorTextFocus && editorLangId == flick");

  const ignoreText = fs.readFileSync(path.join(root, ".vscodeignore"), "utf8");
  for (const src of ["repl-protocol.js", "repl-phrase.js", "repl-client.js"]) {
    assert.match(ignoreText, new RegExp(`^${src.replace(".", "\\.")}$`, "m"));
  }
});

test("Content-Length framing handles chunk splits, multi-frame buffers, and multi-byte UTF-8", () => {
  const decoder = new FrameDecoder();
  const msg1 = { jsonrpc: "2.0", id: 1, result: { display: '"π𝄞 привет" : String' } };
  const msg2 = { jsonrpc: "2.0", method: "state", params: { status: "idle", backend: "vm" } };

  const combined = Buffer.concat([encodeFrame(msg1), encodeFrame(msg2)]);
  // Feed byte-by-byte to stress header and multi-byte UTF-8 boundary handling.
  const received = [];
  for (let i = 0; i < combined.length; i++) {
    received.push(...decoder.push(combined.subarray(i, i + 1)));
  }
  assert.deepEqual(received, [msg1, msg2]);
});

test("a column-zero provide body belongs to its head, a subsequent record stands alone", () => {
  for (const comma of ["", ","]) {
    const phrase = `let go () = provide\n  a,\n  S ({ op = f })${comma}\n{ run () }`;
    const expected = [phrase, "{ x = 1 }", "Layer.provide", "{ y = 2 }"];
    assert.deepEqual(extractTopLevelPhrases(expected.join("\n")).map((p) => p.text), expected);
  }
});

test("phrase extractor handles docs, attributes, signatures, multiline bodies, comments, strings, and UTF-16 ranges", () => {
  const source = [
    "module App.Demo exposing (",
    "  double",
    ")",
    "",
    "// standalone comment",
    "/// Doubles a number.",
    "@inline",
    "double : Int -> Int",
    "let double x =",
    "  let inner = x + x",
    "",
    "  inner",
    "",
    'let greet = "π𝄞"',
    "double 21",
    '/* outer /* nested */ let fake = 0 */',
    "module L = List",
  ].join("\n");

  const phrases = extractTopLevelPhrases(source);
  assert.equal(phrases.length, 4);

  assert.equal(phrases[0].startLine, 5);
  assert.equal(phrases[0].endLine, 11);
  assert.match(phrases[0].text, /^\/\/\/ Doubles a number\.\n@inline\ndouble : Int -> Int/);
  assert.match(phrases[0].text, /  inner$/);

  // `let greet = "π𝄞"` has UTF-16 length 16 (`𝄞` is 2 UTF-16 code units).
  assert.equal(phrases[1].text, 'let greet = "π𝄞"');
  assert.equal(phrases[1].range.start.line, 13);
  assert.equal(phrases[1].range.end.character, 'let greet = "π𝄞"'.length);

  assert.equal(phrases[2].text, "double 21");
  assert.equal(phrases[3].text, "module L = List");

  // Module header returns null.
  assert.equal(phraseAtLine(source, 0), null);
  assert.equal(phraseAtLine(source, 2), null);
  // Blank line inside indented body returns the enclosing declaration.
  assert.equal(phraseAtLine(source, 10)?.startLine, 5);
  // Doc comment / signature lines resolve to the full declaration.
  assert.equal(phraseAtLine(source, 5)?.endLine, 11);
  assert.equal(phraseAtLine(source, 7)?.endLine, 11);
  // Bare expression resolves cleanly.
  assert.equal(phraseAtLine(source, 14)?.text, "double 21");
});

test("ReplConnection discovers TCP bearer token endpoint and authenticates", async (t) => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-tcp-"));
  t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(tmpDir, "flick.toml"), 'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n');

  const expectedToken = "deadbeef".repeat(8);
  let authed = false;
  const server = net.createServer((socket) => {
    const decoder = new FrameDecoder();
    socket.on("data", (chunk) => {
      for (const req of decoder.push(chunk)) {
        if (req.method === "auth") {
          assert.equal(req.params.token, expectedToken);
          authed = true;
          socket.write(encodeFrame({ jsonrpc: "2.0", id: req.id, result: { authenticated: true } }));
        } else if (req.method === "describe") {
          assert.equal(authed, true, "must authenticate before describe");
          socket.write(encodeFrame({ jsonrpc: "2.0", id: req.id, result: { backend: "vm", protocol: "flick-repl/0.1" } }));
        }
      }
    });
  });

  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  const { port } = server.address();

  const cacheDir = path.join(tmpDir, "cache");
  const rootDir = findProjectRoot(tmpDir);
  const discPath = defaultDiscoveryPath(rootDir, { XDG_CACHE_HOME: cacheDir });
  fs.mkdirSync(path.dirname(discPath), { recursive: true });
  fs.writeFileSync(
    discPath,
    JSON.stringify({ protocol: "flick-repl/0.1", transport: "tcp", addr: `127.0.0.1:${port}`, token: expectedToken }),
  );
  assert.equal(projectKey(rootDir).length, 16);
  assert.ok(defaultSocketPath(rootDir, { XDG_CACHE_HOME: cacheDir }).endsWith(`.sock`));

  const conn = new ReplConnection({
    projectRoot: rootDir,
    env: { XDG_CACHE_HOME: cacheDir },
  });
  await conn.connect();
  assert.equal(conn.transportKind, "tcp");
  const desc = await conn.request("describe", {});
  assert.equal(desc.backend, "vm");
  await conn.close();
});

test(
  "ReplConnection discovers Unix domain socket endpoint when present",
  { skip: process.platform === "win32" },
  async (t) => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-unix-"));
    t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
    fs.writeFileSync(path.join(tmpDir, "flick.toml"), 'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n');

    const cacheDir = path.join(tmpDir, "cache");
    const rootDir = findProjectRoot(tmpDir);
    const sockPath = defaultSocketPath(rootDir, { XDG_CACHE_HOME: cacheDir });
    fs.mkdirSync(path.dirname(sockPath), { recursive: true });

    const server = net.createServer((socket) => {
      const decoder = new FrameDecoder();
      socket.on("data", (chunk) => {
        for (const req of decoder.push(chunk)) {
          if (req.method === "describe") {
            socket.write(encodeFrame({ jsonrpc: "2.0", id: req.id, result: { backend: "vm", protocol: "flick-repl/0.1" } }));
          }
        }
      });
    });

    await new Promise((resolve) => server.listen(sockPath, resolve));
    t.after(() => server.close());

    const conn = new ReplConnection({
      projectRoot: rootDir,
      env: { XDG_CACHE_HOME: cacheDir },
    });
    await conn.connect();
    assert.equal(conn.transportKind, "unix");
    const desc = await conn.request("describe", {});
    assert.equal(desc.backend, "vm");
    await conn.close();
  },
);

test("repl-client updates status bar, inline decorations, diagnostics, and clears stale state on edit/success/restart", async (t) => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-unit-"));
  t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(tmpDir, "flick.toml"), 'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n');
  const mainFl = path.join(tmpDir, "Main.fl");
  const content = "module App.Main exposing (..)\n\nlet x = 20\nx + 22\n1 + \"bad\"\n";
  fs.writeFileSync(mainFl, content);

  const mock = createMockVscode();
  const editor = mock.makeEditor(mainFl, content, 3);

  const notifications = new Set();
  const requests = [];
  const fakeConn = {
    connected: false,
    transportKind: "unix",
    onNotification(fn) {
      notifications.add(fn);
      return { dispose: () => notifications.delete(fn) };
    },
    onClose() {
      return { dispose() {} };
    },
    onStderr() {
      return { dispose() {} };
    },
    async connect() {
      this.connected = true;
    },
    async request(method, params) {
      requests.push({ method, params });
      if (method === "describe") {
        return { protocol: "flick-repl/0.1", backend: "vm" };
      }
      if (method === "eval") {
        for (const fn of notifications) fn({ method: "state", params: { status: "busy", backend: "vm" } });
        if (params.text.includes('"bad"')) {
          const diags = [
            {
              code: "FLICK-T001",
              severity: "error",
              message: "expected Int, found String",
              file: params.file,
              line: 5,
              column: 5,
              range: { start: { line: 4, character: 4 }, end: { line: 4, character: 9 } },
            },
          ];
          for (const fn of notifications) fn({ method: "diagnostics", params: { file: params.file, diagnostics: diags } });
          for (const fn of notifications) fn({ method: "state", params: { status: "idle", backend: "vm" } });
          return { ok: false, diagnostics: diags };
        }
        for (const fn of notifications) fn({ method: "result", params: { ok: true, display: "42 : Int" } });
        for (const fn of notifications) fn({ method: "state", params: { status: "idle", backend: "vm" } });
        return { ok: true, display: "42 : Int" };
      }
      if (method === "interrupt") {
        return { interrupted: true };
      }
      if (method === "restart") {
        for (const fn of notifications) fn({ method: "state", params: { status: "restarted", backend: "vm", lostBindings: [] } });
        return { ok: true, backend: "vm", lostBindings: [] };
      }
      return {};
    },
    interrupt() {
      return this.request("interrupt", {});
    },
    async close() {
      this.connected = false;
    },
  };

  const repl = createReplClient(mock.vscode, () => "flick", { createConnection: () => fakeConn });
  t.after(() => repl.dispose());

  // 1. Send expression at line 3 -> inline decoration ` => 42 : Int` & status bar `[vm]`.
  await repl.sendPhrase(editor);
  assert.match(mock.statusBars[0].text, /Flick REPL \[vm\]/);
  const decos = editor.decorations.get(repl.resultDecorationType);
  assert.equal(decos.length, 1);
  assert.equal(decos[0].range.start.line, 3);
  assert.equal(decos[0].renderOptions.after.contentText, " => 42 : Int");
  assert.ok(mock.channels[0].lines.some((l) => l.includes("=> 42 : Int")));

  // 2. Editing the document clears stale inline decorations.
  mock.fireDocChange(editor.document);
  assert.equal(editor.decorations.get(repl.resultDecorationType).length, 0);

  // 3. Sending type error on line 4 publishes diagnostic at exact 0-based line 4.
  editor.selection.active.line = 4;
  await repl.sendPhrase(editor);
  const diags = mock.diagnosticCollections[0].get(editor.document.uri);
  assert.equal(diags.length, 1);
  assert.equal(diags[0].range.start.line, 4);
  assert.equal(diags[0].range.start.character, 4);
  assert.equal(diags[0].code, "FLICK-T001");

  // 4. Re-evaluating line 4 with valid code (`ok: true`) clears stale diagnostic for line 4!
  editor.document.setText("module App.Main exposing (..)\n\nlet x = 20\nx + 22\n1 + 2\n");
  await repl.sendPhrase(editor);
  assert.equal(mock.diagnosticCollections[0].get(editor.document.uri).length, 0);

  // 5. Interrupt and restart work cleanly and clear decorations.
  await repl.interrupt(editor);
  assert.ok(requests.some((r) => r.method === "interrupt"));
  await repl.restart(editor);
  assert.equal(editor.decorations.get(repl.resultDecorationType).length, 0);
});

test("repl-client guards against RangeError when document lines are deleted mid-flight", async (t) => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-del-"));
  t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(tmpDir, "flick.toml"), '[project]\nname = "demo"\n');
  const mainFl = path.join(tmpDir, "Main.fl");
  const content = "let a = 1\nlet b = 2\nlet c = 3\nlet d = 4\na + b + c + d\n";
  fs.writeFileSync(mainFl, content);

  const mock = createMockVscode();
  const editor = mock.makeEditor(mainFl, content, 4);

  const pendingEvals = [];
  const fakeConn = {
    connected: false,
    transportKind: "stdio",
    onNotification() { return { dispose() {} }; },
    onClose() { return { dispose() {} }; },
    onStderr() { return { dispose() {} }; },
    async connect() { this.connected = true; },
    request(method, params) {
      if (method === "describe") {
        return Promise.resolve({ protocol: "flick-repl/0.1", backend: "vm" });
      }
      if (method === "eval" || method === "evalBuffer") {
        return new Promise((resolve, reject) => {
          pendingEvals.push({ method, params, resolve, reject });
        });
      }
      return Promise.resolve({});
    },
    interrupt() { return Promise.resolve({}); },
    async close() { this.connected = false; },
  };

  const repl = createReplClient(mock.vscode, () => "flick", { createConnection: () => fakeConn });
  t.after(() => repl.dispose());

  // 1. Delete lines while evalRange (`sendPhrase`) is in flight so endLine (4) >= lineCount (1).
  const evalPromise = repl.sendPhrase(editor);
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(pendingEvals.length, 1);

  editor.document.setText("let a = 1");
  assert.equal(editor.document.lineCount, 1);
  mock.fireDocChange(editor.document);

  pendingEvals[0].resolve({ ok: true, display: "10 : Int" });
  const res = await evalPromise;
  assert.equal(res.ok, true);
  assert.equal(res.display, "10 : Int");
  assert.equal((editor.decorations.get(repl.resultDecorationType) ?? []).length, 0);

  // 2. Empty document (`lineCount === 0`) also returns cleanly without calling `lineAt`.
  const emptyDocEditor = {
    document: {
      uri: mock.vscode.Uri.file(path.join(tmpDir, "Empty.fl")),
      lineCount: 0,
      getText: () => "1 + 1",
      lineAt() {
        throw new RangeError("Illegal value for line: 0");
      },
    },
    selection: { isEmpty: true, active: { line: 0, character: 0 }, start: { line: 0, character: 0 }, end: { line: 0, character: 0 } },
    decorations: new Map(),
    setDecorations(type, items) { this.decorations.set(type, items); },
  };
  const emptyPromise = repl.sendPhrase(emptyDocEditor);
  await new Promise((resolve) => setImmediate(resolve));
  pendingEvals[1].resolve({ ok: true, display: "2 : Int" });
  const emptyRes = await emptyPromise;
  assert.equal(emptyRes.ok, true);
  assert.equal((emptyDocEditor.decorations.get(repl.resultDecorationType) ?? []).length, 0);

  // 3. `sendFile` (`evalBuffer`) skips out-of-range result spans after mid-flight truncation.
  editor.document.setText("let a = 1\nlet b = 2\na + b\n");
  const filePromise = repl.sendFile(editor);
  await new Promise((resolve) => setImmediate(resolve));
  editor.document.setText("let a = 1");
  mock.fireDocChange(editor.document);
  pendingEvals[2].resolve({
    ok: true,
    results: [
      { ok: true, display: "1 : Int", span: { range: { start: { line: 0, character: 0 }, end: { line: 0, character: 9 } } } },
      { ok: true, display: "3 : Int", span: { range: { start: { line: 2, character: 0 }, end: { line: 2, character: 5 } } } },
    ],
  });
  const fileRes = await filePromise;
  assert.equal(fileRes.ok, true);
  const fileDecos = editor.decorations.get(repl.resultDecorationType) ?? [];
  assert.equal(fileDecos.length, 1);
  assert.equal(fileDecos[0].range.start.line, 0);
});

test("repl-client keeps session.busy and status bar busy across overlapping evalRange calls until all settle", async (t) => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-busy-"));
  t.after(() => fs.rmSync(tmpDir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(tmpDir, "flick.toml"), '[project]\nname = "demo"\n');
  const mainFl = path.join(tmpDir, "Main.fl");
  const content = "let slow = 1 + 2\nlet fast = 3 + 4\n";
  fs.writeFileSync(mainFl, content);

  const mock = createMockVscode();
  const editor = mock.makeEditor(mainFl, content, 0);

  const notifications = new Set();
  const closeListeners = new Set();
  const pendingEvals = [];
  const fakeConn = {
    connected: false,
    transportKind: "stdio",
    onNotification(fn) {
      notifications.add(fn);
      return { dispose: () => notifications.delete(fn) };
    },
    onClose(fn) {
      closeListeners.add(fn);
      return { dispose: () => closeListeners.delete(fn) };
    },
    onStderr() { return { dispose() {} }; },
    async connect() { this.connected = true; },
    request(method, params) {
      if (method === "describe") {
        return Promise.resolve({ protocol: "flick-repl/0.1", backend: "vm" });
      }
      if (method === "eval") {
        for (const fn of notifications) fn({ method: "state", params: { status: "busy", backend: "vm" } });
        return new Promise((resolve, reject) => {
          pendingEvals.push({ params, resolve, reject });
        });
      }
      return Promise.resolve({});
    },
    interrupt() { return Promise.resolve({}); },
    async close() {
      this.connected = false;
      for (const fn of [...closeListeners]) fn(null);
    },
  };

  const repl = createReplClient(mock.vscode, () => "flick", { createConnection: () => fakeConn });
  t.after(() => repl.dispose());

  // Establish the session once, then overlap two evalRange calls.
  await repl.start();
  const rootDir = findProjectRoot(tmpDir);
  const session = repl._sessions.get(rootDir);
  assert.ok(session);
  assert.equal(session.busy, false);

  editor.selection.active.line = 0;
  const slowEval = repl.sendPhrase(editor);
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(pendingEvals.length, 1);
  assert.equal(session.inFlight, 1);
  assert.equal(session.busy, true);
  assert.match(mock.statusBars[0].text, /busy/);

  editor.selection.active.line = 1;
  const fastEval = repl.sendPhrase(editor);
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(pendingEvals.length, 2);
  assert.equal(session.inFlight, 2);
  assert.equal(session.busy, true);
  assert.match(mock.statusBars[0].text, /busy/);

  // Complete the second (fast) eval BEFORE the first (slow) eval, including an idle state notification.
  for (const fn of notifications) fn({ method: "state", params: { status: "idle", backend: "vm" } });
  pendingEvals[1].resolve({ ok: true, display: "7 : Int" });
  const fastRes = await fastEval;
  assert.equal(fastRes.ok, true);
  assert.equal(session.inFlight, 1);
  assert.equal(session.busy, true, "session.busy must remain true while the first eval is still in flight");
  assert.match(mock.statusBars[0].text, /busy/, "status bar must remain busy while the first eval is still in flight");

  // Complete the first (slow) eval -> now transitions cleanly to idle.
  for (const fn of notifications) fn({ method: "state", params: { status: "idle", backend: "vm" } });
  pendingEvals[0].resolve({ ok: true, display: "3 : Int" });
  const slowRes = await slowEval;
  assert.equal(slowRes.ok, true);
  assert.equal(session.inFlight, 0);
  assert.equal(session.busy, false);
  assert.match(mock.statusBars[0].text, /Flick REPL \[vm\]$/);

  // Verify a disconnect during an in-flight eval resets busy and keeps the disconnected status bar.
  editor.selection.active.line = 0;
  const dropEval = repl.sendPhrase(editor);
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(session.inFlight, 1);
  assert.equal(session.busy, true);
  await fakeConn.close();
  pendingEvals[2].reject(new Error("REPL connection closed"));
  await assert.rejects(() => dropEval, /REPL connection closed/);
  assert.equal(session.inFlight, 0);
  assert.equal(session.busy, false);
  assert.equal(mock.statusBars[0].text, "$(terminal) Flick REPL");
});
