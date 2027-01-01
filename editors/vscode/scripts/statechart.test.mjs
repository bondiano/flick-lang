// The statechart panel: which file it follows, which answers it lets through,
// and what it does with a place that the page names.
//
//   node --test editors/vscode/scripts/statechart.test.mjs
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { createServer as createSocketServer } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

const require = createRequire(import.meta.url);
const { encodeFrame } = require("../repl-protocol.js");
const { createStatechartView } = require("../statechart-view.js");

const emitter = () => {
  const listeners = new Set();
  return {
    event: (listener) => {
      listeners.add(listener);
      return { dispose: () => listeners.delete(listener) };
    },
    fire: (value) => [...listeners].forEach((listener) => listener(value)),
    get size() {
      return listeners.size;
    },
  };
};

const uri = (path) => ({ scheme: "file", path, toString: () => `file://${path}` });

const file = (path, text, languageId = "flick") => ({
  document: { uri: uri(path), languageId, version: 1, isClosed: false, text, getText() { return this.text; } },
  selection: { active: { line: 2, character: 4 } },
  viewColumn: 1,
});

const harness = (editor) => {
  const events = Object.fromEntries(
    ["active", "selection", "changed", "diagnostics", "message", "disposed", "files"].map((name) => [name, emitter()]),
  );
  const posted = [];
  const requests = [];
  const shown = [];
  const told = [];
  const panels = [];
  const disk = new Map();
  let running = true;
  let diagnostics = [];
  const vscode = {
    ViewColumn: { One: 1, Beside: -2 },
    env: { language: "en" },
    Uri: { joinPath: (base, ...parts) => uri([base.path, ...parts].join("/")) },
    Range: class {
      constructor(...at) {
        this.at = at;
      }
    },
    CancellationTokenSource: class {
      token = { cancelled: false };
      cancel() {
        this.token.cancelled = true;
      }
      dispose() {}
    },
    languages: { getDiagnostics: () => diagnostics, onDidChangeDiagnostics: events.diagnostics.event },
    window: {
      activeTextEditor: editor,
      visibleTextEditors: [editor],
      onDidChangeActiveTextEditor: events.active.event,
      onDidChangeTextEditorSelection: events.selection.event,
      showInformationMessage: (text) => told.push(text),
      showTextDocument: async (document, options) => shown.push({ document, ...options }),
      createWebviewPanel: (id, title, where, options) => {
        const panel = {
          id, title, where, options,
          reveal() {},
          dispose: () => events.disposed.fire(),
          onDidDispose: events.disposed.event,
          webview: {
            cspSource: "vscode-resource:",
            asWebviewUri: (at) => at,
            postMessage: async (message) => posted.push(message),
            onDidReceiveMessage: events.message.event,
          },
        };
        panels.push(panel);
        return panel;
      },
    },
    workspace: {
      onDidChangeTextDocument: events.changed.event,
      openTextDocument: async (at) => disk.get(at.toString()),
      createFileSystemWatcher: () => ({
        onDidChange: events.files.event,
        onDidCreate: events.files.event,
        onDidDelete: events.files.event,
        dispose() {},
      }),
    },
  };
  const client = {
    code2ProtocolConverter: { asTextDocumentIdentifier: (document) => ({ uri: document.uri.toString() }) },
    sendRequest: (method, params, token) =>
      new Promise((resolve, reject) => requests.push({ method, params, token, resolve, reject })),
  };
  const errors = [];
  const view = createStatechartView(vscode, {
    getClient: () => (running ? client : undefined),
    logError: (text) => errors.push(text),
    extensionUri: uri("/extension"),
  });
  const about = (name) => posted.filter((message) => message.about === name);
  /** Waits until the panel has asked the server `count` times. */
  const asked = async (count) => {
    for (let turn = 0; requests.length < count && turn < 100; turn++) await sleep(10);
    assert.equal(requests.length, count);
    return requests[count - 1];
  };
  return { view, vscode, events, posted, about, asked, requests, shown, told, panels, errors, disk, stop: () => { running = false; }, setDiagnostics: (all) => { diagnostics = all; } };
};

test("the panel asks for the machines of its file and hands over the answer with the text it is about", async () => {
  const editor = file("/work/Order.fl", "machine Order {}");
  const h = harness(editor);
  h.view.show();
  assert.equal(h.panels[0].title, "Statechart: Order.fl");
  assert.equal(h.posted.length, 0, "the page is not there yet");
  h.events.message.fire({ about: "ready" });
  assert.deepEqual(h.posted.map((one) => one.about), ["text", "problems", "cursor"], "the page learns where the cursor is");
  assert.equal(h.about("text")[0].text, "machine Order {}");
  const request = await h.asked(1);
  assert.equal(request.method, "flick/machines");
  assert.deepEqual(request.params, { textDocument: { uri: "file:///work/Order.fl" } });
  request.resolve({ version: 1, errors: false, machines: [{ name: "Order" }] });
  await sleep(0);
  const [answer] = h.about("answer");
  assert.equal(answer.text, "machine Order {}");
  assert.deepEqual(JSON.parse(answer.reply).machines, [{ name: "Order" }]);
});

test("the page may load only the two files of the extension", () => {
  const h = harness(file("/work/Order.fl", ""));
  h.view.show();
  const { html } = h.panels[0].webview;
  assert.match(html, /default-src 'none'; script-src vscode-resource:; style-src vscode-resource:/);
  assert.match(html, /src="file:\/\/\/extension\/dist\/statechart\.js"/);
  assert.doesNotMatch(html, /unsafe-inline|https?:/);
  assert.equal(h.panels[0].options.localResourceRoots[0].path, "/extension/dist");
});

test("an answer about a text that has changed is dropped", async () => {
  const editor = file("/work/Order.fl", "one");
  const h = harness(editor);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const first = await h.asked(1);
  Object.assign(editor.document, { text: "two", version: 2 });
  h.events.changed.fire({ document: editor.document, contentChanges: [{}] });
  assert.equal(first.token.cancelled, true);
  first.resolve({ version: 1, errors: false, machines: [] });
  const second = await h.asked(2);
  second.resolve({ version: 1, errors: false, machines: [] });
  await sleep(0);
  assert.equal(h.about("answer").length, 0, "neither is about version 2");
  assert.deepEqual(h.about("text").map((one) => one.text), ["one", "two"]);
});

test("the panel follows the active Flick file and keeps it when the focus goes elsewhere", async () => {
  const first = file("/work/Order.fl", "order");
  const second = file("/work/Upload.fl", "upload");
  const h = harness(first);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  h.events.active.fire(undefined);
  h.events.active.fire(file("/work/notes.md", "", "markdown"));
  assert.equal(h.panels[0].title, "Statechart: Order.fl");
  h.vscode.window.visibleTextEditors = [first, second];
  h.events.active.fire(second);
  assert.equal(h.panels[0].title, "Statechart: Upload.fl");
  const files = h.about("text").map((one) => [one.file, one.text]);
  assert.deepEqual(files, [["file:///work/Order.fl", "order"], ["file:///work/Upload.fl", "upload"]]);
  // the cursor of the file that is not drawn is nothing to the page
  const before = h.about("cursor").length;
  h.events.selection.fire({ textEditor: first });
  assert.equal(h.about("cursor").length, before);
  h.events.selection.fire({ textEditor: second });
  assert.deepEqual(h.about("cursor").at(-1).at, { line: 2, character: 4 });
});

test("a picked item shows its place only in the text it was drawn from", async () => {
  const editor = file("/work/Order.fl", "text");
  const h = harness(editor);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const at = { start: { line: 3, character: 2 }, end: { line: 3, character: 9 } };
  h.events.message.fire({ about: "reveal", source: "an older text", ...at });
  h.events.message.fire({ about: "reveal", source: "text", ...at });
  await sleep(0);
  assert.equal(h.shown.length, 1);
  assert.equal(h.shown[0].document, editor.document);
  assert.equal(h.shown[0].preserveFocus, true);
  assert.deepEqual(h.shown[0].selection.at, [3, 2, 3, 9]);
});

test("a file whose tab is closed keeps its picture, and a picked item opens it again", async () => {
  const editor = file("/work/Order.fl", "text");
  const h = harness(editor);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  editor.document.isClosed = true;
  h.vscode.window.visibleTextEditors = [];
  h.events.files.fire(uri("/work/Other.fl"));
  assert.equal(h.about("text").length, 1);
  const at = { start: { line: 3, character: 2 }, end: { line: 3, character: 9 } };
  for (const text of ["text", "another text on the disk"]) {
    h.disk.set("file:///work/Order.fl", file("/work/Order.fl", text).document);
    h.events.message.fire({ about: "reveal", source: "text", ...at });
    await sleep(0);
  }
  assert.deepEqual(h.shown.map((one) => one.selection?.at), [[3, 2, 3, 9], undefined]);
});

test("another program may change a file, and a server that is not there is told", async () => {
  const h = harness(file("/work/Order.fl", "text"));
  h.view.show();
  h.events.message.fire({ about: "ready" });
  await h.asked(1);
  h.events.files.fire(uri("/work/Other.fl"));
  await h.asked(2);
  h.stop();
  h.view.connectionChanged();
  assert.match(h.about("failed").at(-1).why, /not running/);
});

test("problems of the file reach the page, and an old server is named", async () => {
  const editor = file("/work/Order.fl", "text");
  const h = harness(editor);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const range = { start: { line: 1, character: 0 }, end: { line: 1, character: 5 } };
  h.setDiagnostics([{ range, message: "no such state", code: "FLICK-P036" }]);
  h.events.diagnostics.fire({ uris: [uri("/work/Other.fl")] });
  assert.deepEqual(h.about("problems").at(-1).problems, []);
  h.events.diagnostics.fire({ uris: [editor.document.uri] });
  assert.deepEqual(h.about("problems").at(-1).problems, [{ ...range, message: "no such state" }]);
  (await h.asked(1)).reject(Object.assign(new Error("no such method"), { code: -32601 }));
  await sleep(0);
  assert.match(h.about("failed")[0].why, /older/);
  assert.deepEqual(h.errors, []);
});

test("closing the panel leaves nothing behind, and no file opens none", async () => {
  const h = harness(file("/work/Order.fl", "text"));
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const request = await h.asked(1);
  h.view.dispose();
  assert.equal(request.token.cancelled, true);
  for (const name of ["active", "selection", "changed", "diagnostics", "message", "files"]) assert.equal(h.events[name].size, 0, name);

  const empty = harness(undefined);
  empty.view.show();
  assert.equal(empty.panels.length, 0);
  assert.match(empty.told[0], /Open a Flick file/);
});

test("a run of a machine is asked for and answered under its number", async () => {
  const editor = file("/work/Order.fl", "text");
  const h = harness(editor);
  h.view.show();
  h.events.message.fire({ about: "ready" });
  (await h.asked(1)).resolve({ version: 1, errors: false, machines: [] });
  const led = { module: "Order", name: "Order", choices: [] };
  const simulate = (number, source = "text") =>
    h.events.message.fire({ about: "simulate", number, source, run: JSON.stringify(led) });

  simulate(1);
  const first = await h.asked(2);
  assert.equal(first.method, "flick/simulate");
  assert.deepEqual(first.params, { textDocument: { uri: "file:///work/Order.fl" }, run: led });
  simulate(2);
  assert.equal(first.token.cancelled, true, "a later run ends the one before");
  first.resolve({ version: 1, digest: "old" });
  (await h.asked(3)).resolve({ version: 1, digest: "new" });
  await sleep(0);
  assert.deepEqual(h.about("ran"), [{ about: "ran", number: 2, reply: '{"version":1,"digest":"new"}' }]);

  simulate(3, "an older text");
  simulate(4);
  (await h.asked(4)).reject(Object.assign(new Error("unknown method"), { code: -32601 }));
  await sleep(0);
  assert.deepEqual(h.about("stuck"), [
    { about: "stuck", number: 1, why: "another run was asked for" },
    { about: "stuck", number: 3, why: "the file has changed" },
    { about: "stuck", number: 4, why: "the Flick language server is older than this view" },
  ]);

  // whatever ends a run, the page that waits for it is told
  const last = () => h.about("stuck").at(-1);
  simulate(5);
  const older = await h.asked(5);
  older.resolve({ version: 0, digest: "of the text before" });
  await sleep(0);
  assert.deepEqual(last(), { about: "stuck", number: 5, why: "the file has changed" });
  simulate(6);
  const open = await h.asked(6);
  h.events.files.fire();
  assert.equal(open.token.cancelled, true);
  assert.deepEqual(last(), { about: "stuck", number: 6, why: "the file has changed" });
  editor.document.isClosed = true;
  simulate(7);
  assert.deepEqual(last(), { about: "stuck", number: 7, why: "the file is closed" });
  assert.equal(h.about("ran").length, 1);
});

test("the extension asks a running program for the page, and says why when there is no answer", async () => {
  const h = harness(file("/work/Order.fl", "machine Order {}"));
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const got = [];
  const server = createServer(async (request, response) => {
    let text = "";
    for await (const part of request) text += part;
    got.push([request.method, request.url, text]);
    if (request.url === "/away") response.writeHead(307, { location: "/machines" }).end();
    else if (request.url === "/long") response.end(" ".repeat(20_000_001));
    else response.writeHead(request.url === "/machines" ? 200 : 404).end('{"_tag":"Closed"}');
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  const at = (path) => `http://127.0.0.1:${port}${path}`;
  const ask = async (number, address) => {
    h.events.message.fire({ about: "ask", number, address, question: '{"key":"k"}' });
    for (let turn = 0; turn < 2000; turn++) {
      const [answer] = h.posted.filter((one) => (one.about === "fed" || one.about === "unfed") && one.number === number);
      if (answer) return answer;
      await sleep(10);
    }
    return assert.fail("no answer came");
  };
  try {
    assert.deepEqual(await ask(1, at("/machines")), { about: "fed", number: 1, reply: '{"_tag":"Closed"}' });
    assert.deepEqual(await ask(2, at("/other")), { about: "unfed", number: 2, why: "HTTP 404" });
    assert.equal((await ask(3, at("/away"))).about, "unfed", "a key goes nowhere else");
    assert.deepEqual(got, [["POST", "/machines", '{"key":"k"}'], ["POST", "/other", '{"key":"k"}'], ["POST", "/away", '{"key":"k"}']]);
    assert.deepEqual(await ask(5, at("/long")), { about: "unfed", number: 5, why: "the answer is larger than 20 MB" });
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
  assert.equal((await ask(4, at("/machines"))).about, "unfed", "nothing listens there now");
});

test("the page controls a program through the extension, which leaves it when the panel closes", async (t) => {
  const h = harness(file("/work/Order.fl", "machine Order {}"));
  h.view.show();
  h.events.message.fire({ about: "ready" });
  const connected = [];
  const server = createSocketServer((socket) => {
    connected.push(socket);
    socket.on("error", () => undefined);
    // the program refuses a second controller before it is asked anything
    if (connected.length === 2) socket.write(encodeFrame({ jsonrpc: "2.0", id: null, error: { code: -32001, message: "attach session already active" } }));
  });
  const dir = mkdtempSync(join(tmpdir(), "flick-panel-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const token = join(dir, "a.token");
  writeFileSync(token, "0a".repeat(32));
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  const drive = (number, asked) => h.events.message.fire({ about: "drive", number, asked });
  const lost = async (number) => {
    for (let turn = 0; turn < 500; turn++) {
      const [answer] = h.about("lost").filter((one) => one.number === number);
      if (answer) return answer.why;
      await sleep(10);
    }
    return assert.fail("no answer came");
  };
  const about = { what: "start", module: "Order", source: "", address: `127.0.0.1:${server.address().port}`, key: token };
  drive(1, { ...about, address: "" });
  assert.match(await lost(1), /flick run --attach/);
  drive(2, about);
  for (let turn = 0; connected.length < 1 && turn < 500; turn++) await sleep(10);
  // another start takes the place of the one before
  drive(3, about);
  assert.equal(await lost(3), "attach session already active");
  assert.equal(await lost(2), "REPL connection closed");
  drive(4, about);
  for (let turn = 0; connected.length < 3 && turn < 500; turn++) await sleep(10);
  const gone = new Promise((resolve) => connected[2].once("close", resolve).resume());
  h.panels[0].dispose();
  await gone;
});
