// What the tests of the statechart panel have in the place of VS Code.
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { posix } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";

const require = createRequire(import.meta.url);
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

export const uri = (path) => ({ scheme: "file", path, toString: () => `file://${path}` });

export const file = (path, text, languageId = "flick") => ({
  document: { uri: uri(path), languageId, version: 1, isClosed: false, text, getText() { return this.text; } },
  selection: { active: { line: 2, character: 4 } },
  viewColumn: 1,
});

/** The panel in an editor; `server` answers its questions, else the test does. */
export const harness = (editor, server) => {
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
    Uri: { joinPath: (base, ...parts) => uri(posix.join(base.path, ...parts)) },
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
      visibleTextEditors: editor ? [editor] : [],
      onDidChangeActiveTextEditor: events.active.event,
      onDidChangeTextEditorSelection: events.selection.event,
      showInformationMessage: (text) => told.push(text),
      showErrorMessage: (text) => told.push(text),
      showOpenDialog: async () => undefined,
      showTextDocument: async (document, options) => {
        shown.push({ document, ...options });
        // an editor that takes the focus is the active one
        const active = { document, selection: { active: { line: 0, character: 0 } } };
        if (!options.preserveFocus) vscode.window.activeTextEditor = active;
      },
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
      findFiles: async (glob) => [...disk.values()].map((one) => one.uri).filter((one) => one.path.endsWith(glob.slice(2))),
      fs: {
        stat: async (at) => {
          const found = disk.get(at.toString());
          if (!found) throw new Error(`no ${at.path}`);
          return { size: found.size ?? found.text.length };
        },
        readFile: async (at) => new TextEncoder().encode(disk.get(at.toString()).text),
      },
      createFileSystemWatcher: () => ({
        onDidChange: events.files.event,
        onDidCreate: events.files.event,
        onDidDelete: events.files.event,
        dispose() {},
      }),
    },
  };
  const client = server ?? {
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
