// One long-lived editor and a fresh server see the same full-text overlays.
import assert from "node:assert/strict";
import { once } from "node:events";
import { mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { connect } from "../../lsp-bench/client.mjs";
import { readRss } from "../rss.mjs";

const header = "module Bench.Main exposing (answer)\n";
const integer = "answer : Int\nlet answer = 7\n";
const string = 'answer : String\nlet answer = "seven"\n';
const snapshots = [
  ["cold", header + integer, "Int", []],
  ["comment", header + "// edit\n" + integer, "Int", []],
  ["signature", header + string, "String", []],
  ["error", header + 'answer : String\nlet answer = 7\n', null, ["FLICK-T003"]],
  ["repair", header + integer, "Int", []],
];

async function withServer(binary, root, work, deadline = 60_000) {
  const cache = mkdtempSync(path.join(root, "editor-cache-"));
  const client = connect(binary, { env: { ...process.env, XDG_CACHE_HOME: cache, FLICK_STORE: path.join(cache, "packages") } });
  const closed = once(client.server, "exit");
  const timeout = setTimeout(() => client.server.kill("SIGKILL"), deadline);
  try {
    async function session() {
      await client.request("initialize", { capabilities: {}, rootUri: pathToFileURL(root).href });
      client.send({ method: "initialized", params: {} });
      return work(client);
    }
    return await Promise.race([
      session(),
      closed.then(([code, signal]) => { throw new Error(`editor exited during replay: ${code ?? signal}`); }),
    ]);
  } finally {
    clearTimeout(timeout);
    client.server.kill();
    await closed;
  }
}

async function observe(client, uri, text, version) {
  const published = client.diagnostics(uri);
  const document = { uri, version };
  const started = performance.now();
  if (version === 1) {
    client.send({ method: "textDocument/didOpen", params: { textDocument: { ...document, languageId: "flick", text } } });
  } else {
    client.send({ method: "textDocument/didChange", params: { textDocument: document, contentChanges: [{ text }] } });
  }
  const diagnostics = (await published).params.diagnostics;
  const line = text.split("\n").findIndex((value) => value.startsWith("let answer"));
  const hover = await client.request("textDocument/hover", { textDocument: { uri }, position: { line, character: 6 } });
  assert.equal(hover.error, undefined);
  const wallMs = performance.now() - started;
  return { wallMs, observation: { diagnostics, hover: hover.result } };
}

export async function runEditorCase({ binary, root }) {
  const src = path.join(root, "src", "Bench");
  mkdirSync(src, { recursive: true });
  writeFileSync(path.join(root, "flick.toml"), 'schema-version = 1\n[project]\nkind = "lib"\nsource-dir = "src"\n[dependencies]\nstd = "0.3.0"\n');
  const file = path.join(src, "Main.fl");
  writeFileSync(file, snapshots[0][1]);
  const uri = pathToFileURL(file).href;
  return withServer(binary, root, async (live) => {
    const steps = [];
    for (const [index, [label, text, type, errors]] of snapshots.entries()) {
      const measured = await observe(live, uri, text, index + 1);
      const rss = readRss(live.server.pid);
      const clean = await withServer(binary, root, (fresh) => observe(fresh, uri, text, 1));
      assert.deepEqual(measured.observation, clean.observation, `fresh editor at ${label}`);
      const { diagnostics, hover } = measured.observation;
      assert.deepEqual(diagnostics.filter((d) => d.severity === 1).map((d) => d.code), errors, label);
      if (type !== null) assert.match(hover?.contents?.value ?? "", new RegExp(`\\b${type}\\b`), label);
      steps.push({
        label, wallMs: measured.wallMs, rssBytes: rss.current * 1024 ** 2,
        kernelPeakRssBytes: process.platform === "linux" ? rss.peak * 1024 ** 2 : null,
        observation: measured.observation, cleanMatch: true,
      });
    }
    return { name: "ide-edits", steps };
  }, (snapshots.length + 1) * 60_000);
}
