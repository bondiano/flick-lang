// A failed check of an example, from the files that `flick spec` leaves to what
// the statechart panel gets, with the real compiler and language server.
//
//   FLICK_BIN=$PWD/target/debug/flick node --test editors/vscode/scripts/result-integration.test.mjs
//
// The browser plays the same answers to the page of the panel
// (`docs/e2e/statechart-result.spec.ts`), and has no compiler of its own.
// `UPDATE=1` writes them anew.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { readFile, stat } from "node:fs/promises";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { harness, uri } from "./statechart-harness.mjs";

const root = path.resolve(import.meta.dirname, "../../..");
const kept = path.join(root, "docs/e2e/fixtures/machine-result.json");
const flick = process.env.FLICK_BIN;

// a gate that opens and shuts for ever, and a letter that waits for it
const TURNS = `
spec Gate for Upload {
  adapter Turns.turns
  temporal "the letter goes" = eventually state.first
  fairness weak Flip
  fairness weak Send Turns.First
}
`;

/** The example with two more specs, and what their check leaves. */
const checked = (dir) => {
  cpSync(path.join(root, "examples/verified-upload"), dir, { recursive: true });
  const turns = readFileSync(path.join(root, "flick-core/tests/compiler/systems/Turns.fl"), "utf8");
  writeFileSync(path.join(dir, "src/Shop/Turns.fl"), turns.replaceAll("App.", "Shop."));
  const rules = path.join(dir, "src/Shop/Rules.fl");
  const text = readFileSync(rules, "utf8").replace("exposing (", "exposing (Gate, StarvedClient, ");
  // an answer is always written, and nobody has to bring it
  const [silent] = text.match(/^spec SilentStore [^]*?\n}\n/m);
  const starved = silent.replace("SilentStore", "StarvedClient").replace("weak Deliver", "weak Create");
  writeFileSync(rules, `${text.replace("import Shop.Upload", "import Shop.Turns as Turns\nimport Shop.Upload")}\n${starved}${TURNS}`);
  try {
    execFileSync(flick, ["spec", "verify", "--json"], { cwd: dir, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] });
  } catch (found) {
    assert.equal(found.status, 1);
    return found.stdout;
  }
  return assert.fail("the specs of the example hold");
};

const connected = async (dir) => {
  const client = realpathSync(path.join(root, "editors/vscode/node_modules/vscode-languageclient/package.json"));
  const rpc = createRequire(client)("vscode-jsonrpc/node");
  const server = spawn(flick, ["lsp", "--stdio"], { cwd: dir, stdio: ["pipe", "pipe", "ignore"] });
  const connection = rpc.createMessageConnection(new rpc.StreamMessageReader(server.stdout), new rpc.StreamMessageWriter(server.stdin));
  connection.onRequest(() => null);
  connection.listen();
  await connection.sendRequest("initialize", { processId: process.pid, rootUri: `file://${dir}`, capabilities: {} });
  await connection.sendNotification("initialized", {});
  return { connection, server };
};

test("a failed check opens at the broken condition, with what the machine does now", { skip: !flick }, async (t) => {
  const dir = realpathSync(mkdtempSync(path.join(tmpdir(), "flick-result-")));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const evidence = checked(dir);
  writeFileSync(path.join(dir, "evidence.json"), evidence);
  const { connection, server } = await connected(dir);
  t.after(() => {
    connection.dispose();
    server.kill();
  });

  const h = harness(undefined, {
    code2ProtocolConverter: { asTextDocumentIdentifier: (document) => ({ uri: document.uri.toString() }) },
    sendRequest: (method, params) => connection.sendRequest(method, params),
  });
  const { workspace } = h.vscode;
  workspace.fs = { stat: ({ path }) => stat(path), readFile: ({ path }) => readFile(path) };
  workspace.findFiles = async (glob) => [uri(path.join(dir, "src", glob.slice(3)))];
  workspace.openTextDocument = async (at) => {
    const text = readFileSync(at.path, "utf8");
    await connection.sendNotification("textDocument/didOpen", { textDocument: { uri: at.toString(), languageId: "flick", version: 1, text } });
    return { uri: at, languageId: "flick", version: 1, isClosed: false, getText: () => text };
  };
  await h.view.open(uri(path.join(dir, "evidence.json")));
  assert.deepEqual(h.told, []);
  assert.equal(h.panels[0].title, "Statechart: Upload.fl");
  h.events.message.fire({ about: "ready" });

  const until = async (about, count) => {
    while (h.about(about).length < count) await new Promise((resolve) => setTimeout(resolve, 20));
    return h.about(about)[count - 1];
  };
  const [text, answer, opened] = await Promise.all(["text", "answer", "opened"].map((about) => until(about, 1)));
  assert.equal(opened.text, evidence);
  const [{ module, name }] = JSON.parse(answer.reply).machines;

  // what the page asks for when the reader picks a result or a system
  const replies = [];
  const ask = async (at, system) => {
    const run = { module, name, choices: [], file: { text: evidence, at }, system: system && { module: "Shop.Client", name: system } };
    h.events.message.fire({ about: "simulate", number: replies.length + 1, source: text.text, run: JSON.stringify(run) });
    const { reply } = await until("ran", replies.length + 1);
    replies.push({ at, system, reply });
    return JSON.parse(reply).review;
  };
  const broken = await ask();
  const records = JSON.parse(evidence).records;
  const found = (title) => broken.titles.indexOf(title);
  assert.equal(broken.titles[broken.at], "SilentStore: resolution");
  assert.equal(broken.place.line, records[broken.at].at.line);
  const faulty = found("FaultyClient: one outstanding commit");
  const shown = await ask(faulty);
  assert.equal(shown.recorded.length, 6);
  assert.ok(shown.recorded.every((step) => !step.differs));
  // the one that looks at the attempt goes another way at the fourth step
  const right = await ask(faulty, "volatile");
  assert.equal(right.recorded.findIndex((step) => step.differs), 4);
  const starved = await ask(found("StarvedClient: resolution"));
  assert.deepEqual(starved.again, { is: "stays" }, "nobody brings the answer, and nothing else can happen");
  const gate = await ask(found("Gate: the letter goes"));
  assert.deepEqual(gate.again, { is: "from", step: 1 });
  assert.equal(gate.recorded.length, 3, "the start and both steps of the cycle");

  const now = `${JSON.stringify({ text, answer, opened, replies }, null, 1)}\n`.replaceAll(dir, "/shop");
  if (process.env.UPDATE) writeFileSync(kept, now);
  assert.equal(readFileSync(kept, "utf8"), now, "the browser plays other answers: run this with UPDATE=1");
});
