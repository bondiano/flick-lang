// What the command that opens a result of `flick spec` shows beside it.
//
//   node --test editors/vscode/scripts/open-result.test.mjs
import assert from "node:assert/strict";
import { test } from "node:test";

import { file, harness } from "./statechart-harness.mjs";

/** A workspace with these files, and a result of `flick spec` with these records. */
const work = (files, records) => {
  const h = harness(undefined);
  const put = (path, text, languageId) => {
    const { document } = file(path, text, languageId);
    h.disk.set(document.uri.toString(), document);
    return document;
  };
  for (const path of files) put(path, path);
  return { ...h, put, result: put("/work/shop/tla/evidence.json", JSON.stringify({ records }), "json") };
};

const record = (kind, module = "Shop.Upload") => ({ evidence: { kind }, claim: { machine: { module } } });

test("a result opens beside the machine of its first broken condition", async () => {
  const h = work(
    ["/work/other/src/Shop/Upload.fl", "/work/shop/src/Shop/Upload.fl", "/work/src/Shop/Upload.fl"],
    [record("finite-graph", "Shop.Order"), record("lasso"), record("counterexample", "Shop.Order")],
  );
  h.vscode.window.activeTextEditor = { document: h.result };
  await h.view.open();
  assert.deepEqual(h.told, []);
  assert.equal(h.panels[0].title, "Statechart: Upload.fl");
  assert.equal(h.shown[0].document.uri.path, "/work/shop/src/Shop/Upload.fl", "the project of the result is the nearest");
  assert.equal(h.posted.length, 0, "the page is not there yet");
  h.events.message.fire({ about: "ready" });
  assert.deepEqual(h.posted.map((one) => one.about), ["text", "problems", "opened"]);
  assert.equal(h.about("opened")[0].text, h.result.text);
  // the page is there now
  await h.view.open(h.result.uri);
  assert.equal(h.about("opened").length, 2);
  assert.equal(h.panels.length, 1);
});

test("a recorded run opens beside its machine", async () => {
  const h = work(["/work/shop/src/Shop/Upload.fl"], []);
  const run = h.put("/records/run.trace", '{"format":"flick-machine-trace","version":1,"machine":{"name":"Shop.Upload","digest":"1"}}\n{"_tag":"End"}\n');
  await h.view.open(run.uri);
  assert.equal(h.shown[0].document.uri.path, "/work/shop/src/Shop/Upload.fl");
});

test("a file that cannot be opened says why", async () => {
  const h = work(["/work/shop/src/Shop/Upload.fl"], [record("lasso", "Gone")]);
  await h.view.open(h.result.uri);
  const other = h.put("/work/shop/package.json", '{"name":"shop"}');
  await h.view.open(other.uri);
  const large = h.put("/work/shop/large.json", "{}");
  large.size = 20_000_001;
  await h.view.open(large.uri);
  await h.view.open(h.vscode.Uri.joinPath(h.result.uri, "../none.json"));
  assert.deepEqual(h.told, [
    "evidence.json is about a machine of Gone, which is not in this workspace.",
    "package.json is no result of flick spec.",
    "large.json is larger than 20 MB.",
    "The result cannot be opened: no /work/shop/tla/none.json",
  ]);
  assert.equal(h.panels.length, 0);
  // nobody picked a file
  await h.view.open();
  assert.equal(h.told.length, 4);
});
