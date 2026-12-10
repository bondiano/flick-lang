import assert from "node:assert/strict";
import { test } from "node:test";
import { JSDOM } from "jsdom";
import { clearDraft, decodePackages, restoreSource, saveDraft, shareSource } from "../src/playground/drafts.ts";

const original = "main : Unit ->{Host.Console} Unit";
const key = "flick.lesson.tour.loops.draft";

const page = (lesson = "tour/loops", source = original, packages?: ReadonlyArray<string>, url = "https://example.com/tour/loops/"): JSDOM => {
  const dom = new JSDOM(
    `<div id="flick-playground" data-lesson="${lesson}"></div>` +
    `<script id="flick-playground-examples" type="application/json">${JSON.stringify([{ source, packages }])}</script>`,
    { url },
  );
  Object.assign(globalThis, { document: dom.window.document, localStorage: dom.window.localStorage, location: dom.window.location, history: dom.window.history });
  return dom;
};

test("a legacy lesson draft cannot replace updated lesson code", async () => {
  const dom = page();
  try {
    localStorage.setItem(key, "main : Unit ->{} Unit");
    assert.deepEqual(await restoreSource(), { source: "", status: "", packages: [] });
    assert.equal(localStorage.getItem(key), "main : Unit ->{} Unit", "do not delete the reader's old code");
  } finally { dom.window.close(); }
});

test("lesson drafts restore only against the same original, across locales", async () => {
  const dom = page();
  try {
    saveDraft("edited", ["std"]);
    const saved = localStorage.getItem(key);
    assert.deepEqual(await restoreSource(), { source: "edited", status: "", packages: ["std"] });
    document.getElementById("flick-playground")!.dataset.locale = "ru";
    assert.equal((await restoreSource()).source, "edited");
    document.getElementById("flick-playground-examples")!.textContent = JSON.stringify([{ source: "updated" }]);
    assert.deepEqual(await restoreSource(), { source: "", status: "", packages: [] });
    assert.equal(localStorage.getItem(key), saved);
    saveDraft("new edit", ["std"]);
    assert.equal((await restoreSource()).source, "new edit");
    clearDraft();
    assert.equal(localStorage.getItem(key), null);
  } finally { dom.window.close(); }
});

test("the gallery retains its existing plain-text drafts", async () => {
  const dom = page("");
  try {
    localStorage.setItem("flick.playground.draft.v1", "legacy gallery");
    assert.equal((await restoreSource()).source, "legacy gallery");
    saveDraft("gallery edit", ["std"]);
    assert.equal((await restoreSource()).source, "gallery edit");
    clearDraft();
    assert.equal((await restoreSource()).source, "");
  } finally { dom.window.close(); }
});

test("malformed lesson persistence does not replace the source", async () => {
  const dom = page();
  try {
    for (const value of ["null", "{}", '{"original":1,"source":"bad"}', '{"original":"' + original + '","source":1}']) {
      localStorage.setItem(key, value);
      assert.equal((await restoreSource()).source, "");
    }
  } finally { dom.window.close(); }
});

test("a draft keeps its packages; one from before the picker selects the page's", async () => {
  const dom = page("", "hello", ["std", "ui"]);
  try {
    localStorage.setItem("flick.playground.draft.v1", "legacy gallery");
    assert.deepEqual((await restoreSource()).packages, ["std", "ui"], "a legacy draft keeps the page's packages");
    saveDraft("with http", ["std", "http"]);
    assert.deepEqual(await restoreSource(), { source: "with http", status: "", packages: ["std", "http"] });
    saveDraft("none", []);
    assert.deepEqual((await restoreSource()).packages, [], "an empty selection is a selection");
    clearDraft();
    assert.equal(localStorage.getItem("flick.playground.draft.v1.packages"), null);
  } finally { dom.window.close(); }
});

test("a share link carries the packages; one from before the picker selects std", async () => {
  const dom = page("", "hello", ["std"], "https://example.com/play/");
  try {
    Object.defineProperty(globalThis, "navigator", { configurable: true, value: { clipboard: { writeText: async () => {} } } });
    assert.equal(await shareSource("import Http.Method", ["std", "http"]), "copied");
    const hash = new URLSearchParams(location.hash.slice(1));
    assert.equal(hash.get("packages"), "std,http");
    assert.deepEqual(await restoreSource(), { source: "import Http.Method", status: "shared", packages: ["std", "http"] });

    hash.delete("packages");
    history.replaceState(null, "", `#${hash.toString()}`);
    assert.deepEqual(await restoreSource(), { source: "import Http.Method", status: "shared", packages: ["std"] });
  } finally { dom.window.close(); }
});

test("a selection decodes names of packages only", () => {
  assert.deepEqual(decodePackages(null), ["std"]);
  assert.deepEqual(decodePackages(""), []);
  assert.deepEqual(decodePackages("std,http"), ["std", "http"]);
  assert.deepEqual(decodePackages("std,<script>,Http,ui"), ["std", "ui"]);
});
