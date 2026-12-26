import assert from "node:assert/strict";
import { test } from "node:test";
import { JSDOM } from "jsdom";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { clearDraft, decodePackages, passStep, restoreSource, saveDraft, saveStep, shareSource, stepFiles } from "../src/playground/drafts.ts";
import { tar } from "../src/playground/tar.ts";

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

const step = (lesson: string, project: Record<string, unknown>): JSDOM => {
  const dom = page(lesson, "");
  const script = dom.window.document.createElement("script");
  script.id = "flick-lesson";
  script.type = "application/json";
  script.textContent = JSON.stringify({ project: { written: [], previous: "", ...project } });
  dom.window.document.body.append(script);
  return dom;
};
const texts = (kind: string): Record<string, string> => Object.fromEntries(stepFiles(kind).map((file) => [file.path, file.text]));

test("a step starts from the learner's passing code, and from the reference on request", () => {
  const first = step("till/01", { files: { "src/A.fl": "todo", "src/Main.fl": "given" }, edit: ["src/A.fl"], solution: { "src/A.fl": "answer", "src/Main.fl": "given" } });
  let stored: Array<[string, string]>;
  try {
    assert.deepEqual(stepFiles("draft").map((file) => [file.path, file.edit]), [["src/A.fl", true], ["src/Main.fl", false]]);
    assert.deepEqual(texts("solution"), { "src/A.fl": "answer", "src/Main.fl": "given" });
    const mine = stepFiles("start").map((file) => ({ ...file, text: file.edit ? "mine" : file.text }));
    saveStep(mine);
    passStep(mine);
    assert.deepEqual(texts("draft"), { "src/A.fl": "mine", "src/Main.fl": "given" });
    stored = Object.entries({ ...localStorage });
  } finally { first.window.close(); }

  const second = { files: { "src/A.fl": "answer", "src/B.fl": "new", "src/Main.fl": "revised" }, edit: ["src/B.fl"], written: ["src/A.fl"], previous: "till/01", solution: {} };
  let dom = step("till/02", second);
  try {
    for (const [key, value] of stored) localStorage.setItem(key, value);
    // A.fl is the learner's; Main.fl is not, so the text of this step stands
    assert.deepEqual(texts("draft"), { "src/A.fl": "mine", "src/B.fl": "new", "src/Main.fl": "revised" });
    assert.deepEqual(texts("start"), second.files);
    // the reference stays in place of the learner's code, in a file this step only shows as well
    saveStep(stepFiles("start"));
    assert.deepEqual(texts("draft"), second.files);
    localStorage.removeItem("flick.lesson.till.02.draft");
    saveStep(stepFiles("draft").map((file) => ({ ...file, text: `${file.text}!` })));
    stored = Object.entries({ ...localStorage });
  } finally { dom.window.close(); }

  // the course changes what the step gives: the draft of what the learner writes stays
  dom = step("till/02", { ...second, files: { ...second.files, "src/B.fl": "newer", "src/C.fl": "added" } });
  try {
    for (const [key, value] of stored) localStorage.setItem(key, value);
    assert.deepEqual(texts("draft"), { "src/A.fl": "mine!", "src/B.fl": "new!", "src/C.fl": "added", "src/Main.fl": "revised" });
    for (const broken of ["null", "[1]", "{", '{"src/B.fl":1}']) {
      localStorage.setItem("flick.lesson.till.02.draft", broken);
      assert.equal(texts("draft")["src/B.fl"], "newer");
    }
  } finally { dom.window.close(); }
});

test("the archive of a step unpacks to its files", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-step-"));
  try {
    const files = [{ path: "flick.toml", text: "" }, { path: "src/Main.fl", text: "Привет\n".repeat(200) }];
    writeFileSync(path.join(dir, "step.tar"), tar("till-01", files));
    execFileSync("tar", ["-xf", "step.tar"], { cwd: dir });
    for (const file of files) assert.equal(readFileSync(path.join(dir, "till-01", file.path), "utf8"), file.text);
  } finally { rmSync(dir, { recursive: true, force: true }); }
  assert.throws(() => tar("till-01", [{ path: "a".repeat(100), text: "" }]), /at most 100 bytes/);
});
