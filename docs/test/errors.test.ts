import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { strict as assert } from "node:assert";
import { test } from "node:test";
import {
  areaInventoryProblems,
  diagnosticAreaProblems,
  expectedPages,
  expectedPublicExplanations,
  problems,
  writePublicExplanations,
} from "../scripts/errors.mjs";

test("every registered compiler error has current English and Russian pages", () => {
  assert.ok(expectedPages().size > 400);
  assert.deepEqual(problems(), []);
});

test("diagnostic areas match Area::ALL and both localized indexes", () => {
  assert.deepEqual(diagnosticAreaProblems(), []);
});

const paired = {
  compiler: ["Syntax", "Resolve"],
  areas: ["Syntax", "Resolve"],
  areaRu: ["Синтаксис", "Имена и модули"],
  headingsEn: ["Syntax", "Resolve"],
  headingsRu: ["Синтаксис", "Имена и модули"],
  codedAreas: new Set(["Syntax", "Resolve"]),
};

test("a missing, duplicate or unknown diagnostic area fails the index contract", () => {
  const missing = areaInventoryProblems({
    ...paired,
    areas: ["Syntax"],
    areaRu: ["Синтаксис"],
    headingsEn: ["Syntax"],
    headingsRu: ["Синтаксис"],
  });
  assert.ok(missing.includes("missing diagnostic area Resolve"), missing.join("\n"));

  const duplicate = areaInventoryProblems({
    ...paired,
    areas: ["Syntax", "Syntax"],
    areaRu: ["Синтаксис", "Синтаксис"],
    headingsEn: ["Syntax", "Syntax"],
    headingsRu: ["Синтаксис", "Синтаксис"],
  });
  assert.ok(duplicate.includes("duplicate diagnostic area Syntax"), duplicate.join("\n"));

  const unknown = areaInventoryProblems({
    ...paired,
    areas: ["Syntax", "Resolve", "Plugin"],
    areaRu: ["Синтаксис", "Имена и модули", "Плагин"],
    headingsEn: ["Syntax", "Resolve", "Plugin"],
    headingsRu: ["Синтаксис", "Имена и модули", "Плагин"],
    codedAreas: new Set(["Syntax", "Resolve", "Plugin"]),
  });
  assert.ok(unknown.includes("unknown diagnostic area Plugin"), unknown.join("\n"));
});

test("an area with no codes is omitted from both indexes", () => {
  const omitted = areaInventoryProblems({
    ...paired,
    headingsEn: ["Syntax"],
    headingsRu: ["Синтаксис"],
    codedAreas: new Set(["Syntax"]),
  });
  assert.deepEqual(omitted, []);

  const shown = areaInventoryProblems({
    ...paired,
    codedAreas: new Set(["Syntax"]),
  });
  assert.ok(shown.some((problem) => problem.startsWith("English index headings")), shown.join("\n"));
  assert.ok(shown.some((problem) => problem.startsWith("Russian index headings")), shown.join("\n"));
});

test("writePublicExplanations writes all registered explain files and prunes stale ones", () => {
  const expected = expectedPublicExplanations();
  assert.ok(expected.has("E002.md"));
  assert.ok(expected.has("E021.md"));
  const dir = mkdtempSync(path.join(tmpdir(), "flick-explain-test-"));
  try {
    writeFileSync(path.join(dir, "STALE.md"), "old");
    const count = writePublicExplanations(dir);
    assert.equal(count, expected.size);
    assert.equal(readFileSync(path.join(dir, "E021.md"), "utf8"), expected.get("E021.md"));
    for (const code of ["S020", "T039"]) {
      const text = readFileSync(path.join(dir, `${code}.md`), "utf8");
      assert.ok(text.includes("```flick fail " + code), code);
    }
    assert.throws(() => readFileSync(path.join(dir, "STALE.md"), "utf8"));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
