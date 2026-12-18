import assert from "node:assert/strict";
import { test } from "node:test";

import { applyEdits, offset, parens, position, sectionEdits } from "./sections/expand.mjs";
import { leastOf, parseLsp } from "./sections/phases.mjs";
import { pivot } from "./sections/report.mjs";
import { command, manifest, nameOf, withProject } from "./sections/run.mjs";

test("positions and offsets are inverse, in UTF-16 units", () => {
  const text = "let a = 1\nlet é = (_1 + 1)\n";
  const at = text.indexOf("(");
  assert.deepEqual(position(text, at), { line: 1, character: 8 });
  assert.equal(offset(text, position(text, at)), at);
});

test("edits are made from the last, so earlier ranges stay valid", () => {
  const text = "f (_ + 1) (_ * 2)\n";
  const edit = (start, end, newText) => ({ range: { start: { line: 0, character: start }, end: { line: 0, character: end } }, newText });
  assert.equal(applyEdits(text, [edit(2, 9, "(fun x -> x + 1)"), edit(10, 17, "(fun x -> x * 2)")]), "f (fun x -> x + 1) (fun x -> x * 2)\n");
});

test("parens are listed from the last", () => {
  assert.deepEqual(parens("(a (b)) (c)"), [8, 3, 0]);
});

test("only the expansion of the section starting at the offset is taken", () => {
  const uri = "file:///a.fl";
  const text = "let f = (_1 + g (h _))\n";
  const at = text.indexOf("(");
  const action = (title, start, kind = "refactor.rewrite") => ({
    title,
    kind,
    edit: { changes: { [uri]: [{ range: { start: { line: 0, character: start }, end: { line: 0, character: 21 } }, newText: "(fun a -> a)" }] } },
  });
  const wanted = action("write `(_1 + g (h _))` as a function", at);
  assert.equal(sectionEdits([action("write `h _` as a function", at + 1), wanted], uri, text, at), wanted.edit.changes[uri]);
  // an enclosing section's action seen from an inner `(` is not this one's
  assert.equal(sectionEdits([wanted], uri, text, text.indexOf("(h")), null);
  assert.equal(sectionEdits([action("number the placeholders", at)], uri, text, at), null);
  assert.equal(sectionEdits(undefined, uri, text, at), null);
});

test("a generated project sets the lint only when asked", () => {
  assert.ok(manifest("/std", "off").includes('[lint]\nshort-functions = "off"'));
  assert.ok(!manifest("/std", null).includes("[lint]"));
  assert.ok(!manifest(null, null).includes("[dependencies]"));
  assert.ok(manifest("/s td", null).includes('std = { path = "/s td" }'));
  assert.equal(nameOf("tests/run/codegen/sections.fl"), "run-codegen-sections.fl");
});

test("a command carries its compiler's environment, and its project when it has one", () => {
  const c = { binary: "/b/flick", env: { XDG_CACHE_HOME: "/c" } };
  assert.deepEqual(command(c, ["check", "a.fl"]), ["env", "XDG_CACHE_HOME=/c", "/b/flick", "--color", "never", "check", "a.fl"]);
  assert.deepEqual(withProject({ project: "/p/flick.toml" }, ["check"]), ["--project", "/p/flick.toml", "check"]);
  assert.deepEqual(withProject({}, ["check"]), ["check"]);
});

const LSP_OUT = `initialize                   12 ms
first open                  840 ms
hover, 20 samples                p50    0.4 ms  p95    0.9 ms
hover after edit, 20 samples     p50   30.1 ms  p95   41.0 ms
completion after a dot, 20 samples p50   52.0 ms  p95   70.5 ms
RSS, MiB: peak 150.2
`;

test("lsp-bench output is read by label, and rounds keep the least latencies", () => {
  const a = parseLsp(LSP_OUT);
  assert.equal(a.firstOpenMs, 840);
  assert.deepEqual(a.hover, { p50: 0.4, p95: 0.9 });
  assert.deepEqual(a.hoverAfterEdit, { p50: 30.1, p95: 41 });
  assert.equal(a.interfaceEdit, null);
  const b = { ...a, firstOpenMs: 700, hover: { p50: 0.5, p95: 0.8 }, rssPeakMiB: 160 };
  const least = leastOf([a, b]);
  assert.equal(least.firstOpenMs, 700);
  assert.deepEqual(least.hover, { p50: 0.4, p95: 0.8 });
  assert.equal(least.interfaceEdit, null);
  assert.equal(least.rssPeakMiB, 160);
});

test("a pivot has a line per source, a column per configuration and their sum", () => {
  const rows = [
    { source: "tests/a/x.fl", config: "one", v: 1 },
    { source: "tests/a/x.fl", config: "two", v: 2 },
    { source: "tests/a/y.fl", config: "one", v: 3 },
    { source: "tests/a/y.fl", config: "two", v: 4 },
  ];
  assert.equal(
    pivot(rows, (r) => String(r.v), (r) => r.v),
    ["| Source | one | two |", "| --- | ---: | ---: |", "| a/x.fl | 1 | 2 |", "| a/y.fl | 3 | 4 |", "| **Sum** | **4.0** | **6.0** |"].join("\n"),
  );
});
