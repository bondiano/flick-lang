import assert from "node:assert/strict";
import { test } from "node:test";

import { diagnostics } from "../src/playground/diagnostics.ts";

const error = { code: "FLICK-T003", severity: "error", message: "mismatch", at: "1:1", from: 0, to: 5 };

test("related locations use the editor's UTF-16 offsets and never link to another module", () => {
  const source = 'first\n🌙 "x"';
  const [diagnostic] = diagnostics(source, [{
    ...error,
    related: [
      { path: "Main.fl", from: 9, to: 12, message: "returned here" },
      { path: "List.fl", message: "defined here" },
      { path: "Other.fl", from: 0, to: 1, message: "another file" },
      { path: "Main.fl", from: 1, to: 13, message: "out of bounds" },
    ],
  }]);
  assert.deepEqual(diagnostic?.related, [
    { at: "2:4", start: 9, end: 12, message: "returned here" },
    { at: "List.fl", start: -1, end: -1, message: "defined here" },
    { at: "Other.fl", start: -1, end: -1, message: "another file" },
    { at: "Main.fl", start: -1, end: -1, message: "out of bounds" },
  ]);
});

test("a compiler event without notes still carries only locally applicable fixes", () => {
  const [diagnostic] = diagnostics("first", [{
    ...error,
    fixes: [
      { message: "rename", edits: [{ from: 0, to: 5, replacement: "next" }] },
      { message: "off-file", edits: [{ replacement: "other" }] },
    ],
  }]);
  assert.deepEqual(diagnostic?.related, []);
  assert.deepEqual(diagnostic?.fixes, [{ message: "rename", edits: [{ start: 0, end: 5, insert: "next" }] }]);
});

test("advice stays readable and only complete, source-changing fixes become actions", () => {
  const rename = { from: 0, to: 5, replacement: "next" };
  const [diagnostic] = diagnostics("first", [{
    ...error,
    fixes: [
      { message: "match on `Some value`", edits: [] },
      { message: "no change", edits: [{ ...rename, replacement: "first" }] },
      { message: "missing end", edits: [{ from: 1, replacement: "!" }] },
      { message: "partly off-file", edits: [rename, { replacement: "other" }] },
      { message: "out of bounds", edits: [{ ...rename, to: 6 }] },
      { message: "backwards", edits: [{ ...rename, from: 4, to: 1 }] },
      { message: "rename", edits: [rename] },
      { message: "append", edits: [{ from: 5, to: 5, replacement: "!" }] },
    ],
  }]);
  assert.deepEqual(diagnostic?.hints, ["match on `Some value`"]);
  assert.deepEqual(diagnostic?.fixes, [
    { message: "rename", edits: [{ start: 0, end: 5, insert: "next" }] },
    { message: "append", edits: [{ start: 5, end: 5, insert: "!" }] },
  ]);
});

test("a problem in another module of a project names its file", () => {
  const [other, builtin] = diagnostics("module Main exposing ()", [
    { code: "FLICK-T003", severity: "error", message: "mismatch", path: "packages/project/src/Price.fl" },
    { code: "FLICK-T003", severity: "error", message: "mismatch", path: "packages/std/src/List.fl" },
  ]);
  assert.deepEqual([other?.at, other?.start], ["src/Price.fl", -1]);
  assert.equal(builtin?.at, "");
});

test("a diagnostic of no file, as a backend that did not load gives it, has no place", () => {
  const [backend] = diagnostics("module Main exposing (main)\n", [
    { code: "FLICK-P013", severity: "error", message: "SHA-256 mismatch", path: null },
  ]);
  assert.deepEqual([backend?.code, backend?.at, backend?.start], ["FLICK-P013", "", -1]);
});
