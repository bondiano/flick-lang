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
