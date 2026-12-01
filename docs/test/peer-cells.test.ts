import assert from "node:assert/strict";
import { test } from "node:test";

import { isWireCell, recentCells, type LocalCell } from "../src/repl/peer-cells.ts";

test("shared history preserves a complete 64 KiB phrase and omits oversized local phrases", () => {
  const prefix = 'let x = "';
  const room = 64 * 1024 - prefix.length - 1;
  const content = "é".repeat(Math.floor(room / 2)) + "x".repeat(room % 2);
  const source = prefix + content + '"';
  const tooLarge = prefix + content + 'é"';
  const output = { tag: "value", formatted: "a".repeat(18_000), stdout: "", stderr: "" } as LocalCell["output"];
  const cells = ["17", tooLarge, source].map((input, i) => ({ id: i + 1, input, backend: "vm", output }));

  const recent = recentCells(cells);
  assert.deepEqual(recent.map(cell => cell.id), [1, 3]);
  const entry = recent[1]!;
  assert.equal(Buffer.byteLength(entry.input), 65_536);
  assert.equal(entry.input, source);
  assert.ok(entry.text.length < output.formatted.length);
  assert.ok(isWireCell(entry));
  assert.equal(isWireCell({ ...entry, input: tooLarge }), false);
});
