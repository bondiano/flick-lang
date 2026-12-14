import assert from "node:assert/strict";
import test from "node:test";
import { vectors } from "./vectors.mjs";

test("the sensor vector matches the independent range oracle", () => {
  const bytes = Uint8Array.from({ length: 64 }, (_, i) => 73 * i + 19);
  assert.equal(bytes[5], 128);
  assert.equal(bytes.at(-1), 10);
  for (const [from, to, result] of vectors) {
    const valid = 0 <= from && from <= to && to <= bytes.length;
    const count = valid ? bytes.slice(from, to).filter(value => value >= 128).length : -1;
    assert.equal(count, result, `[${from}, ${to})`);
  }
});
