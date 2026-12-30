import assert from "node:assert/strict";
import { test } from "node:test";

import { localArrayFromList, localArrayMake, localArrayToList } from "../src/core/local_array.ts";

test("a long array of numbers takes the bytes of its type, a short one stays ordinary", () => {
  const long = localArrayMake(1000, 200, Uint8Array);
  assert.ok(long instanceof Uint8Array);
  assert.equal(long.byteLength, 1000);
  assert.ok(localArrayMake(40, 1, Int32Array) instanceof Int32Array);
  assert.ok(Array.isArray(localArrayMake(39, 1, Int32Array)));
  assert.ok(Array.isArray(localArrayMake(1000, 200)));
  assert.deepEqual(localArrayMake(0, 1, Uint8Array), []);
});

test("an array made from a list and a list made from it are copies", () => {
  const source = Array.from({ length: 40 }, (_, i) => i * 1000 - 20_000);
  for (const layout of [undefined, Int32Array]) {
    const slots = localArrayFromList(source, layout);
    slots[0] = 7;
    const list = localArrayToList(slots);
    slots[1] = 8;
    assert.ok(Array.isArray(list), "a list is always an ordinary array");
    assert.deepEqual(list, [7, ...source.slice(1)]);
    assert.equal(source[0], -20_000);
  }
});

test("a single keeps its rounding, NaN and the sign of zero", () => {
  const slots = localArrayMake(40, Math.fround(0.1), Float32Array);
  slots[1] = -0;
  slots[2] = Number.NaN;
  assert.deepEqual(localArrayToList(slots).slice(0, 4), [Math.fround(0.1), -0, Number.NaN, Math.fround(0.1)]);
});
