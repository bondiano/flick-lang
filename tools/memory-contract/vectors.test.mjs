import assert from "node:assert/strict";
import test from "node:test";
import { reads, vectors, wire, writes } from "./vectors.mjs";

test("the wire table covers a complete mixed-endian DataView and invalid padding", () => {
  const view = new DataView(new ArrayBuffer(16));
  view.setUint8(0, 171);
  view.setUint16(2, 4660, true);
  view.setUint32(4, 2147483903, false);
  view.setUint16(10, 65535, false);
  view.setUint32(12, 305419896, true);
  const seen = new Set();
  for (const [i, padding, result] of wire) {
    if (padding === 0 && i < view.byteLength) seen.add(i);
    const expected = padding !== 0 ? -2 : i >= view.byteLength ? -3 : view.getUint8(i);
    assert.equal(result, expected, `byte ${i}, padding ${padding}`);
  }
  assert.equal(seen.size, view.byteLength);
});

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

test("the bounded reader distinguishes capacity, initialization and window length", () => {
  const full = [19, 92, 165];
  const view = full.slice(1);
  for (const [capacity, index, result] of reads) {
    const expected = capacity < 0 ? -1
      : capacity < full.length ? -2
      : index < 0 || index >= capacity ? -3
      : (full[index] ?? 0) * 1000 + (view[index] ?? 0);
    assert.equal(result, expected, `capacity ${capacity}, index ${index}`);
  }
});

test("writes can replace or append but cannot leave holes", () => {
  for (const [index, value, result] of writes) {
    const slots = [7, 7];
    const accepted = index >= 0 && index <= slots.length && index < 4;
    if (accepted) slots[index] = value;
    const snapshot = Number(slots.join("").padEnd(3, "0"));
    assert.equal(result, accepted ? snapshot : -snapshot, `index ${index}`);
  }
});
