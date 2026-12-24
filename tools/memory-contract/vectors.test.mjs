import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import test from "node:test";
import { marks, reads, vectors, wire, writes } from "./vectors.mjs";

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

test("the rounds of the marked loop leave the last write to each slot", () => {
  for (const [rounds, digits] of marks) {
    const slots = [0, 0, 0, 0];
    for (let round = rounds; round > 0; round--) slots[round % 4] = round;
    assert.equal(Number(slots.join("")), digits, `${rounds} rounds`);
  }
});

// The board made of software gives a program these blocks of the same readings.
test("the board scenarios count the readings as the table does", () => {
  const high = (from, length) =>
    Array.from({ length }, (_, i) => (73 * (from + i) + 19) % 256).filter(value => value >= 128).length;
  assert.equal(high(0, 64), vectors.find(([from, to]) => from === 0 && to === 64)[2]);
  const directory = join(import.meta.dirname, "../../vm/embedded-test/scenarios");
  let compared = 0;
  for (const file of readdirSync(directory)) {
    let given = [];
    for (const step of JSON.parse(readFileSync(join(directory, file), "utf8")).steps) {
      if (step.block !== undefined) given.push(high(step.block, 64));
      if (step.end === undefined) continue;
      const told = step.end.match(/\b(2[78]|3[67])\b/g) ?? [];
      // a late block reaches nobody, so each answer is one of the given ones, in order
      let at = 0;
      for (const count of told.map(Number)) {
        at = given.indexOf(count, at) + 1;
        assert.ok(at > 0, `${file}: ${step.end}, given ${given}`);
        compared++;
      }
      given = [];
    }
  }
  assert.ok(compared >= 10, `${compared} counts`);
});
