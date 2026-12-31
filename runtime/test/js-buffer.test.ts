// What a host gets of the bytes of a program: a whole buffer in place, or a copy.
import assert from "node:assert/strict";
import { test } from "node:test";

import { ArenaBuffer, PlacedArena } from "../src/core/Arena.ts";
import { bufferPoolMake } from "../src/core/BufferPool.ts";
import { bytesFromHost, bytesToHost, bytesToList } from "../src/core/bytes.ts";
import { type Loan, lentBytes } from "../src/core/host_loan.ts";
import {
  jsBufferAdopt,
  jsBufferCopy,
  jsBufferCopyFrom,
  jsBufferCopyRange,
  jsBufferCopyTo,
  jsBufferLend,
  jsBufferMake,
  jsBufferOfBytes,
  jsBufferToBytes,
  jsBufferTransfer,
} from "../src/core/js_buffer.ts";
import { hostBytes } from "../src/rt/host_bytes.ts";
import { foreignEffect } from "../src/rt/effects.ts";
import { usage } from "../src/usage.ts";
import { root } from "./rt-support.ts";

const u8 = 8;
const writer = (block: unknown, offset: number, length: number): Loan => ({ _0: { block, offset, length } });
const range = (cells: unknown, offset: number, length: number): Loan => ({ _0: { cells: { _0: cells }, offset, length } });
const filled = (...bytes: ReadonlyArray<number>): ArrayBuffer => Uint8Array.from(bytes).buffer;
const bytesIn = (buffer: ArrayBuffer): Array<number> => [...new Uint8Array(buffer)];
/** What `run` adds to the counters of the runtime. */
const counted = (run: () => unknown): { blocks: number; copies: number } => {
  const { blocks, copies } = usage;
  run();
  return { blocks: usage.blocks - blocks, copies: usage.copies - copies };
};

test("a loan of a whole buffer is its memory, and copies nothing", () => {
  const buffer = jsBufferMake(4);
  const seen = counted(() => jsBufferLend(buffer, (slot) => {
    const written = lentBytes(writer(slot, 0, 4));
    assert.equal(written.buffer, buffer);
    written.fill(7);
    assert.equal(lentBytes(range(slot, 0, 4)).buffer, buffer);
  }));
  assert.deepEqual(seen, { blocks: 0, copies: 0 });
  assert.deepEqual(bytesIn(buffer), [7, 7, 7, 7]);
});

test("nothing is lent that would let the host reach more", () => {
  const slot = new ArenaBuffer(new Uint8Array(filled(1, 2, 3, 4)), 0, 4);
  const more = /the range is \d of the \d+ bytes of its buffer/;
  assert.throws(() => lentBytes(range(slot, 0, 3)), more);
  assert.throws(() => lentBytes(range(slot, 1, 3)), more);
  assert.throws(() => lentBytes(range([1, 2, 3, 4], 0, 4)), /the bytes of a `Buffer\.Local` are in an ordinary array/);
  // one slot of a pool, or an arena's only buffer: the records of the slots are in the block too
  const pool = bufferPoolMake(new PlacedArena(new ArrayBuffer(64)), u8, [8, 2], 5);
  assert.equal(pool._tag, "Some");
  const lease = pool.value.acquire({});
  assert.equal(lease._tag, "Some");
  assert.throws(() => lentBytes(writer(lease.value, 0, 8)), more);
});

test("no bytes are an array of its own", () => {
  const slot = new ArenaBuffer(new Uint8Array(filled(1, 2)), 0, 2);
  const none = lentBytes(range(slot, 1, 0), range(slot, 0, 0));
  assert.deepEqual([none.length, none.buffer.byteLength], [0, 0]);
});

test("a writer shares no byte with another loan of the call", () => {
  const slot = new ArenaBuffer(new Uint8Array(filled(1, 2)), 0, 2);
  const other = new ArenaBuffer(new Uint8Array(filled(1, 2)), 0, 2);
  assert.throws(() => lentBytes(writer(slot, 0, 2), range(slot, 0, 2)), /a writer shares elements/);
  assert.equal(lentBytes(writer(slot, 0, 2), range(other, 0, 2)).length, 2);
});

test("a host that detaches a loan is told on, at the next use and at the end", () => {
  const buffer = jsBufferMake(2);
  const moved = /the host moved the memory of a `Js\.Buffer`/;
  assert.throws(() => jsBufferLend(buffer, (slot) => {
    buffer.transfer();
    assert.throws(() => lentBytes(range(slot, 0, 2)), moved);
  }), moved);
});

test("a copy between a buffer and a slot changes nothing when it does not fit", () => {
  const items = Uint8Array.from([9, 1, 2, 3, 4, 9]);
  const slot = new ArenaBuffer(items, 1, 4);
  const buffer = jsBufferMake(2);
  for (const start of [-1, 3, 0.5, Number.NaN]) {
    assert.equal(jsBufferCopyFrom(buffer, slot, start), false);
    assert.equal(jsBufferCopyTo(buffer, slot, start), false);
  }
  assert.deepEqual([bytesIn(buffer), [...items]], [[0, 0], [9, 1, 2, 3, 4, 9]]);
  assert.deepEqual(counted(() => jsBufferCopyFrom(buffer, slot, 2)), { blocks: 0, copies: 1 });
  items.fill(0, 1, 5);
  assert.deepEqual(bytesIn(buffer), [3, 4]);
  assert.equal(jsBufferCopyTo(buffer, slot, 0), true);
  assert.deepEqual([...items], [9, 3, 4, 0, 0, 9]);
  assert.equal(jsBufferCopyTo(jsBufferMake(0), slot, 4), true);
});

test("the copies are independent of what they are of", () => {
  const long = Uint8Array.from({ length: 64 }, (_, i) => i);
  for (const cells of [[1, 2, 3], long, new ArenaBuffer(long, 0, 64)]) {
    const copy = jsBufferCopyRange(range(cells, 1, 2));
    const before = bytesToList(copy);
    if (Array.isArray(cells)) cells.fill(0);
    else long.fill(0);
    assert.deepEqual(bytesToList(copy), before);
    long.set([0, 1, 2]);
  }
  const buffer = filled(1, 2);
  const [clone, bytes] = [jsBufferCopy(buffer), jsBufferToBytes(buffer)];
  new Uint8Array(buffer).fill(9);
  assert.deepEqual([bytesIn(clone), bytesToList(bytes), bytesIn(jsBufferOfBytes(bytes))], [[1, 2], [1, 2], [1, 2]]);
});

test("a buffer has a whole size", () => {
  for (const size of [-1, 1.5, Number.NaN]) assert.throws(() => jsBufferMake(size), RangeError);
});

test("adopting leaves the host nothing, and a refusal leaves it everything", () => {
  const view = Uint8Array.from([1, 2, 3]);
  assert.deepEqual(bytesIn(jsBufferAdopt(view)), [1, 2, 3]);
  assert.equal(view.length, 0);
  const resizable = new ArrayBuffer(2, { maxByteLength: 8 });
  assert.equal(jsBufferAdopt(resizable).resizable, false);
  const whole = filled(1, 2, 3);
  const { buffer: pool } = Buffer.from("abc");
  for (const refused of [new Uint8Array(whole, 1), new DataView(whole, 0, 2), pool, new SharedArrayBuffer(1), null, [1]]) {
    assert.throws(() => jsBufferAdopt(refused), TypeError);
  }
  assert.deepEqual([bytesIn(whole), pool.detached], [[1, 2, 3], false]);
  assert.throws(() => jsBufferAdopt(view), /detached already/);
});

test("a refused message gives the owner back, and a taken one does not", () => {
  const buffer = filled(1, 2);
  const failure = new Error("no room");
  const refused = jsBufferTransfer({ postMessage() { throw failure; } }, buffer);
  assert.deepEqual(refused, [failure, buffer]);
  assert.equal(refused?.[1], buffer);
  let got: ArrayBuffer | undefined;
  const port = { postMessage: (message: ArrayBuffer) => { got = message.transfer(); } };
  assert.deepEqual(counted(() => assert.equal(jsBufferTransfer(port, buffer), null)), { blocks: 0, copies: 0 });
  assert.deepEqual([buffer.detached, bytesIn(got ?? new ArrayBuffer(0))], [true, [1, 2]]);
  // a host that fails with the memory in hand leaves no owner to give back
  const greedy = { postMessage(message: ArrayBuffer) { message.transfer(); throw failure; } };
  assert.throws(() => jsBufferTransfer(greedy, filled(1)), failure);
});

test("bytes inside other data are copied by the plan of their type", () => {
  const bytes = bytesFromHost(Uint8Array.from([1, 2]));
  const plan = ["record", { a: ["list", 1], b: ["tuple", [0, ["option", 1]]], c: ["result", 1, 0] }] as const;
  const data = { a: [bytes], b: [1, { _tag: "Some", value: bytes }], c: { _tag: "Failure", failure: bytes }, d: bytes };
  const out = hostBytes(plan, true, data);
  const host = bytesToHost(bytes);
  assert.deepEqual(out, {
    a: [host], b: [1, { _tag: "Some", value: host }], c: { _tag: "Failure", failure: host }, d: bytes,
  });
  assert.deepEqual(hostBytes(plan, false, out), data);
});

test("a callback takes and gives bytes the other way", async () => {
  const later = ["function", [0, 1], 1, true] as const;
  const seen: Array<unknown> = [];
  const callback = (n: number) => (bytes: Parameters<typeof bytesToList>[0]) => {
    seen.push(n, bytesToList(bytes));
    return bytes;
  };
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the plan of a function gives one
  const host = hostBytes(later, true, callback) as (n: number) => (bytes: Uint8Array) => unknown;
  const exit = await root(() => host(1)(Uint8Array.from([5])));
  assert.deepEqual([seen, exit.value], [[1, [5]], Uint8Array.from([5])]);
});

test("bytes that are gone are a failure the mapping sees", async () => {
  const detached = Uint8Array.from([1]);
  detached.buffer.transfer();
  const exit = await root(() => foreignEffect(() => detached, (error) => String(error), bytesFromHost));
  assert.match(JSON.stringify(exit.cause), /the bytes of the host are gone/);
});
