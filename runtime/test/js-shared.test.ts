// `Js.Shared` between threads that run nothing but these operations.
import assert from "node:assert/strict";
import { once } from "node:events";
import { test } from "node:test";
import { Worker } from "node:worker_threads";
import {
  jsSharedAdopt,
  jsSharedCompareExchange,
  jsSharedFetchAdd,
  jsSharedLoad,
  jsSharedMake,
  jsSharedPost,
  jsSharedSize,
  jsSharedStore,
  jsSharedSwap,
} from "../src/core/js_shared.ts";

test("a cell does arithmetic as `Int` does", () => {
  const cells = jsSharedMake(2);
  assert.equal(jsSharedSize(cells), 2);
  jsSharedStore(cells, 1, 2147483647);
  assert.equal(jsSharedFetchAdd(cells, 1, 1), 2147483647);
  assert.equal(jsSharedLoad(cells, 1), -2147483648);
  assert.equal(jsSharedSwap(cells, 1, 5), -2147483648);
  assert.equal(jsSharedCompareExchange(cells, 1, 4, 9), 5);
  assert.equal(jsSharedCompareExchange(cells, 1, 5, 9), 5);
  assert.deepEqual([...cells], [0, 9]);
});

test("only shared memory is adopted, with the cells it has now", () => {
  const cells = jsSharedMake(3);
  jsSharedStore(jsSharedAdopt(cells), 2, 7);
  jsSharedStore(jsSharedAdopt(cells.buffer), 0, 8);
  assert.deepEqual([...cells], [8, 0, 7]);
  assert.equal(jsSharedSize(jsSharedAdopt(cells.subarray(1, 2))), 1);
  for (const other of [new ArrayBuffer(4), new Int32Array(1), new Uint8Array(cells.buffer), null, { buffer: cells.buffer }]) {
    assert.throws(() => jsSharedAdopt(other), /only a `SharedArrayBuffer`/);
  }
  assert.throws(() => jsSharedAdopt(new SharedArrayBuffer(6)), /6 bytes are no whole number of cells/);
  for (const count of [-1, 0.5, Number.NaN]) assert.throws(() => jsSharedMake(count), RangeError);
});

test("a host without shared memory says how to get it", () => {
  const memory = globalThis.SharedArrayBuffer;
  // @ts-expect-error -- as a browser does on a page that is not isolated
  delete globalThis.SharedArrayBuffer;
  try {
    assert.throws(() => jsSharedMake(1), /Cross-Origin-Opener-Policy/);
  } finally {
    globalThis.SharedArrayBuffer = memory;
  }
});

test("a message carries the memory and not a copy, and may find nobody", async () => {
  const cells = jsSharedMake(1);
  const worker = new Worker(
    `const { parentPort } = require("node:worker_threads");
     parentPort.once("message", (cells) => { Atomics.add(cells, 0, 41); parentPort.postMessage("done"); });`,
    { eval: true },
  );
  jsSharedPost(worker, cells);
  await once(worker, "message");
  assert.equal(jsSharedLoad(cells, 0), 41);
  await worker.terminate();
  // taken by the host, and received by nobody
  jsSharedPost(worker, cells);
  assert.throws(() => { jsSharedPost({}, cells); }, TypeError);
});
