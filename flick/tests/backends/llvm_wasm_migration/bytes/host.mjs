// The host of a core module: what it reads in place, and when it may not.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { bytesOf, instantiate } from "./dist/program.mjs";

const expected = (count) => Uint8Array.from({ length: count }, (_, i) => i % 251);
const total = (bytes) => bytes.reduce((sum, byte) => sum + byte, 0);
const module = await WebAssembly.compile(await readFile(new URL("./dist/module.wasm", import.meta.url)));
// what a value takes beside its bytes
const HEAD = 32;

/** One instance, and what its host does when the guest calls it. */
const start = async () => {
  let bytes;
  const release = (at) => bytes.borrow(at, () => 0);
  const host = { see: release, given: () => 0, keep: release };
  const guest = await instantiate(module, {
    "wit:host": {
      see: (at, depth) => host.see(at, depth),
      given: (count) => host.given(count),
      keep: (at) => host.keep(at),
    },
  });
  bytes = bytesOf(guest);
  const call = (name, ...args) => guest[`Bounds.${name}`](...args);
  const live = () => [guest.flick_heap_live_objects(), guest.flick_heap_live_bytes()];
  return { host, guest, call, live, bytes };
};
const over = /released or given, or the call that lent them is over/;

const checks = {
  async "a result is read in place until it is released"() {
    const { guest, call, live, bytes } = await start();
    const view = bytes.own(call("filled", 1000));
    assert.equal(view.memory, guest.memory);
    assert.equal(view.bytes.buffer, guest.memory.buffer);
    assert.equal(view.bytes.byteOffset, view.offset);
    assert.deepEqual(view.bytes, expected(1000));
    // one value with the bytes, and no second one for the host
    assert.deepEqual(live(), [1, 1000 + HEAD]);
    view.release();
    assert.deepEqual(live(), [0, 0]);
    for (const read of [() => view.bytes, () => view.offset, () => view.length, () => view.release()]) {
      assert.throws(read, over);
    }
    // the second release did not take a reference of another value
    assert.deepEqual(live(), [0, 0]);
  },

  async "a short slice of a large value holds only its own bytes"() {
    const { guest, call, live, bytes } = await start();
    const mark = guest.flick_arena_mark();
    const slice = bytes.own(call("short", 65536));
    assert.deepEqual([...slice.bytes], [1, 2, 3]);
    assert.deepEqual(live(), [1, 3 + HEAD]);
    slice.release();
    assert.deepEqual(live(), [0, 0]);
    // and no canonical buffer was made for it
    assert.equal(guest.flick_arena_mark(), mark);
  },

  async "two views of one value end one at a time"() {
    const { host, call, live, bytes } = await start();
    const mine = bytes.copy(expected(8));
    // the module gives back the value that it was lent
    host.given = () => bytes.lend(mine);
    const same = bytes.own(call("relay", 8));
    assert.equal(same.offset, mine.offset);
    assert.deepEqual(live(), [1, 8 + HEAD]);
    mine.release();
    assert.throws(() => mine.bytes, over);
    assert.deepEqual(same.bytes, expected(8));
    same.release();
    assert.deepEqual(live(), [0, 0]);
  },

  async "an array of memory that grew is empty, and the view gives another"() {
    const { guest, call, bytes } = await start();
    const view = bytes.own(call("filled", 100));
    const before = view.bytes;
    assert.equal(view.bytes, before);
    guest.memory.grow(1);
    assert.equal(before.length, 0);
    assert.deepEqual(view.bytes, expected(100));
    view.release();
  },

  async "an argument is lent for one call, through nested calls and growth"() {
    const { host, guest, call, live, bytes } = await start();
    const kept = [];
    let grew = 0;
    host.see = (at, depth) => bytes.borrow(at, (view) => {
      kept.push(view);
      const first = view.bytes;
      const before = guest.memory.buffer;
      // the guest calls this host again, and needs more memory
      if (depth > 0) {
        const inner = bytes.own(call("filled", 200000));
        assert.equal(call("shown", bytes.give(inner), depth - 1), 2 * total(expected(200000)));
      }
      if (guest.memory.buffer !== before) {
        grew += 1;
        assert.equal(first.length, 0);
      }
      assert.throws(() => view.release(), /end with the call that lent them/);
      assert.throws(() => bytes.give(view), /end with the call that lent them/);
      return total(view.bytes);
    });
    const outer = bytes.own(call("filled", 300));
    assert.equal(call("shown", bytes.lend(outer), 2), 2 * total(expected(300)));
    assert.ok(grew > 0);
    assert.equal(kept.length, 3);
    for (const view of kept) assert.throws(() => view.bytes, over);
    // a loan that a promise outlives is over as well
    const later = bytes.borrow(bytes.lend(outer), async (view) => { await null; return view.bytes; });
    await assert.rejects(later, over);
    assert.deepEqual(outer.bytes, expected(300));
    outer.release();
    assert.deepEqual(live(), [0, 0]);
  },

  async "an argument that the host keeps is the host's until it releases it"() {
    const { host, call, live, bytes } = await start();
    const kept = [];
    host.keep = (at) => kept.push(bytes.own(at));
    assert.equal(call("sent", 65536), 1 + 6);
    assert.equal(call("sent", 65536), 2 + 6);
    assert.deepEqual(live(), [2, 2 * (3 + HEAD)]);
    for (const view of kept) {
      assert.deepEqual([...view.bytes], [1, 2, 3]);
      view.release();
    }
    assert.deepEqual(live(), [0, 0]);
  },

  async "bytes of the host are copied once, and the guest may own them"() {
    const { host, call, live, bytes } = await start();
    const source = Uint8Array.of(0, 5, 6, 7, 0).subarray(1, 4);
    const mine = bytes.copy(source);
    source.fill(9);
    assert.equal(call("sum", bytes.lend(mine)), 18);
    assert.deepEqual([...mine.bytes], [5, 6, 7]);
    // `set` would take nothing, or other numbers, from these
    for (const other of [new ArrayBuffer(4), new DataView(new ArrayBuffer(4)), new Blob(["abc"]), "123", [1, 2, 300], new Uint16Array([1, 300]), {}, null, undefined]) {
      assert.throws(() => bytes.copy(other), /^TypeError: `copy` takes a `Uint8Array` or a view/);
    }
    bytes.copy(Buffer.from([1])).release();
    assert.equal(call("sum", bytes.give(mine)), 18);
    assert.throws(() => mine.bytes, over);
    assert.throws(() => bytes.give(mine), over);
    assert.deepEqual(live(), [0, 0]);
    host.given = (count) => bytes.give(bytes.copy(expected(count)));
    assert.equal(call("taken", 1000), total(expected(1000)));
    assert.deepEqual(live(), [0, 0]);
    // a source in the same memory, which grows to hold the copy
    const large = bytes.own(call("filled", 60000));
    const copies = Array.from({ length: 20 }, () => bytes.copy(large));
    for (const copy of copies) {
      assert.notEqual(copy.offset, large.offset);
      assert.deepEqual(copy.bytes, expected(60000));
    }
    // its bare array is empty when that happens
    assert.throws(() => {
      for (;;) copies.push(bytes.copy(large.bytes));
    }, /the memory of the source grew/);
    for (const view of [large, ...copies]) view.release();
    assert.deepEqual(live(), [0, 0]);
  },

  async "no bytes are a value too"() {
    const { host, call, live, bytes } = await start();
    const none = bytes.own(call("filled", 0));
    assert.equal(none.bytes.length, 0);
    const slice = bytes.own(call("tail", bytes.give(bytes.copy(new Uint8Array(1)))));
    assert.equal(slice.bytes.length, 0);
    host.see = (at) => bytes.borrow(at, (view) => view.length);
    const copy = bytes.copy(new Uint8Array(0));
    assert.equal(call("shown", bytes.give(copy), 0), 0);
    for (const view of [none, slice]) view.release();
    assert.deepEqual(live(), [0, 0]);
  },

  async "an address without bytes is refused"() {
    const { guest, live, bytes } = await start();
    const view = bytes.copy(expected(16));
    const at = bytes.lend(view);
    const { buffer } = guest.memory;
    const size = buffer.byteLength;
    for (const address of [0, at + 1, at + 2, at + 4, view.offset, size - 4, size, -4, 2 ** 32 + at, 0.5, NaN, "16", undefined]) {
      assert.throws(() => bytes.own(address), /is no address of `Bytes`/, String(address));
      assert.throws(() => bytes.borrow(address, assert.fail), /is no address of `Bytes`/, String(address));
    }
    // a length that reaches past the end of memory
    const words = new Uint32Array(buffer, at, view.offset - at >> 2);
    const length = words.indexOf(16);
    for (const count of [size, size - view.offset + 1, 0xffffffff]) {
      words[length] = count;
      assert.throws(() => bytes.own(at), /is no address of `Bytes`/, String(count));
    }
    words[length] = 16;
    view.release();
    bytes.own(at).release();
    assert.deepEqual(live(), [0, 0]);
    // the address is not taken again after the last release
    assert.throws(() => bytes.own(at), /is no address of `Bytes`/);
    for (const count of [2 ** 31, 2 ** 32 - 1]) {
      assert.throws(() => guest.flick_cabi_bytes_new(count), WebAssembly.RuntimeError);
    }
  },

  async "a value of one module is not a value of another"() {
    const [one, other] = await Promise.all([start(), start()]);
    const view = one.bytes.own(one.call("filled", 5));
    for (const use of [() => other.bytes.lend(view), () => other.bytes.give(view)]) {
      assert.throws(use, /another module has these bytes/);
    }
    // the owner still has them, and the other module can have a copy
    const copy = other.bytes.copy(view);
    view.release();
    assert.equal(other.call("sum", other.bytes.give(copy)), 10);
    assert.deepEqual([one.live(), other.live()], [[0, 0], [0, 0]]);
    assert.throws(() => bytesOf({ memory: one.guest.memory }), /has no `Bytes`/);
  },

  async "a call that ends early ends its loans, and nothing else"() {
    const { host, call, live, bytes } = await start();
    const stop = new Error("stop");
    let lent;
    host.see = (at) => bytes.borrow(at, (view) => { lent = view; throw stop; });
    const mine = bytes.own(call("filled", 50));
    assert.throws(() => call("shown", bytes.lend(mine), 0), (error) => error === stop);
    assert.throws(() => lent.bytes, over);
    assert.deepEqual(mine.bytes, expected(50));
    host.see = (at) => bytes.borrow(at, () => 0);
    assert.equal(call("shown", bytes.lend(mine), 0), total(expected(50)));
    mine.release();
    // the reference of the call that did not end stays with it
    assert.deepEqual(live(), [1, 50 + HEAD]);
  },
};

for (const [name, check] of Object.entries(checks)) {
  await check();
  console.log(name);
}
