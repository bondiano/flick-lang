import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeWatches, encodeWatches, isWatchSnapshot, type LocalWatch } from "../src/repl/peer-watches.ts";

const watch = (id: number, extra: Partial<LocalWatch> = {}): LocalWatch => ({
  id,
  expr: `Scratch.price ${id}`,
  status: "current",
  value: `"${id}"`,
  ty: "String",
  value_revision: 2,
  attempted: 2,
  message: "",
  ...extra,
});

test("a watch crosses the channel with the terminal watch protocol's field names and comes back whole", () => {
  const local = [watch(1), watch(3, { status: "failed", attempted: 3, message: "boom" })];
  const wire = encodeWatches(local);
  assert.deepEqual(wire[0], {
    id: 1,
    expr: "Scratch.price 1",
    status: "current",
    value: '"1"',
    type: "String",
    valueRevision: 2,
    attempted: 2,
    message: "",
  });
  const snapshot = { seq: 4, revision: 3, watches: wire };
  assert.ok(isWatchSnapshot(snapshot));
  assert.deepEqual(decodeWatches(wire), local);
});

test("a guest refuses a snapshot it cannot show", () => {
  const wire = encodeWatches([watch(1)]);
  const valid = { seq: 1, revision: 2, watches: wire };
  assert.equal(isWatchSnapshot({ ...valid, seq: -1 }), false);
  assert.ok(isWatchSnapshot({ seq: 0, revision: 0, watches: [] }));
  assert.equal(isWatchSnapshot({ ...valid, revision: -1 }), false);
  assert.equal(isWatchSnapshot({ ...valid, watches: [{ ...wire[0], status: "carried" }] }), false);
  assert.equal(isWatchSnapshot({ ...valid, watches: [{ ...wire[0], id: 0 }] }), false);
  assert.equal(isWatchSnapshot({ ...valid, watches: [wire[0], wire[0]] }), false);
  assert.equal(isWatchSnapshot({ ...valid, watches: [{ ...wire[0], value: 7 }] }), false);
  assert.equal(isWatchSnapshot({ ...valid, watches: Array.from({ length: 101 }, (_, i) => ({ ...wire[0], id: i + 1 })) }), false);
});

test("a long value is cut to what one field carries", () => {
  const [entry] = encodeWatches([watch(1, { value: "a".repeat(20_000) })]);
  assert.ok(entry!.value.length <= 16_384);
  assert.ok(isWatchSnapshot({ seq: 1, revision: 2, watches: [entry] }));
});
