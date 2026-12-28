import assert from "node:assert/strict";
import { test } from "node:test";
import * as runtime from "@flick-lang/runtime/rt";
import { copyWireData, decodeWire, encodeWire } from "../src/host_bridge/wire.mjs";

const exec = { ownerIdOf: () => undefined };
const ctx = { runtime: {} };

test("a record returned through a generic callback keeps Int distinct from an integral Float", () => {
  const wire = {
    root: 2,
    nodes: [["i", 1], ["f", 1], ["rec", [["count", 0], ["weight", 1]]]],
  };
  const model = decodeWire(wire, exec, ctx);
  assert.deepEqual(model, { count: 1, weight: 1 });
  assert.deepEqual(encodeWire(model, "Any", false, exec, ctx), wire);
  const typed = encodeWire(model, { Record: [["count", "Float"]] }, false, exec, ctx);
  assert.deepEqual(typed.nodes[0], ["f", 1]);
  model.count = 1.5;
  assert.deepEqual(encodeWire(model, "Any", false, exec, ctx).nodes[0], ["f", 1.5]);
});

test("an isolated FFI copy retains numeric hints and tuple shape through a callback", () => {
  const wire = {
    root: 3,
    nodes: [["i", 0], ["rec", [["count", 0]]], ["tuple", [1]], ["rec", [["init", 2]]]],
  };
  const decoded = decodeWire(wire, exec, ctx);
  const copied = copyWireData(runtime, decoded);
  assert.notEqual(copied.init[0], decoded.init[0]);
  assert.deepEqual(encodeWire(copied, "Any", false, exec, ctx), wire);
});
