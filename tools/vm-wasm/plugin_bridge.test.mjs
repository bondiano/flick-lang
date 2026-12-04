import assert from "node:assert/strict";
import test from "node:test";

import { vmPlugin } from "./plugin_bridge.mjs";

test("64-bit integers, bytes and unit cross without loss", () => {
  let seen;
  const runtime = {
    invokeIntrinsic: (_, args) => {
      seen = args;
      return { tag: "int64", val: 2n ** 62n + 1n };
    },
  };
  const args = '[{"tag":"uint64","val":18446744073709551615},{"tag":"bytes","val":[1,2]},{"tag":"unit"}]';
  const result = vmPlugin(runtime).invoke(true, "f", args);
  assert.deepEqual(seen, [
    { tag: "uint64", val: 18446744073709551615n },
    { tag: "bytes", val: Uint8Array.from([1, 2]) },
    { tag: "unit" },
  ]);
  assert.equal(result, '{"tag":"int64","val":4611686018427387905}');
});

test("a host function's bytes come back as a list of numbers", () => {
  const runtime = { invokeHostFunction: () => ({ tag: "bytes", val: Uint8Array.from([7, 8]) }) };
  assert.equal(vmPlugin(runtime).invoke(false, "g", "[]"), '{"tag":"bytes","val":[7,8]}');
});
