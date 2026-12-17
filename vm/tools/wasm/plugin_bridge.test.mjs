import assert from "node:assert/strict";
import test from "node:test";

import { vmPlugin } from "./plugin_bridge.mjs";

test("64-bit integers, buffers and unit cross without loss", () => {
  let seen;
  const runtime = {
    invokeIntrinsic: (_, args) => {
      seen = args;
      return { tag: "int64", val: 2n ** 62n + 1n };
    },
  };
  const args =
    '[{"tag":"uint64","val":18446744073709551615},{"tag":"bytes","val":{"handle":3,"len":2}},{"tag":"unit"}]';
  const result = vmPlugin(runtime).invoke(true, "f", args);
  assert.deepEqual(seen, [
    { tag: "uint64", val: 18446744073709551615n },
    { tag: "bytes", val: { handle: 3, len: 2 } },
    { tag: "unit" },
  ]);
  assert.equal(result, '{"tag":"int64","val":4611686018427387905}');
});

test("a result's buffer comes back as its handle, and bytes move only through adopt and take", () => {
  const buffers = [];
  const runtime = {
    invokeHostFunction: () => ({ tag: "owned-bytes", val: { handle: 0, len: 2 } }),
    adopt: (bytes) => ({ handle: buffers.push(bytes) - 1, len: bytes.length }),
    take: (handle) => buffers[handle],
    release: (handles) => handles.forEach((handle) => delete buffers[handle]),
  };
  const plugin = vmPlugin(runtime);
  assert.equal(plugin.invoke(false, "g", "[]"), '{"tag":"owned-bytes","val":{"handle":0,"len":2}}');
  assert.equal(plugin.adopt(Uint8Array.from([7, 8])), '{"handle":0,"len":2}');
  assert.deepEqual(plugin.take(0), Uint8Array.from([7, 8]));
  plugin.release(Uint32Array.from([0]));
  assert.equal(buffers[0], undefined);
});
