import assert from "node:assert/strict";
import test from "node:test";
import { isElf64Aarch64 } from "./native.mjs";

test("isElf64Aarch64 accepts genuine ELF64 EM_AARCH64 headers and rejects x86_64 or truncated headers", () => {
  const aarch64 = Buffer.alloc(24);
  aarch64[0] = 0x7f;
  aarch64[1] = 0x45;
  aarch64[2] = 0x4c;
  aarch64[3] = 0x46;
  aarch64[4] = 2;
  aarch64.writeUInt16LE(183, 18);
  assert.equal(isElf64Aarch64(aarch64), true);

  const x86_64 = Buffer.from(aarch64);
  x86_64.writeUInt16LE(62, 18);
  assert.equal(isElf64Aarch64(x86_64), false);
  assert.equal(isElf64Aarch64(Buffer.alloc(8)), false);
});
