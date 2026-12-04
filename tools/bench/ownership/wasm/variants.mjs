import assert from "node:assert/strict";
import { createHash } from "node:crypto";

export const digest = bytes => createHash("sha256").update(bytes).digest("hex");

// Audited release module from fixture/src/Bench.fl, backend 7489c076. The
// disassembly places the private Bench.step body at offset 735, length 217.
// A different producer/fixture must be re-inspected before updating the pin.
const moduleHash = "4417c5facdf0db4b64549cad5754c3a2adac4d2ae9e436e5dc41610769ac7411";
const stepOffset = 735;
const stepSize = 217;

export function variants(bytes) {
  assert.equal(digest(bytes), moduleHash, "re-audit the Wasm body offsets and operation counts before benchmarking this artifact");
  return {
    current: bytes,
    copy: replaceStep(bytes, true),
    owned: replaceStep(bytes, false),
  };
}

// Patch only this audited kernel; the export, closure calls, allocation helper,
// and independent persistent Bench.fallback retain their exact emitted bytes.
function replaceStep(bytes, copy) {
  const body = [
    0x01, 0x03, 0x7f,                         // locals: source, oldA, destination (i32)
    0x20, 0, 0xa7, 0x22, 1,                   // source = i32.wrap_i64(argument)
    0x28, 2, 0, 0x21, 2,                      // oldA = i32.load(source)
  ];
  if (copy) {
    body.push(
      0x41, 32, 0x41, 4, 0x10, 0, 0x22, 3,    // destination = allocate(32, 4)
      0x20, 1, 0x41, 32, 0xfc, 10, 0, 0,      // memory.copy(destination, source, 32)
    );
  } else {
    body.push(0x20, 1, 0x21, 3);              // destination = source
  }
  body.push(
    0x20, 3, 0x20, 2, 0x41, 1, 0x6a, 0x36, 2, 0,  // destination.a = oldA + 1 (wrapping)
    0x20, 3, 0x20, 2, 0x36, 2, 4,                  // destination.b = oldA
    0x20, 3, 0xad, 0x0f,                            // return i64.extend_i32_u(destination)
  );
  const out = Buffer.from(bytes);
  out.fill(0x01, stepOffset, stepOffset + stepSize - 1); // unreachable nop padding keeps section sizes unchanged
  out.set(body, stepOffset);
  assert.equal(out[stepOffset + stepSize - 1], 0x0b); // original end
  assert.ok(WebAssembly.validate(out));
  return out;
}
