import assert from "node:assert/strict";
import { test } from "node:test";
import { gunzipSync } from "node:zlib";
import { gzip, summarize } from "./common.mjs";

const plan = { cold: 2, samples: 2, cli: 2, author: 2 };
function observations() {
  const rows = [];
  function pair(phase, hook) {
    for (const guest of ["rust", "flick"]) {
      for (let iteration = 0; iteration < 2; iteration++) {
        const ns = [4, 12][iteration] * (guest === "flick" ? 2 : 1);
        rows.push({ phase, hook, guest, iteration, ns, ...(phase === "call" ? { fuel: 8 } : {}) });
      }
    }
  }
  pair("compile", "component");
  for (const hook of ["metadata", "collect", "expand_valid", "expand_declined", "complete", "complete_member", "hover", "hover_miss"]) {
    pair("instantiate", hook);
    pair("call", hook);
  }
  for (const hook of ["check", "build"]) {
    pair("cli-cold", hook);
    pair("cli-warm", hook);
  }
  pair("author-rebuild", "release");
  pair("author-noop", "release");
  return rows;
}

test("summary uses the middle pair for median and nearest rank for p95", () => {
  const stats = summarize(observations(), plan);
  const compiled = stats.find((row) => row.phase === "compile");
  assert.deepEqual(compiled.rust, { count: 2, median: 8, p95: 12 });
  assert.deepEqual(compiled.flick, { count: 2, median: 16, p95: 24 });
  assert.deepEqual(compiled.flick_over_rust, { median: 2, p95: 2 });
  assert.equal(stats.filter((row) => row.unit === "fuel").length, 8);
});

test("incomplete and duplicate guest iterations cannot enter a baseline", () => {
  const rows = observations();
  assert.throws(() => summarize(rows.slice(1), plan), /count/);
  assert.throws(() => summarize([...rows, rows[0]], plan), /duplicate/);
  rows[0] = { ...rows[0], iteration: 2 };
  assert.throws(() => summarize(rows, plan), /missing pair/);
});

test("gzip has no timestamp or host OS and preserves the exact samples", () => {
  const input = Buffer.from('{"ns":123}\n');
  const bytes = gzip(input);
  assert.equal(bytes.readUInt32LE(4), 0);
  assert.equal(bytes[9], 255);
  assert.deepEqual(bytes, gzip(input));
  assert.deepEqual(gunzipSync(bytes), input);
});
