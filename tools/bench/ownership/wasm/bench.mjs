import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { digest, variants } from "./variants.mjs";

const { values } = parseArgs({ options: {
  flick: { type: "string", default: process.env.FLICK_BIN || "flick" },
  iterations: { type: "string", default: "200000" },
  samples: { type: "string", default: "9" },
} });
const iterations = Number(values.iterations);
const samples = Number(values.samples);
assert.ok(Number.isSafeInteger(iterations) && iterations >= 2 && iterations <= 10000000);
assert.ok(Number.isSafeInteger(samples) && samples > 0);
const repo = resolve(import.meta.dirname, "../../../..");
const flick = values.flick.includes("/") ? resolve(values.flick) : values.flick;
const backend = JSON.parse(readFileSync(join(repo, "backends/wasm/package/backend.json")));

function compile() {
  const project = mkdtempSync(join(tmpdir(), "flick-owned-wasm-"));
  try {
    cpSync(join(import.meta.dirname, "fixture"), project, { recursive: true });
    execFileSync(flick, ["build", "--offline", "--profile", "release"], {
      cwd: project, env: { ...process.env, FLICK_STD_PATH: join(repo, "packages/std"), FLICK_BACKENDS_PATH: join(repo, "backends") },
      stdio: ["ignore", "ignore", "inherit"],
    });
    return readFileSync(join(project, "dist/program.wasm"));
  } finally {
    rmSync(project, { recursive: true, force: true });
  }
}

const wordCount = 8;
const rowBytes = wordCount * 4;
const seed = 17;
const initial = [seed, -101, 2, -3, 4, -5, 6, -7];
// Source/bytecode accounting. The independent arena watermark below verifies
// the bytes consumed at runtime. Field copies count only transfers which build
// the next record, excluding evaluation and writes of the two new field values.
const workPerUpdate = {
  current: { allocations: 2, fieldCopyBytes: 32, arenaBytes: 40 },
  copy: { allocations: 1, fieldCopyBytes: 32, arenaBytes: 32 },
  owned: { allocations: 0, fieldCopyBytes: 0, arenaBytes: 0 },
};

function expected(a, updates) {
  return [(a + updates) | 0, updates ? (a + updates - 1) | 0 : initial[1], ...initial.slice(2)];
}

function run(api, name, count, a, share = false) {
  const mark = api.flick_arena_mark();
  const start = api.cabi_realloc(0, 0, 4, rowBytes);
  let ptr = start;
  const view = p => new Int32Array(api.memory.buffer, p, wordCount);
  view(ptr).set([a, ...initial.slice(1)]);
  const before = api.flick_arena_mark();
  const step = api["Bench.step"];
  const midpoint = Math.floor(count / 2);
  let snapshot;
  const t = process.hrtime.bigint();
  if (share) {
    for (let i = 0; i < midpoint; i++) ptr = step(ptr);
    snapshot = ptr;
    ptr = api["Bench.fallback"](ptr); // the input escapes; its output can be owned again
    for (let i = midpoint + 1; i < count; i++) ptr = step(ptr);
  } else {
    for (let i = 0; i < count; i++) ptr = step(ptr);
  }
  const ns = Number(process.hrtime.bigint() - t);
  const arenaBytes = api.flick_arena_mark() - before;
  assert.deepEqual([...view(ptr)], expected(a, count));
  if (share) {
    assert.notEqual(snapshot, ptr);
    assert.deepEqual([...view(snapshot)], expected(a, midpoint));
  }
  const fallbackCount = Number(share);
  assert.equal(arenaBytes, workPerUpdate[name].arenaBytes * (count - fallbackCount) + workPerUpdate.current.arenaBytes * fallbackCount);
  api.flick_arena_reset(mark);
  return { ns, arenaBytes };
}

const original = compile();
const modules = variants(original);
const names = Object.keys(modules);
const instances = {};
const shared = {};
const rows = [];
for (const name of names) {
  const { instance } = await WebAssembly.instantiate(modules[name]);
  const api = instance.exports;
  instances[name] = api;
  // Give every variant the baseline's worst-case arena upfront, so memory.grow
  // and first page faults are excluded from all timed samples.
  const needed = Math.ceil((api.flick_arena_mark() + rowBytes + 40 * iterations) / 65536);
  const current = api.memory.buffer.byteLength / 65536;
  if (needed > current) api.memory.grow(needed - current);
  const heap = new Uint8Array(api.memory.buffer);
  for (let p = 65536; p < heap.length; p += 65536) heap[p] = 0;
  run(api, name, 0, seed);
  run(api, name, 2, 2147483647, true); // both readers see the right pre-/post-overflow values
  shared[name] = run(api, name, iterations, seed, true).arenaBytes;
  run(api, name, iterations, seed);
}
for (let sample = 0; sample < samples; sample++) {
  for (let j = 0; j < names.length; j++) {
    const name = names[(sample + j) % names.length];
    rows.push({ sample: sample + 1, variant: name, ...run(instances[name], name, iterations, seed + sample) });
  }
}
console.log(JSON.stringify({ backend: "wasm/node", node: process.version, v8: process.versions.v8,
  compiler: execFileSync(flick, ["--version"], { encoding: "utf8" }).trim(),
  backendSha256: backend.sha256, moduleSha256: digest(original),
  iterations, samples, staticWorkPerUpdate: workPerUpdate, sharedArenaBytes: shared, rows }, null, 2));
