#!/usr/bin/env node
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { parseArgs } from "node:util";
import { execute, fileHash, guests, gzip, hash, isolatedEnv, repo, summarize } from "./common.mjs";
import { measureAuthors, measureCli } from "./workloads.mjs";

const { values } = parseArgs({ options: {
  quick: { type: "boolean" }, help: { type: "boolean" }, out: { type: "string" },
  cold: { type: "string" }, warmup: { type: "string" }, samples: { type: "string" },
  cli: { type: "string" }, author: { type: "string" },
} });
if (values.help) {
  console.log("Usage: node tools/plugin-bench/run.mjs [--quick] [--out DIR] [--cold N] [--warmup N] [--samples N] [--cli N] [--author N]");
  process.exit(0);
}

const plan = Object.fromEntries(Object.entries({ cold: [2, 20], warmup: [2, 100], samples: [5, 1000], cli: [2, 20], author: [2, 10] }).map(([name, defaults]) => {
  const count = Number(values[name] ?? process.env[`FLICK_PLUGIN_BENCH_${name.toUpperCase()}`] ?? defaults[values.quick ? 0 : 1]);
  assert.ok(Number.isSafeInteger(count) && count > 0, `--${name} must be a positive integer`);
  return [name, count];
}));
const stamp = new Date().toISOString();
const out = path.resolve(values.out ?? path.join(repo, "target/plugin-bench", stamp.replaceAll(":", "-")));
mkdirSync(out, { recursive: true });
assert.equal(readdirSync(out).length, 0, "use an empty results directory to preserve previous runs");
const scratch = mkdtempSync(path.join(repo, "target/plugin-bench-work-"));
const bin = path.resolve(process.env.FLICK_BIN ?? path.join(repo, "target/release/flick"));
const components = {
  rust: path.resolve(process.env.FLICK_PLUGIN_BENCH_RUST_COMPONENT ?? path.join(repo, "target/wasm32-wasip2/release/flick_example_typed_dsl.wasm")),
  flick: path.resolve(process.env.FLICK_PLUGIN_BENCH_FLICK_COMPONENT ?? path.join(repo, "examples/typed-dsl/plugin/flick/dist/component.wasm")),
};
const files = { compiler: bin, ...components, seed: path.join(repo, "backends/wasm/package/component.wasm"), jsBackend: path.join(repo, "backends/js/package/component.wasm") };
const fingerprints = () => Object.fromEntries(Object.entries(files).map(([name, file]) => [name, fileHash(file)]));

function sourceDigest(paths) {
  const files = execute("git", ["ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", ...paths]).stdout.split("\0").filter(Boolean).sort();
  assert.ok(files.length, `missing source set: ${paths.join(" ")}`);
  return hash(JSON.stringify(files.map((file) => [file, fileHash(path.join(repo, file))])));
}

function provenance() {
  const rustc = execute("rustup", ["which", "rustc"]).stdout.trim();
  return {
    source_commit: execute("git", ["rev-parse", "HEAD"]).stdout.trim(),
    working_tree_dirty: Boolean(execute("git", ["status", "--porcelain"]).stdout.trim()),
    source_sha256: {
      rust_author: sourceDigest(["examples/typed-dsl/plugin/Cargo.toml", "examples/typed-dsl/plugin/src"]),
      flick_author: sourceDigest(["examples/typed-dsl/plugin/flick/flick.toml", "examples/typed-dsl/plugin/flick/src"]),
      consumer: sourceDigest(["examples/typed-dsl/app/src", "examples/typed-dsl/app/flick.toml", "examples/typed-dsl/library/src", "examples/typed-dsl/library/flick.toml", "examples/typed-dsl/consumer.mjs", "examples/typed-dsl/check.mjs", "examples/typed-dsl/editor-check.mjs"]),
      runner: sourceDigest(["tools/plugin-bench/*.mjs", "flick/src/plugins/wasm/benchmark.rs", "flick/src/plugins/wasm/benchmark"]),
      component_host: sourceDigest(["flick/src/component.rs", "flick/src/plugins/wasm.rs", "flick/src/plugins/wasm", "flick-backend/src/host", "flick-wasmtime-host/src"]),
      plugin_sdk: sourceDigest(["packages/plugin-sdk/src", "flick-plugin/src", "flick-plugin/wit", "flick-plugin/macros/src"]),
    },
    cargo_lock_sha256: fileHash(path.join(repo, "Cargo.lock")),
    rustc: execute(rustc, ["-vV"]).stdout.trim(), cargo: execute("cargo", ["--version"]).stdout.trim(),
    node: process.version, flick: execute(bin, ["--version"]).stdout.trim(),
    zlib: process.versions.zlib, wasmtime: readFileSync(path.join(repo, "Cargo.lock"), "utf8").match(/name = "wasmtime"\nversion = "([^"]+)"/)[1],
    hardware: { os: os.type(), release: os.release(), arch: os.arch(), cpu: os.cpus()[0].model, logical_cpus: os.cpus().length, memory_bytes: os.totalmem() },
  };
}

try {
  const input = fingerprints();
  for (const [name, backend] of [["seed", "wasm"], ["jsBackend", "js"]]) {
    const pin = JSON.parse(readFileSync(path.join(repo, "backends", backend, "package/backend.json")));
    assert.equal(input[name], pin.sha256, `invalid ${backend} backend pin`);
  }
  const hostEnv = {
    ...isolatedEnv(path.join(scratch, "host")),
    FLICK_BIN: bin, FLICK_PLUGIN_BENCH_RUST_COMPONENT: components.rust, FLICK_PLUGIN_BENCH_FLICK_COMPONENT: components.flick,
    FLICK_PLUGIN_BENCH_COLD: String(plan.cold), FLICK_PLUGIN_BENCH_WARMUP: String(plan.warmup), FLICK_PLUGIN_BENCH_SAMPLES: String(plan.samples),
    FLICK_PLUGIN_BENCH_HOOKS_OUT: path.join(scratch, "hooks.jsonl"),
  };
  console.log("Checking the two installed plugins against the example corpus");
  execute(process.execPath, ["examples/typed-dsl/check.mjs", components.rust, components.flick], repo, hostEnv);
  assert.deepEqual(fingerprints(), input, "parity check changed the binaries under measurement");
  const source = provenance();
  console.log("Measuring component compilation, instantiation and compiler hooks", plan);
  execute("cargo", ["test", "--locked", "--release", "-p", "flick", "--features", "wasm-plugins", "--bin", "flick", "measure_typed_dsl_plugins", "--", "--ignored", "--nocapture"], repo, hostEnv);
  const rows = readFileSync(hostEnv.FLICK_PLUGIN_BENCH_HOOKS_OUT, "utf8").trim().split("\n").map((line) => JSON.parse(line));
  console.log("Measuring cold and primed CLI projects");
  measureCli({ bin, components, scratch, plan, rows });
  console.log("Measuring author rebuilds and cache hits after preparing dependencies");
  measureAuthors({ bin, scratch, plan, rows });
  assert.deepEqual(fingerprints(), input, "a measured binary changed during the run");
  const stats = summarize(rows, plan);
  const sizes = Object.fromEntries(guests.map((name) => {
    const bytes = readFileSync(components[name]);
    return [name, { sha256: input[name], bytes: bytes.length, gzip_bytes: gzip(bytes).length }];
  }));
  sizes.flick_over_rust = { bytes: sizes.flick.bytes / sizes.rust.bytes, gzip_bytes: sizes.flick.gzip_bytes / sizes.rust.gzip_bytes };
  const compressed = gzip(Buffer.from(rows.map((row) => JSON.stringify(row) + "\n").join("")));
  const raw = { file: "samples.jsonl.gz", rows: rows.length, sha256: hash(compressed) };
  const summary = { schema_version: 1, started_at: stamp, finished_at: new Date().toISOString(), preset: values.quick ? "quick" : "full", plan, provenance: { ...source, binary_sha256: input }, sizes, measurements: stats, raw };
  writeFileSync(path.join(out, raw.file), compressed);
  writeFileSync(path.join(out, "summary.json"), JSON.stringify(summary, null, 2) + "\n");
  console.log(`Verified ${rows.length} samples in ${out}`);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
