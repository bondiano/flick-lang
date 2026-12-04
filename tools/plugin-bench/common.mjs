import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import path from "node:path";
import { gzipSync } from "node:zlib";

export const repo = path.resolve(import.meta.dirname, "../..");
export const guests = ["rust", "flick"];
export const order = (i) => i % 2 === 0 ? guests : [...guests].reverse();
export const hash = (data) => createHash("sha256").update(data).digest("hex");
export const fileHash = (file) => hash(readFileSync(file));
export function gzip(data) {
  const compressed = gzipSync(data, { level: 9 });
  compressed.writeUInt32LE(0, 4); // No publication timestamp.
  compressed[9] = 255; // RFC 1952 "unknown" OS, identical across build machines.
  return compressed;
}

export function execute(bin, args, cwd = repo, env = process.env) {
  const options = { cwd, env, encoding: "utf8", maxBuffer: 64 << 20 };
  const start = process.hrtime.bigint();
  const result = spawnSync(bin, args, options);
  const ns = Number(process.hrtime.bigint() - start);
  if (result.error) throw result.error;
  assert.equal(result.status, 0, `${bin} ${args.join(" ")}\n${result.stderr}\n${result.stdout.slice(-2000)}`);
  return { ns, stdout: result.stdout, stderr: result.stderr };
}

export function isolatedEnv(directory) {
  const env = { ...process.env };
  for (const key of ["FLICK_BACKENDS_INDEX", "FLICK_PACKAGE_CACHE_POLICY", "FLICK_PLUGIN_BUILD_STATE", "FLICK_PLUGIN_TRACE"]) delete env[key];
  return {
    ...env,
    FLICK_WASMTIME_CACHE_DIR: path.join(directory, "wasmtime"),
    FLICK_STD_PATH: path.join(repo, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(repo, "backends"),
    FLICK_STORE: path.join(directory, "store"),
    XDG_CACHE_HOME: path.join(directory, "cache"),
    NO_COLOR: "1",
  };
}

const hooks = ["metadata", "collect", "expand_valid", "expand_declined", "complete", "complete_member", "hover", "hover_miss"];

export function summarize(rows, plan) {
  const groups = new Map();
  function group(phase, hook, expected, fuel = false) {
    groups.set(`${phase}/${hook}`, { phase, hook, expected, fuel, rust: new Map(), flick: new Map() });
  }
  group("compile", "component", plan.cold);
  for (const hook of hooks) {
    group("instantiate", hook, plan.samples);
    group("call", hook, plan.samples, true);
  }
  for (const hook of ["check", "build"]) {
    group("cli-cold", hook, plan.cli);
    group("cli-warm", hook, plan.cli);
  }
  group("author-rebuild", "release", plan.author);
  group("author-noop", "release", plan.author);
  for (const row of rows) {
    const key = `${row.phase}/${row.hook}`;
    const bucket = groups.get(key);
    assert.ok(bucket && guests.includes(row.guest), `unknown measurement: ${key}/${row.guest}`);
    assert.ok(Number.isSafeInteger(row.ns) && row.ns > 0, `invalid duration: ${key}`);
    if (bucket.fuel) assert.ok(Number.isSafeInteger(row.fuel) && row.fuel >= 0, `invalid fuel: ${key}`);
    assert.ok(Number.isSafeInteger(row.iteration) && row.iteration >= 0, `invalid iteration: ${key}`);
    assert.ok(!bucket[row.guest].has(row.iteration), `duplicate iteration: ${key}`);
    bucket[row.guest].set(row.iteration, row);
  }
  return [...groups.values()].flatMap(({ phase, hook, expected, fuel, rust, flick }) => {
    assert.equal(rust.size, expected, `Rust ${phase}/${hook} count`);
    for (let i = 0; i < expected; i++) {
      assert.ok(rust.has(i) && flick.has(i), `missing pair ${phase}/${hook} iteration ${i}`);
    }
    assert.equal(flick.size, expected, `Flick ${phase}/${hook} count`);
    return (fuel ? ["ns", "fuel"] : ["ns"]).map((unit) => {
      const stats = (guest) => {
        const values = [...guest.values()].map((row) => row[unit]).sort((a, b) => a - b);
        const mid = Math.floor(values.length / 2);
        return {
          count: values.length,
          median: values.length % 2 ? values[mid] : (values[mid - 1] + values[mid]) / 2,
          p95: values[Math.ceil(values.length * 0.95) - 1],
        };
      };
      const a = stats(rust);
      const b = stats(flick);
      return { phase, hook, unit, rust: a, flick: b, flick_over_rust: {
        median: a.median ? b.median / a.median : null,
        p95: a.p95 ? b.p95 / a.p95 : null,
      } };
    });
  });
}
