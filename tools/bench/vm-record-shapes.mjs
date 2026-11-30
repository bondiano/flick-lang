// Run a matched matrix in fresh processes. Examples and sample commands
// are in vm-record-shapes.md. No performance threshold is applied here.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { cpus, loadavg, release, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    compiler: { type: "string" },
    samples: { type: "string", default: "7" },
    reads: { type: "string", default: "65536" },
    records: { type: "string", default: "512" },
    "projection-rounds": { type: "string", default: "200" },
    only: { type: "string", default: "all" },
  },
});
assert.ok(positionals.length === 1 || positionals.length === 2, "supply the Rust example executable and optionally a projection image");
assert.ok(["read", "edits", "projection", "all"].includes(values.only));
const [driver, suppliedImage] = positionals.map((p) => resolve(p));
const [samples, reads, records, rounds] = [values.samples, values.reads, values.records, values["projection-rounds"]].map(Number);
assert.ok([samples, reads, records, rounds].every((n) => Number.isSafeInteger(n) && n > 0));
assert.ok(reads % 16 === 0 && reads <= 20000000);
assert.ok(records >= 16, "each shape must occur");
const root = resolve(import.meta.dirname, "../..");
const temp = realpathSync(mkdtempSync(join(tmpdir(), "flick-shapes-")));

function run(program, args) {
  const child = spawnSync(program, args, { encoding: "utf8", maxBuffer: 8 * 1024 * 1024, cwd: root });
  if (child.error) throw child.error;
  if (child.status !== 0) throw new Error([program, ...args].join(" ") + "\n" + child.stderr + "\n" + child.stdout);
  return child.stdout.trim();
}

function digest(path) {
  return createHash("sha256").update(readFileSync(path)).digest("hex");
}

function distribution(values) {
  const sorted = values.toSorted((a, b) => a - b);
  const quantile = (p) => {
    const index = (sorted.length - 1) * p;
    const lower = Math.floor(index);
    return sorted[lower] + (sorted[Math.ceil(index)] - sorted[lower]) * (index - lower);
  };
  return { median: quantile(0.5), iqr: quantile(0.75) - quantile(0.25) };
}

// Arithmetic reference for projection_sites.fl. The first-row extra access
// and site ordinal enter every site sum. The outer loop folds modulo 1000003.
function expectedProjection() {
  const mod = 1000003;
  const sums = Array(8).fill(0);
  for (let i = 0; i < 1000; i++) {
    [i, 2 * i, i % 7, i % 11, i, i + 1, i + 2, i + 3].forEach((value, j) => {
      sums[j] = (sums[j] + value) % mod;
    });
  }
  const first = [0, 0, 3, 0, 1, 0, 0, 2];
  let total = 0;
  let round = 0;
  for (let site = 0; site < 64; site++) round += sums[site % 8] + first[site % 8] + site;
  for (let i = 0; i < rounds; i++) total = (total * 31 + round) % mod;
  return total;
}

function projectionImage() {
  assert.ok(Boolean(suppliedImage) !== Boolean(values.compiler), "choose an existing .fvm or --compiler for projection");
  const source = join(root, "tools/bench/projection_sites.fl");
  if (suppliedImage) return { image: suppliedImage, sourceSha256: digest(source), imageSha256: digest(suppliedImage) };
  const full = readFileSync(source, "utf8");
  const limit = "(List.range 0 1000)) 200 0";
  assert.equal(full.split(limit).length, 2, "projection source has changed; check the checksum model");
  const fixture = join(temp, "Projection.fl");
  const out = join(temp, "projection");
  writeFileSync(fixture, full.replace(limit, "(List.range 0 1000)) " + rounds + " 0"));
  const compiler = resolve(values.compiler);
  const start = performance.now();
  run(compiler, ["build", fixture, "--target", "vm", "--profile", "release", "--out-dir", out]);
  const buildMs = performance.now() - start;
  const image = join(out, "main.fvm");
  return {
    image, sourceSha256: digest(source), fixtureSha256: digest(fixture), imageSha256: digest(image),
    compiler, compilerSha256: digest(compiler), buildMs,
  };
}

function group(kind, width, shapes, modes) {
  let checksum;
  if (kind === "read") checksum = reads * 37; // 7 + 4*i averaged over i in [0, 16).
  if (kind === "edits") {
    checksum = Math.floor(records / 16) * 16 * 37;
    for (let i = 0; i < records % 16; i++) checksum += 7 + i * 4;
  }
  if (kind === "projection") checksum = expectedProjection();
  return { kind, width, shapes, checksum, variants: modes.map((mode) => ({ mode, samples: [] })) };
}

function buildGroups() {
  const groups = [];
  for (const width of [4, 32]) {
    for (const shapes of [1, 2, 4, 16]) {
      if (["read", "all"].includes(values.only)) {
        const modes = ["name", "shape", "mono", "poly"];
        if (shapes === 1) modes.push("static", "shared-static");
        groups.push(group("read", width, shapes, modes));
      }
      if (["edits", "all"].includes(values.only)) {
        groups.push(group("edits", width, shapes, ["name", "shape", "transitions"]));
      }
    }
    if (records >= 64 && ["edits", "all"].includes(values.only)) {
      groups.push(group("edits", width, 64, ["name", "shape", "transitions"]));
    }
  }
  if (["projection", "all"].includes(values.only)) {
    groups.push(group("projection", null, null, ["name", "static", "shape", "mono", "poly", "shared-static"]));
  }
  return groups;
}

function sample(g, variant, measure, image) {
  const args = [g.kind, variant.mode];
  if (g.kind === "projection") args.push(image);
  else args.push(String(g.width), String(g.shapes), String(g.kind === "read" ? reads : records));
  const start = performance.now();
  const raw = run(driver, [...args, measure]);
  const processMs = performance.now() - start;
  const row = JSON.parse(raw);
  assert.equal(row.checksum, g.checksum, args.join(" "));
  if (g.kind === "read") assert.equal(row.sites, 1);
  if (g.kind === "edits") {
    if (variant.mode === "transitions") {
      const misses = g.shapes === 64 ? records : g.shapes;
      assert.equal(row.extendedLive.transitionHits, records - misses);
      assert.equal(row.extendedLive.transitionMisses, misses);
      assert.equal(row.restoredLive.transitionHits, 2 * (records - misses));
      assert.equal(row.restoredLive.transitionMisses, 2 * misses);
    }
    assert.equal(row.afterRelease.vmLiveObjects, 0);
    variant.memory = Object.fromEntries(["basesLive", "extendedLive", "restoredLive", "afterRelease"].map((k) => [k, row[k]]));
    return { createNsPerRecord: row.createNs / records, extendNsPerRecord: row.addNs / records, removeNsPerRecord: row.removeNs / records };
  }
  if (measure === "count") {
    if (g.kind === "projection") {
      const reads = row.counters.staticReads + row.counters.namedLookups + row.counters.cacheHits;
      assert.ok(reads >= 64 * 1000 * rounds);
      if (variant.mode === "static" || variant.mode === "shared-static") assert.ok(row.counters.staticReads > 0);
      else assert.equal(row.counters.staticReads, 0);
      assert.equal(row.counters.staticFallbacks, 0);
    }
    variant.instrumented = row;
    return;
  }
  if (g.kind === "projection") return { prepareNs: row.prepareNs, executeMs: row.executeNs / 1e6, wholeProcessMs: processMs };
  return { warmNsPerRead: row.loopNs / reads, prepareNs: row.prepareNs, createNsPerRecord: row.createNs / 16 };
}

// Shift the starting mode each trial. Reverse the order every full rotation.
function order(variants, trial) {
  const n = variants.length;
  const list = [...variants.slice(trial % n), ...variants.slice(0, trial % n)];
  return Math.floor(trial / n) % 2 ? list.reverse() : list;
}

function summarize(g) {
  for (const v of g.variants) {
    const keys = Object.keys(v.samples[0]);
    v.summary = Object.fromEntries(keys.map((k) => [k, distribution(v.samples.map((s) => s[k]))]));
    v.pairedChangePct = {};
    for (const base of g.variants.filter((other) => ["name", "shape", "static"].includes(other.mode) && other !== v)) {
      v.pairedChangePct[base.mode] = Object.fromEntries(keys.map((k) => {
        const pct = v.samples.map((now, i) => (now[k] / base.samples[i][k] - 1) * 100);
        return [k, { ...distribution(pct), fasterRuns: pct.filter((p) => p < 0).length }];
      }));
    }
  }
}

try {
  const groups = buildGroups();
  const projection = groups.some((g) => g.kind === "projection") ? projectionImage() : null;
  const initialLoad = loadavg();
  for (const g of groups) {
    console.error(["Sampling", g.kind, g.width, g.shapes].filter((x) => x !== null).join(" "));
    for (let trial = 0; trial <= samples; trial++) {
      for (const v of order(g.variants, trial)) {
        const result = sample(g, v, "time", projection?.image);
        if (trial > 0) v.samples.push(result);
      }
    }
    if (g.kind !== "edits") for (const v of g.variants) sample(g, v, "count", projection?.image);
    summarize(g);
  }
  console.log(JSON.stringify({
    revision: run("git", ["rev-parse", "HEAD"]), dirty: run("git", ["status", "--short"]).length > 0,
    driverSha256: digest(driver), cpu: cpus()[0].model, os: process.platform, arch: process.arch, release: release(),
    node: process.version, initialLoad, finalLoad: loadavg(), excludedWarmupRuns: 1,
    inputs: { samples, reads, records, rounds, only: values.only }, projection, groups,
  }, null, 2));
} finally {
  rmSync(temp, { recursive: true, force: true });
}
