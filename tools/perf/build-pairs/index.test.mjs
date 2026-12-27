// Unit, anti-cheat, classification, and paired end-to-end tests for #2547.
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import {
  checkCacheSymmetry,
  commandVersion,
  isNativeExecutableBytes,
  parseFlickTimings,
  parseOsTime,
  validateNativeBinary,
} from "./measure.mjs";
import { buildReport, classifyPairedRow, formatMarkdownReport } from "./report.mjs";
import { makeLaneEnv, runSuite } from "./run.mjs";
import { ALL_SCENARIOS, ALL_WORKLOADS, createWorkload } from "./workloads.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../../..");

test("all 5 workloads synthesize paired Flick and Go sources with matched boundaries including ~100k LOC", () => {
  for (const name of ALL_WORKLOADS) {
    const w = createWorkload(name);
    assert.ok(w.stats.flick.files > 0, `${name} flick files`);
    assert.ok(w.stats.go.files > 0, `${name} go files`);
    assert.ok(w.stats.flick.declarations > 0, `${name} flick decls`);
    assert.ok(w.stats.go.declarations > 0, `${name} go decls`);
    assert.equal(w.stats.flick.packages, w.stats.go.packages, `${name} package count parity`);
    for (const edit of ["comment", "body", "signature-effect", "dep-edit"]) {
      assert.ok(w.edits[edit], `${name} missing edit ${edit}`);
      assert.ok(w.edits[edit].flick, `${name} ${edit} missing flick patch`);
      assert.ok(w.edits[edit].go, `${name} ${edit} missing go patch`);
      assert.ok(typeof w.edits[edit].expected === "string");
    }
    if (name === "scale-100k") {
      assert.ok(
        w.stats.flick.lines >= 98_000,
        `scale-100k Flick lines should be near 100k, got ${w.stats.flick.lines}`,
      );
      assert.ok(
        w.stats.go.lines >= 98_000,
        `scale-100k Go lines should be near 100k, got ${w.stats.go.lines}`,
      );
    }
  }
  assert.equal(ALL_SCENARIOS.length, 7);
});

test("anti-cheat rejects missing executables, JS/VM substitutes, Go-target substitutes, stale answers, and unequal caches", () => {
  const dir = mkdtempSync(path.join(os.tmpdir(), "flick-bp-anticheat-"));
  try {
    // 1. Missing binary -> invalid
    const missing = validateNativeBinary({
      lane: "flick",
      binaryPath: path.join(dir, "nope"),
      expectedStdout: "42",
      cwd: dir,
      env: process.env,
      command: ["flick", "build", "--target", "native"],
    });
    assert.equal(missing.valid, false);
    assert.match(missing.reason, /missing executable/);

    // 2. Substituting Flick-to-Go or VM image -> invalid
    const wrongTarget = validateNativeBinary({
      lane: "flick",
      binaryPath: path.join(dir, "app"),
      expectedStdout: "42",
      cwd: dir,
      env: process.env,
      command: ["flick", "build", "--target", "go"],
    });
    assert.equal(wrongTarget.valid, false);
    assert.match(wrongTarget.reason, /not "native"/);

    const fvmFake = path.join(dir, "main.fvm");
    writeFileSync(fvmFake, Buffer.from("FVM\0not-an-elf"));
    assert.equal(isNativeExecutableBytes(Buffer.from("FVM\0not-an-elf")), false);
    assert.equal(isNativeExecutableBytes(Buffer.from("#!/usr/bin/env node\nconsole.log(42)\n")), false);
    assert.equal(isNativeExecutableBytes(Buffer.from([0x7f, 0x45, 0x4c, 0x46, 2, 1])), true);

    const nonNative = validateNativeBinary({
      lane: "flick",
      binaryPath: fvmFake,
      expectedStdout: "42",
      cwd: dir,
      env: process.env,
      command: ["flick", "build", "--target", "native"],
    });
    assert.equal(nonNative.valid, false);
    assert.match(nonNative.reason, /not a native executable/);

    // 3. Real native binary returning stale output -> invalid
    const echoBin = "/bin/echo";
    if (existsSync(echoBin)) {
      const stale = validateNativeBinary({
        lane: "go",
        binaryPath: echoBin,
        expectedStdout: "45",
        cwd: dir,
        env: process.env,
        command: ["go", "build"],
      });
      assert.equal(stale.valid, false);
      assert.match(stale.reason, /stale or wrong output/);
    }

    // 4. Unequal cache setup -> refused
    const asym = checkCacheSymmetry(
      { cacheState: "warm-full", sessionMode: "oneshot", jobs: 4 },
      { cacheState: "empty", sessionMode: "oneshot", jobs: 4 },
    );
    assert.match(asym, /unequal cache setup/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("report classifies win, parity, loss, inconclusive, unsupported, and invalid honestly", () => {
  const mk = (lane, round, wallMs, extra = {}) => ({
    type: "sample",
    workload: "small",
    scenario: "cold",
    sessionMode: "oneshot",
    cacheState: "empty",
    round,
    lane,
    jobs: 4,
    status: "ok",
    wallMs,
    cpuMs: wallMs * 0.9,
    peakRssBytes: 64 * 1024 * 1024,
    artifactSha256: "a".repeat(64),
    ...extra,
  });

  // Honest loss: Flick 3x slower must NEVER be called parity
  const loss = classifyPairedRow(
    [mk("flick", 1, 300), mk("flick", 2, 310), mk("flick", 3, 295)],
    [mk("go", 1, 100), mk("go", 2, 102), mk("go", 3, 98)],
  );
  assert.equal(loss.verdict, "loss");
  assert.ok(loss.ratioMedian > 2.9);

  // Honest inconclusive: high spread must NEVER be called parity
  const noisy = classifyPairedRow(
    [mk("flick", 1, 50), mk("flick", 2, 100), mk("flick", 3, 180)],
    [mk("go", 1, 100), mk("go", 2, 100), mk("go", 3, 100)],
  );
  assert.equal(noisy.verdict, "inconclusive");

  // Honest inconclusive: 1 round is not enough pairs
  const single = classifyPairedRow([mk("flick", 1, 100)], [mk("go", 1, 100)]);
  assert.equal(single.verdict, "inconclusive");

  // Honest win
  const win = classifyPairedRow(
    [mk("flick", 1, 70), mk("flick", 2, 72), mk("flick", 3, 68)],
    [mk("go", 1, 100), mk("go", 2, 102), mk("go", 3, 98)],
  );
  assert.equal(win.verdict, "win");

  // Honest parity
  const parity = classifyPairedRow(
    [mk("flick", 1, 101), mk("flick", 2, 99), mk("flick", 3, 100)],
    [mk("go", 1, 100), mk("go", 2, 100), mk("go", 3, 100)],
  );
  assert.equal(parity.verdict, "parity");

  // Honest unsupported
  const unsup = classifyPairedRow(
    [mk("flick", 1, null, { status: "unsupported", reason: "opt missing" })],
    [mk("go", 1, 100)],
  );
  assert.equal(unsup.verdict, "unsupported");

  // Unequal cache -> invalid
  const invalid = classifyPairedRow(
    [mk("flick", 1, 50, { cacheState: "warm-full" })],
    [mk("go", 1, 100, { cacheState: "empty" })],
  );
  assert.equal(invalid.verdict, "invalid");

  // Parse GNU time + Flick timings JSON cleanly
  const gnu = parseOsTime("bp-metrics:user=1.25;sys=0.15;rss_kib=8192;in=16;out=32\n", "gnu");
  assert.equal(gnu.userMs, 1250);
  assert.equal(gnu.sysMs, 150);
  assert.equal(gnu.peakRssBytes, 8192 * 1024);
  assert.equal(gnu.ioInputs, 16);
  assert.equal(gnu.ioOutputs, 32);

  const ft = parseFlickTimings(
    JSON.stringify({
      type: "timings",
      stages: [
        { label: "Checking build cache", micros: 100 },
        { label: "Emitting backend output", micros: 5000 },
      ],
      modules: [{ name: "Bench.Main" }],
      "module-cache": [{ module: "Dep", reason: "reused" }],
      "cache-misses": ["input src/Bench/Lib.fl"],
    }),
  );
  assert.equal(ft.regeneratedObjects, 1);
  assert.equal(ft.linkInvocations, 1);
  assert.equal(ft.stepCacheObjectMisses, null);
  assert.equal(ft.modulesReused, 1);
  assert.deepEqual(ft.cacheMisses, ["input src/Bench/Lib.fl"]);

  // Parse #2556 step-cache object/link hit and miss counters when present
  const ftStepCache = parseFlickTimings(
    JSON.stringify({
      type: "timings",
      stages: [{ label: "Emitting backend output", micros: 8000 }],
      counters: [
        { label: "step cache object hits", count: 62 },
        { label: "step cache object misses", count: 2 },
        { label: "step cache link misses", count: 1 },
      ],
    }),
  );
  assert.equal(ftStepCache.stepCacheObjectHits, 62);
  assert.equal(ftStepCache.stepCacheObjectMisses, 2);
  assert.equal(ftStepCache.stepCacheLinkHits, 0);
  assert.equal(ftStepCache.stepCacheLinkMisses, 1);
  assert.equal(ftStepCache.regeneratedObjects, 2);
  assert.equal(ftStepCache.linkInvocations, 1);

  // Pure step-cache hit (only hits emitted, zero misses omitted by StepStats)
  const ftAllHits = parseFlickTimings(
    JSON.stringify({
      type: "timings",
      stages: [{ label: "Emitting backend output", micros: 1200 }],
      counters: [
        { label: "step cache object hits", count: 64 },
        { label: "step cache link hits", count: 1 },
      ],
    }),
  );
  assert.equal(ftAllHits.regeneratedObjects, 0);
  assert.equal(ftAllHits.linkInvocations, 0);
  assert.equal(ftAllHits.stepCacheObjectHits, 64);
  assert.equal(ftAllHits.stepCacheLinkHits, 1);

  // Symmetry: makeLaneEnv propagates FLICK_MAX_JOBS equal to jobs alongside GOMAXPROCS and RAYON_NUM_THREADS
  const envDir = mkdtempSync(path.join(os.tmpdir(), "flick-bp-env-"));
  try {
    const flickEnv = makeLaneEnv(process.env, "flick", path.join(envDir, "f"), 3, null);
    const goEnv = makeLaneEnv(process.env, "go", path.join(envDir, "g"), 3, null);
    assert.equal(flickEnv.FLICK_MAX_JOBS, "3");
    assert.equal(flickEnv.GOMAXPROCS, "3");
    assert.equal(flickEnv.RAYON_NUM_THREADS, "3");
    assert.equal(goEnv.FLICK_MAX_JOBS, "3");
    assert.equal(goEnv.GOMAXPROCS, "3");
    assert.equal(goEnv.RAYON_NUM_THREADS, "3");
  } finally {
    rmSync(envDir, { recursive: true, force: true });
  }

  const rep = buildReport([
    { type: "environment", platform: "linux", arch: "x64", logicalCpus: 8, jobs: 4, osCachePolicy: "warm", profile: "release" },
    mk("flick", 1, 200),
    mk("go", 1, 100),
    mk("flick", 2, 205),
    mk("go", 2, 102),
  ]);
  const md = formatMarkdownReport(rep);
  assert.match(md, /\| small \| cold \|.*\| loss \|/);
});

test("live paired build executes small workload with noise control (comment) and real invalidation (body)", () => {
  const flickBin =
    process.env.FLICK_BIN ||
    [path.join(repoRoot, "target/release/flick"), path.join(repoRoot, "target/e2e/flick"), path.join(repoRoot, "target/debug/flick")].find(
      (p) => existsSync(p),
    );
  const hasLlvm = commandVersion("opt", ["--version"]) && commandVersion("llc", ["--version"]) && commandVersion("clang", ["--version"]);
  const hasGo = commandVersion("go", ["version"]);
  if (!flickBin || !hasLlvm || !hasGo) {
    // Keep unsupported lane visible when invoked without native toolchain or compiled flick.
    return;
  }

  const outDir = mkdtempSync(path.join(os.tmpdir(), "flick-bp-live-"));
  const outFile = path.join(outDir, "results.jsonl");
  try {
    const { records, report } = runSuite({
      flickBin,
      workloads: ["small"],
      scenarios: ["cold", "comment", "body"],
      rounds: 2,
      profile: "release",
      jobs: 2,
      outFile,
      reproduceCommand: "node --test tools/perf/build-pairs/index.test.mjs",
    });
    assert.ok(existsSync(outFile), "JSONL output written");
    const samples = records.filter((r) => r.type === "sample");
    assert.equal(samples.length, 3 * 2 * 2, "3 scenarios x 2 rounds x 2 lanes");

    for (const s of samples) {
      assert.equal(s.status, "ok", `${s.workload}/${s.scenario}/${s.lane}: ${s.reason}`);
      assert.ok(typeof s.artifactSha256 === "string" && s.artifactSha256.length === 64);
      assert.ok(s.wallMs > 0);
    }

    // Verify real invalidation: body edit produced a DIFFERENT binary hash than comment edit
    const flickCommentHash = samples.find((s) => s.lane === "flick" && s.scenario === "comment").artifactSha256;
    const flickBodyHash = samples.find((s) => s.lane === "flick" && s.scenario === "body").artifactSha256;
    assert.notEqual(flickCommentHash, flickBodyHash, "body edit must produce a distinct executable hash");

    for (const row of report.rows) {
      assert.ok(
        ["win", "parity", "loss", "inconclusive"].includes(row.verdict),
        `unexpected verdict ${row.verdict} (${row.reasons.join("; ")})`,
      );
    }
    console.log(formatMarkdownReport(report));
  } finally {
    rmSync(outDir, { recursive: true, force: true });
  }
});
