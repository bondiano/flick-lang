import assert from "node:assert/strict";
import { existsSync, readFileSync, statSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  auditPrimarySource,
  runAntiCheatMutationSuite,
  stripFlickCommentsAndStrings,
  verifyNegativeFixture,
  verifySemanticOutput,
  verifyWasmChecksum,
} from "./audit.mjs";
import {
  analyzeLlvmIr,
  diagnoseExpensiveAbstraction,
  formatMarkdownReport,
  parseTimingsJson,
  summarizeSamples,
} from "./metrics.mjs";
import { parseCliArgs } from "./run.mjs";

const fpDir = path.dirname(fileURLToPath(import.meta.url));
const manifest = JSON.parse(readFileSync(path.join(fpDir, "workloads.json"), "utf8"));

test("frozen FP manifest covers all 7 workloads, Go counterparts, controls, and 4 negative fixtures", () => {
  const names = manifest.workloads.map((w) => w.name);
  assert.deepEqual(names, [
    "adt_closure_transform",
    "strict_pipeline_chain",
    "persistent_map_retained",
    "polymorphic_callback",
    "local_control_handler",
    "suspended_handler",
    "scoped_parallel_stream",
  ]);
  assert.equal(manifest.negativeFixtures.length, 4);
  assert.ok(existsSync(path.join(fpDir, "go/go.mod")));
  assert.ok(existsSync(path.join(fpDir, "flick.toml")));

  for (const w of manifest.workloads) {
    const flPath = path.join(fpDir, w.flick);
    const goPath = path.join(fpDir, w.goDir, "main.go");
    assert.ok(existsSync(flPath), `missing ${w.flick}`);
    assert.ok(existsSync(goPath), `missing ${w.goDir}/main.go`);
    assert.ok(statSync(flPath).size <= 20000, `${w.flick} exceeds 20 KB limit`);
    assert.ok(statSync(goPath).size <= 20000, `${w.goDir}/main.go exceeds 20 KB limit`);
    if (w.control) {
      const ctrlPath = path.join(fpDir, w.control);
      assert.ok(existsSync(ctrlPath), `missing control ${w.control}`);
      assert.ok(statSync(ctrlPath).size <= 20000, `${w.control} exceeds 20 KB limit`);
    }
  }
  for (const neg of manifest.negativeFixtures) {
    const negPath = path.join(fpDir, neg.file);
    assert.ok(existsSync(negPath), `missing negative fixture ${neg.file}`);
    assert.ok(neg.expectedCodes.length >= 1);
  }
});

test("every primary FP source passes anti-cheat audit with zero while or let mut flattening", () => {
  for (const w of manifest.workloads) {
    const src = readFileSync(path.join(fpDir, w.flick), "utf8");
    const res = auditPrimarySource(w, src);
    assert.equal(res.ok, true, `${w.name} failed audit: ${res.violations.join("; ")}`);
  }
  // Comments mentioning `while` do not false-positive once comments are stripped.
  const stripped = stripFlickCommentsAndStrings('// no `while` or "let mut"\nlet x = 1\n');
  assert.equal(/\bwhile\b/.test(stripped), false);
  assert.equal(/\blet\s+mut\b/.test(stripped), false);
});

test("deliberate-omission and anti-cheat mutation suite catches every forbidden cheat", () => {
  const results = runAntiCheatMutationSuite(manifest, fpDir);
  assert.equal(results.length, 7);
  for (const r of results) {
    assert.equal(r.detected, true, `expected mutation ${r.mutation} to be caught`);
  }
});

test("semantic, wasm, and negative fixture oracles reject mismatches and leaks", () => {
  const mapW = manifest.workloads.find((w) => w.name === "persistent_map_retained");
  assert.doesNotThrow(() => verifySemanticOutput(mapW, "test", mapW.expectedStdout));
  assert.throws(
    () => verifySemanticOutput(mapW, "test", mapW.expectedStdout.replace("snap_unchanged=256", "snap_unchanged=128")),
    /semantic oracle mismatch/,
  );

  const adtW = manifest.workloads.find((w) => w.name === "adt_closure_transform");
  assert.doesNotThrow(() => verifyWasmChecksum(adtW, "directWasm", 7488, { liveObjects: 0 }));
  assert.throws(() => verifyWasmChecksum(adtW, "directWasm", 9999, { liveObjects: 0 }), /wasm checksum mismatch/);
  assert.throws(() => verifyWasmChecksum(adtW, "directWasm", 7488, { liveObjects: 2 }), /Perceus leak detected/);

  const neg = manifest.negativeFixtures[0];
  assert.doesNotThrow(() => verifyNegativeFixture(neg, 1, [{ code: "FLICK-E002" }]));
  assert.throws(() => verifyNegativeFixture(neg, 0, []), /unexpectedly accepted/);
  assert.throws(() => verifyNegativeFixture(neg, 1, [{ code: "FLICK-T001" }]), /missing expected diagnostic/);
});

test("metrics helpers compute tails, parse timings, analyze LLVM IR, and render visible-source reports", () => {
  const s = summarizeSamples([10, 12, 11, 20, 13]);
  assert.equal(s.minMs, 10);
  assert.equal(s.medianMs, 12);
  assert.equal(s.p95Ms, 20);
  assert.equal(s.maxMs, 20);

  const timings = parseTimingsJson(
    'noise\n{"type":"timings","stages":[{"label":"Compiling Flick modules","micros":12500}],"counters":[{"label":"solver.steps","count":42},{"label":"solver.entail_calls","count":9}],"metrics":[{"label":"program_bytes","bytes":1024}]}\n',
  );
  assert.equal(timings.stagesMs["Compiling Flick modules"], 12.5);
  assert.equal(timings.solverSteps, 42);
  assert.equal(timings.programBytes, 1024);

  const ir = analyzeLlvmIr("call ptr @flick_rc_alloc()\ncall ptr @flick_array_new()\ncall void @flick_cps_push()\n");
  assert.equal(ir.heapAllocCalls, 1);
  assert.equal(ir.arrayAllocCalls, 1);
  assert.equal(ir.cpsFrameCalls, 1);

  const w = manifest.workloads[0];
  const diag = diagnoseExpensiveAbstraction(w, {
    lanes: {
      manualGo: { status: "passed", run: { wallMedianMs: 2.0, maxRssKb: 3000 } },
      flickGo: { status: "passed", run: { wallMedianMs: 4.0, maxRssKb: 4200 } },
      llvmNative: { status: "unsupported", reason: "FLICK-P050" },
      directWasm: { status: "passed", perceus: { allocations: 20000, inPlaceReuses: 0 } },
    },
    control: { flickGo: { status: "passed", run: { wallMedianMs: 2.2 } } },
  });
  assert.match(diag, /native target gap/);
  assert.match(diag, /10\.0 allocs\/item/);
  assert.match(diag, /abstraction cost vs low-level Flick control/);

  const md = formatMarkdownReport({
    linkedSuites: manifest.linkedSuites,
    antiCheat: { primaryAuditsPassed: 1, mutations: [{ mutation: "m", detected: true }] },
    negativeChecks: [{ name: "n", ok: true }],
    rows: [
      {
        name: w.name,
        sourcePath: `tools/bench/fp/${w.flick}`,
        inputSize: w.inputSize,
        effectRow: w.effectRow,
        expensiveAbstraction: diag,
        noOpt: { status: "passed" },
        lanes: {
          manualGo: { status: "passed", run: { wallMedianMs: 2, wallMaxMs: 2.2, maxRssKb: 3000 } },
          flickGo: { status: "passed", run: { wallMedianMs: 4, wallMaxMs: 4.4, maxRssKb: 4200 } },
          vmReference: { status: "passed", run: { wallMedianMs: 80, wallMaxMs: 80, maxRssKb: 18000 } },
          vmEngineOn: { status: "passed", run: { wallMedianMs: 12, wallMaxMs: 13, maxRssKb: 15000 } },
          llvmNative: { status: "unsupported", reason: "FLICK-P050" },
          directWasm: { status: "passed", wallMedianMs: 3.1, perceus: { allocations: 20000 } },
          llvmWasm32: { status: "unsupported", reason: "FLICK-P050" },
        },
      },
    ],
  });
  assert.match(md, /tools\/bench\/llvm_lane\.mjs/);
  assert.match(md, /tools\/bench\/fp\/flick\/adt_closure_transform\.fl/);
  assert.match(md, /unsupported/);
  assert.match(md, /--no-opt \(debug\): passed/);
});

test("parseCliArgs accepts --flick, --runs, --only, --out, --no-opt, and --skip-wasm", () => {
  const opts = parseCliArgs([
    "--flick",
    "target/debug/flick",
    "--runs",
    "2",
    "--only",
    "suspended_handler,strict_pipeline_chain",
    "--out",
    "target/out.json",
    "--no-opt",
    "--skip-wasm",
  ]);
  assert.equal(opts.runs, 2);
  assert.equal(opts.noOpt, true);
  assert.equal(opts.skipWasm, true);
  assert.deepEqual([...opts.only], ["suspended_handler", "strict_pipeline_chain"]);
});
