// Unit and end-to-end smoke tests for the quantified constraint benchmark suite (#1982).
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  DEFAULT_FEE,
  DEFAULT_SUBTOTAL,
  VARIANTS,
  concreteLayers,
  expectedDynBias,
  expectedLoopChecksum,
  expectedStdout,
  expectedSubtotal,
  generateRuntimeProject,
  generateSolverProject,
  nestCall,
  nestType,
} from "./quantified/generate.mjs";
import {
  inspectGoOutput,
  inspectIrProgram,
  inspectJsOutput,
  inspectWasmBinary,
  parseTimingsStderr,
} from "./quantified/inspect.mjs";
import { compareReports, formatMarkdownReport } from "./quantified/report.mjs";
import { iterationsForDepth, runSuite, summarizeStats } from "./quantified/run.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "../..");

test("independent oracles match subtotal 2500+200=2700, dynamic bias 2701, and checksum", () => {
  assert.equal(expectedSubtotal(DEFAULT_SUBTOTAL, DEFAULT_FEE), 2700);
  assert.equal(expectedDynBias(DEFAULT_SUBTOTAL, DEFAULT_FEE), 2701);
  // 1 iteration: i=0 -> delta=0, fee+0 -> out=2700 -> (0*31 + 2700) % 1000003 = 2700
  assert.equal(expectedLoopChecksum(1, 2500, 200), 2700);
  // 2 iterations: i=1 -> out=2501+201=2702 -> (2700*31 + 2702) % 1000003 = 86402
  assert.equal(expectedLoopChecksum(2, 2500, 200), 86402);
  // 20_000 iterations stays strictly inside signed 32-bit Int range
  const c20k = expectedLoopChecksum(20_000, 2500, 200);
  assert.ok(Number.isInteger(c20k) && c20k >= 0 && c20k < 1_000_003);
  assert.equal(expectedStdout({ iterations: 2, repeats: 3 }), "2700 2700 8100 86402");
});

test("nestType, nestCall, concreteLayers, and iterationsForDepth handle depths 1..32", () => {
  assert.equal(nestType(["t0"], "m"), "t0 m");
  assert.equal(nestType(["t0", "t1"], "m"), "t0 (t1 m)");
  assert.equal(nestType(["t0", "t1", "t2"], "m"), "t0 (t1 (t2 m))");
  assert.equal(nestCall("quant_lift", 1, "action"), "quant_lift action");
  assert.equal(nestCall("quant_lift", 3, "action"), "quant_lift (quant_lift (quant_lift action))");
  assert.deepEqual(concreteLayers(2, "primary"), ["ReaderT Int", "ExceptT String"]);
  assert.deepEqual(concreteLayers(2, "alt"), ["TagReaderT Int", "TagExceptT String"]);
  assert.deepEqual(concreteLayers(2, "bias"), ["ReaderT Int", "TallyT"]);
  assert.equal(iterationsForDepth(20_000, 1), 20_000);
  assert.equal(iterationsForDepth(20_000, 2), 20_000);
  assert.equal(iterationsForDepth(20_000, 8), 5_000);
});

test("generateRuntimeProject is deterministic across variants A/B/C/D, depths 1..32, repeats, and wasm", () => {
  for (const variant of VARIANTS) {
    for (const depth of [1, 2, 4, 8, 16, 32]) {
      const a = generateRuntimeProject({ variant, depth, iterations: 100, repeats: 1, importedClasses: true });
      const b = generateRuntimeProject({ variant, depth, iterations: 100, repeats: 1, importedClasses: true });
      assert.deepEqual(a, b, `non-deterministic output for ${variant} d=${depth}`);
      assert.ok(a["src/Bench/Classes.fl"]);
      assert.ok(a["src/Bench/Trans.fl"]);
      assert.ok(a["src/Bench/Checkout.fl"]);
      assert.ok(a["src/App/Main.fl"]);
    }
  }

  // Variant A threads explicit intermediate Monad constraints and no QuantTrans constraints in add_shipping.
  const aDepth4 = generateRuntimeProject({ variant: "A", depth: 4 })["src/Bench/Checkout.fl"];
  assert.match(aDepth4, /ExplicitTrans t0, ExplicitTrans t1, ExplicitTrans t2, ExplicitTrans t3, Monad m, Monad \(t3 m\)/);
  assert.ok(!aDepth4.includes("quant_lift"));

  // Variant B relies solely on QuantTrans quantified superclasses (no intermediate Monad constraints).
  const bDepth4 = generateRuntimeProject({ variant: "B", depth: 4 })["src/Bench/Checkout.fl"];
  assert.match(bDepth4, /add_shipping : \(QuantTrans t0, QuantTrans t1, QuantTrans t2, QuantTrans t3, Monad m\) =>/);
  assert.ok(!bDepth4.includes("Monad (t3 m)"));

  // Variant C uses concrete stack signature with statically known evidence.
  const cDepth2 = generateRuntimeProject({ variant: "C", depth: 2 })["src/Bench/Checkout.fl"];
  assert.match(cDepth2, /add_shipping : Int -> Identity Int -> ReaderT Int \(ExceptT String Identity\) Int/);

  // Variant D hides QuantTrans evidence behind an existential GADT with primary, alt, and TallyT bias witnesses.
  const dDepth2 = generateRuntimeProject({ variant: "D", depth: 2 });
  assert.match(dDepth2["src/Bench/Checkout.fl"], /type DynStack =/);
  assert.match(dDepth2["src/Bench/Checkout.fl"], /run_dyn_bias/);
  assert.match(dDepth2["src/App/Main.fl"], /BIAS_MISMATCH/);

  // Single-module mode puts classes & transformers inline in App.Main.
  const single = generateRuntimeProject({ variant: "B", depth: 2, importedClasses: false });
  assert.deepEqual(Object.keys(single).sort(), ["flick.toml", "src/App/Main.fl"]);

  // Wasm mode configures wasm/node and pure @export entry points.
  const wasmProj = generateRuntimeProject({ variant: "C", depth: 2, wasm: true });
  assert.match(wasmProj["flick.toml"], /environment = "wasm\/node"/);
  assert.match(wasmProj["src/App/WasmEntry.fl"], /@export "run_loop"/);
});

test("generateSolverProject produces pass, missing (C001), and overlap (C003) fixtures", () => {
  const pass = generateSolverProject({ kind: "pass", depth: 4, repeats: 3 });
  assert.equal(pass.expectedError, null);
  assert.match(pass.files["src/Bench/SolverCase.fl"], /solve_2/);

  const missing = generateSolverProject({ kind: "missing", depth: 4 });
  assert.equal(missing.expectedError, "FLICK-C001");
  assert.ok(!missing.files["src/Bench/SolverCase.fl"].includes("Monad m"));

  const overlapQuant = generateSolverProject({ kind: "overlap_quant", depth: 4 });
  assert.equal(overlapQuant.expectedError, "FLICK-C003");
  assert.match(overlapQuant.files["src/Bench/SolverCase.fl"], /TransA t0.*TransB t0/);

  const overlapGlobal = generateSolverProject({ kind: "overlap_global", depth: 2 });
  assert.equal(overlapGlobal.expectedError, "FLICK-C003");
  assert.match(overlapGlobal.files["src/Bench/SolverCase.fl"], /QuantTrans BoxT/);
});

test("inspectIrProgram counts Dict::Lambda/Apply/Super/Instance/Field and excludes builtins", () => {
  const fakeProgram = {
    modules: [
      {
        name: "Prelude",
        builtin: true,
        items: [
          {
            kind: {
              Value: {
                name: "ignored",
                dicts: ["a"],
                body: {
                  kind: { Method: { dict: { Apply: { func: { Given: "x" }, args: [] } }, name: "m" } },
                  span: { file: 0, start: 0, end: 0 },
                },
              },
            },
          },
        ],
      },
      {
        name: "Bench.Checkout",
        builtin: false,
        items: [
          {
            kind: {
              Instance: {
                info: {
                  supers: [
                    [
                      "Monad",
                      {
                        Lambda: {
                          params: ["$q0"],
                          body: { Instance: { module: "Bench.Trans", name: "Monad_ReaderT", args: [{ Given: "$q0" }] } },
                        },
                      },
                    ],
                  ],
                },
                methods: [],
              },
            },
          },
          {
            kind: {
              Value: {
                name: "add_shipping",
                dicts: ["QuantTrans t0", "Monad m"],
                body: {
                  kind: {
                    Lambda: {
                      params: [],
                      body: {
                        kind: {
                          Dicts: [
                            { kind: { Local: "lift" }, span: { file: 1, start: 0, end: 1 } },
                            [
                              {
                                Apply: {
                                  func: { Super: { dict: { Field: "$d0" }, class: "Monad" } },
                                  args: [{ Instance: { module: "Bench.Trans", name: "Monad_Id", args: [] } }],
                                },
                              },
                            ],
                          ],
                        },
                        span: { file: 1, start: 0, end: 1 },
                      },
                    },
                  },
                  span: { file: 1, start: 0, end: 1 },
                },
              },
            },
          },
        ],
      },
    ],
  };
  const stats = inspectIrProgram(fakeProgram);
  assert.equal(stats.metric_kind, "structural_proxy");
  assert.equal(stats.user_modules, 1);
  assert.equal(stats.dict_lambda, 1);
  assert.equal(stats.dict_apply, 1);
  assert.equal(stats.dict_super, 1);
  assert.equal(stats.dict_instance_with_args, 1);
  assert.equal(stats.dict_instance_const, 1);
  assert.equal(stats.dict_given, 1);
  assert.equal(stats.dict_field, 1);
  assert.equal(stats.max_dict_depth, 3);
  assert.equal(stats.expr_dicts_sites, 1);
  assert.equal(stats.expr_lambda_sites, 1);
  assert.equal(stats.value_dict_params, 2);
});

test("inspectJsOutput, inspectGoOutput, inspectWasmBinary, and parseTimingsStderr extract exact fields", () => {
  const tmp = mkdtempSync(path.join(tmpdir(), "flick-quant-inspect-test-"));
  try {
    mkdirSync(path.join(tmp, "js/Bench"), { recursive: true });
    mkdirSync(path.join(tmp, "js/_flick"), { recursive: true });
    writeFileSync(
      path.join(tmp, "js/Bench/Checkout.js"),
      "const $dc_0 = $i_Monad_ReaderT($i_Monad_Identity);\nconst $dm_0 = $i_Monad_Identity$flat_map;\nexport const f = (d) => d.$Monad(d);\n",
    );
    writeFileSync(path.join(tmp, "js/_flick/Prelude.js"), "export const x = 1;\n");
    writeFileSync(path.join(tmp, "js/Bench/Checkout.js.map"), "{}");

    const jsStats = inspectJsOutput(path.join(tmp, "js"));
    assert.equal(jsStats.output_bytes.metric_kind, "direct_size");
    assert.ok(jsStats.output_bytes.user_js_bytes > 0);
    assert.ok(jsStats.output_bytes.total_js_bytes > jsStats.output_bytes.user_js_bytes);
    assert.equal(jsStats.codegen_proxies.hoisted_dict_consts, 1);
    assert.equal(jsStats.codegen_proxies.hoisted_direct_methods, 1);
    assert.equal(jsStats.codegen_proxies.super_projections, 1);
    assert.equal(jsStats.codegen_proxies.instance_dict_calls, 1);
    assert.equal(jsStats.codegen_proxies.direct_method_refs, 1);
    assert.equal(jsStats.codegen_proxies.arrow_closures, 1);

    const goBin = path.join(tmp, "flick-main");
    writeFileSync(goBin, Buffer.alloc(128));
    const goStats = inspectGoOutput(
      goBin,
      "func foo() { flickrt.Inst(fb, flickrt.Super(fb, d, \"Monad\"), m); flickrt.Call(fb, f, x); _ = func() {} }",
    );
    assert.equal(goStats.output_bytes.go_binary_bytes, 128);
    assert.equal(goStats.codegen_proxies.flickrt_inst_calls, 1);
    assert.equal(goStats.codegen_proxies.flickrt_super_calls, 1);
    assert.equal(goStats.codegen_proxies.flickrt_call_sites, 1);
    assert.equal(goStats.codegen_proxies.closure_literals, 1);

    // Minimal valid core WebAssembly binary: magic + version + Function section (id=3, 2 funcs) + Code section (id=10, 4 bytes)
    const wasmFile = path.join(tmp, "program.wasm");
    writeFileSync(
      wasmFile,
      Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 3, 3, 2, 0, 0, 10, 4, 0, 0, 0, 0]),
    );
    const wasmStats = inspectWasmBinary(wasmFile);
    assert.equal(wasmStats.output_bytes.wasm_bytes, 19);
    assert.equal(wasmStats.codegen_proxies.wasm_function_count, 2);
    assert.equal(wasmStats.codegen_proxies.wasm_code_section_bytes, 4);

    const stderr = [
      JSON.stringify({ type: "diagnostic", severity: "error", code: "FLICK-C003", message: "overlap" }),
      JSON.stringify({
        type: "timings",
        stages: [{ label: "Checking Flick modules", micros: 12_500 }],
        phases: [
          { label: "frontend parse", micros: 1_200 },
          { label: "frontend check", micros: 9_800 },
          { label: "frontend entail", micros: 4_300 },
        ],
        counters: [
          { label: "solver.steps", count: 42 },
          { label: "solver.cache_bypassed_quant", count: 7 },
          { label: "solver.max_depth", count: 5 },
        ],
        "module-cache": [
          { module: "Bench.Classes", reason: "taken from the store" },
          { module: "Bench.Checkout", reason: "source" },
        ],
      }),
    ].join("\n");
    const parsed = parseTimingsStderr(stderr);
    assert.deepEqual(parsed.errorCodes, ["FLICK-C003"]);
    assert.equal(parsed.frontendMs.parse, 1.2);
    assert.equal(parsed.frontendMs.check, 9.8);
    assert.equal(parsed.frontendMs.entail, 4.3);
    assert.equal(parsed.solverCounters.steps, 42);
    assert.equal(parsed.solverCounters.cache_bypassed_quant, 7);
    assert.equal(parsed.solverCounters.max_depth, 5);
    assert.equal(parsed.moduleCache.restored, 1);
    assert.equal(parsed.moduleCache.checked, 1);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
});

test("summarizeStats, formatMarkdownReport, and compareReports preserve unsupported/unavailable labels", () => {
  const s = summarizeStats([10, 20, 30, 40, 50]);
  assert.equal(s.median, 30);
  assert.equal(s.iqr, 20);
  assert.equal(s.n, 5);

  const mockReport = {
    schema_version: 1,
    suite: "quantified-constraints-1982",
    config: "baseline",
    meta: {
      date: "2026-12-13T00:00:00Z",
      revision: "deadbeef",
      git_dirty: false,
      flick_binary: "target/release/flick",
      flick_sha256: "abcdef0123456789",
      vm_binary: "target/release/flick-vm",
      vm_sha256: "0123456789abcdef",
      cpu: "Test CPU",
      logical_cpus: 8,
      total_ram_gib: 32,
      os: "linux x64",
      rustc: "rustc 1.100.1",
      node: "v24.22.3",
      go: "go1.27.4",
      gogc: "400",
      load_before: "0.1 0.1 0.1",
      load_after: "0.2 0.2 0.2",
      policy: {
        oracle_subtotal: "2500 + 200 = 2700",
        oracle_dyn_bias: "2500 + 200 + 1 = 2701",
        base_iterations: 200,
        compile_runs: 1,
        runtime_runs: 2,
        warmup: 1,
        peak_rss_method: "test",
      },
    },
    compile_phases: {},
    depth_scaling: [
      {
        depth: 2,
        variant: "B",
        label: "quantified",
        status: "ok",
        error_codes: [],
        check_ms: summarizeStats([5]),
        entail_ms: summarizeStats([2]),
        solver_counters: { steps: 30, closure_calls: 10, quant_closures: 6, cache_bypassed_quant: 4, max_depth: 4 },
        ir_proxies: { dict_lambda: 2, dict_apply: 6, max_dict_depth: 4 },
      },
    ],
    repeated_and_imports: [],
    solver_cases: [],
    runtime_matrix: [
      {
        depth: 2,
        profile: "release",
        iterations: 200,
        ir_proxies: {
          B: {
            dict_lambda: 2,
            dict_apply: 6,
            dict_super: 6,
            dict_instance_with_args: 4,
            dict_instance_const: 2,
            dict_field: 0,
            expr_dicts_sites: 5,
            expr_method_sites: 2,
            expr_lambda_sites: 3,
            max_dict_depth: 4,
          },
        },
        targets: {
          wasm: {
            B: {
              status: "unsupported",
              error_codes: ["FLICK-P012"],
              reason: "Wasm seed cannot lower runtime class dictionaries",
              build: { wall_ms: 15 },
            },
          },
          "js-rt": {
            B: {
              status: "ok",
              build: { wall_ms: 20, backend_ms: { generate_guest: 5 } },
              runtime: { cpu_min_ms: 12, wall_median_ms: 13, cpu_ns_per_iter: 60000 },
              output_bytes: { user_js_bytes: 1200, total_js_bytes: 8000 },
              direct_counters: { metric_kind: "unavailable", reason: "no js alloc counter" },
              codegen_proxies: { hoisted_dict_consts: 1, hoisted_direct_methods: 2, super_projections: 3, instance_dict_calls: 4, arrow_closures: 5 },
            },
          },
        },
      },
    ],
  };

  const md = formatMarkdownReport(mockReport);
  assert.match(md, /\*\*unsupported\*\* \(FLICK-P012\)/);
  assert.match(md, /unavailable/);
  assert.match(md, /#1977/);
  assert.match(md, /#1978/);
  assert.match(md, /#1979/);

  const cmp = compareReports(mockReport, { ...mockReport, config: "normalization" });
  assert.match(cmp, /baseline.*normalization/);
});

const vmFor = (flickPath) =>
  path.join(path.dirname(flickPath), process.platform === "win32" ? "flick-vm.exe" : "flick-vm");
const flickCandidates = process.env.FLICK_BIN
  ? [process.env.FLICK_BIN]
  : [
      path.join(root, "target/release/flick"),
      path.join(root, "target/e2e/flick"),
      path.join(root, "target/debug/flick"),
    ];
const flickCandidate = flickCandidates.find((p) => existsSync(p) && existsSync(vmFor(p))) ?? null;
const vmCandidate = flickCandidate ? vmFor(flickCandidate) : null;

test(
  "end-to-end smoke run verifies variants A/B/C/D, solver pass/missing/overlap, IR proxies, and backends",
  { skip: !flickCandidate || !vmCandidate },
  async () => {
    const report = await runSuite({
      flick: flickCandidate,
      vmRuntime: vmCandidate,
      smoke: true,
    });
    assert.equal(report.schema_version, 1);
    for (const v of VARIANTS) {
      assert.ok(report.compile_phases[v].cold.solver_counters.steps > 0, `expected solver steps for ${v}`);
      assert.ok(
        report.compile_phases[v].warm.module_cache.restored > 0,
        `expected warm module store reuse for ${v}`,
      );
    }
    // Variant B must exhibit non-zero quantified dictionary applications and solver cache bypasses.
    const d2B = report.depth_scaling.find((r) => r.depth === 2 && r.variant === "B");
    assert.equal(d2B.status, "ok");
    assert.ok(d2B.solver_counters.quant_applications > 0, "expected quantified applications in Variant B");
    assert.ok(d2B.ir_proxies.dict_apply > 0, "expected Dict::Apply nodes in Variant B IR");
    assert.ok(d2B.ir_proxies.dict_lambda > 0, "expected Dict::Lambda nodes in Variant B IR");

    // Variant C (concrete) must have zero Dict::Lambda / Dict::Apply in Checkout IR.
    const d2C = report.depth_scaling.find((r) => r.depth === 2 && r.variant === "C");
    assert.equal(d2C.status, "ok");
    assert.equal(d2C.ir_proxies.dict_apply, 0, "concrete Variant C should have zero Dict::Apply");

    // Solver pass/missing/overlap oracles all verified.
    for (const kind of ["pass", "missing", "overlap_quant", "overlap_global"]) {
      const row = report.solver_cases.find((r) => r.kind === kind && r.depth === 2);
      assert.ok(row && row.oracle_verified, `missing verified solver case ${kind}`);
    }

    // Runtime matrix verified on VM, JS, Go; Wasm either succeeds with oracle or explicitly reports unsupported.
    const rt = report.runtime_matrix[0];
    for (const target of ["vm", "js-rt", "go"]) {
      for (const v of VARIANTS) {
        assert.equal(rt.targets[target][v].status, "ok", `${target} ${v} must succeed`);
        assert.equal(rt.targets[target][v].oracle_verified, true, `${target} ${v} oracle must verify`);
      }
    }
    for (const v of VARIANTS) {
      const w = rt.targets.wasm[v];
      assert.ok(
        (w.status === "ok" && w.oracle_verified) || (w.status === "unsupported" && w.error_codes.includes("FLICK-P012")),
        `unexpected wasm outcome for ${v}: ${JSON.stringify(w)}`,
      );
    }
  },
);
