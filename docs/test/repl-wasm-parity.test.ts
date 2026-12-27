import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import type { CompiledJsRequest } from "../src/playground/component-types.ts";
import { createJsReplRuntime } from "../src/repl/js-runtime.ts";
import type { CompiledPhrasePayload, JsChunkPayload, WireValue } from "../src/repl/protocol.ts";
import { emittedBuiltinModules } from "../src/repl/session-host.ts";
import { createJsPhraseResolver, loadNodeRuntimePackage, toDataUrl } from "./helpers/repl-wasm.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");

test("compiled wasm ReplSession + ReplVmSession + js-runtime print identical `value : Type` output", async (t) => {
  const compilerJs = path.join(repo, "docs/src/playground/wasm/flick_wasm.js");
  const compilerWasm = path.join(repo, "docs/src/playground/wasm/flick_wasm_bg.wasm");
  const vmJs = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm.js");
  const vmWasm = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm_bg.wasm");
  if (!existsSync(compilerJs) || !existsSync(vmJs)) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  const resolveJs = await createJsPhraseResolver(repo);

  const compilerMod = (await import(compilerJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplSession: new () => {
      submit(input: string): string;
      submit_with_engine(input: string, engine: string): string;
      confirm_js_builtins?: (namesJson: string) => void;
      reset(): void;
    };
    format_repl_value: (json: string, displayType: string | undefined, width: number | undefined) => string;
  };
  const vmMod = (await import(vmJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplVmSession: new (cfg?: string) => {
      eval_declarations(cbor: string, mod: string, entries: string, root?: string): string;
      start_phrase(cbor: string, req: string): string;
      step_phrase(fuel: number): string;
      shutdown(): void;
    };
  };

  await compilerMod.default(readFileSync(compilerWasm));
  await vmMod.default(readFileSync(vmWasm));

  const session = new compilerMod.ReplSession();
  const vm = new vmMod.ReplVmSession();
  const jsRt = createJsReplRuntime({
    loadPackage: loadNodeRuntimePackage,
    toModuleUrl: toDataUrl,
  });

  // Default wasm32 submit runs in `"vm"` mode without preparing JS.
  const vmOnly = JSON.parse(session.submit("1 + 1")) as {
    ok: boolean;
    js: JsChunkPayload | null;
    js_request?: CompiledJsRequest | null;
  };
  assert.equal(vmOnly.ok, true);
  assert.equal(vmOnly.js, null);
  assert.equal(vmOnly.js_request ?? null, null);
  session.reset();

  // Phrase 1: define a function `double`
  const p1 = JSON.parse(session.submit_with_engine("let double n = n * 2", "both")) as {
    ok: boolean;
    phrase: { index: number; module: string };
    vm: { module: string; entries: ReadonlyArray<unknown>; root: unknown; memory_ir_cbor_b64: string };
    js: JsChunkPayload | null;
    js_request?: CompiledJsRequest | null;
  };
  assert.equal(p1.ok, true);
  const p1Js = await resolveJs(p1.js, p1.js_request);
  const vmDecl = JSON.parse(
    vm.eval_declarations(
      p1.vm.memory_ir_cbor_b64,
      p1.vm.module,
      JSON.stringify(p1.vm.entries),
      p1.vm.root == null ? undefined : JSON.stringify(p1.vm.root),
    ),
  ) as { kind: string };
  assert.equal(vmDecl.kind, "declaration");
  const jsDecl = await jsRt.evalChunk({
    kind: "declaration",
    index: p1.phrase.index,
    module: p1.phrase.module,
    source: "let double n = n * 2",
    is_task: false,
    display_type: null,
    err_type: null,
    show_fn: null,
    type_descriptor: null,
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: p1Js,
  });
  assert.equal(jsDecl.kind, "declaration");
  const p1Builtins = emittedBuiltinModules(p1Js.builtins);
  if (p1Builtins.length > 0) session.confirm_js_builtins?.(JSON.stringify(p1Builtins));

  // Phrase 2: call `double 21` and assert BOTH VM and JS produce byte-identical `42 : Int`!
  const p2 = JSON.parse(session.submit_with_engine("double 21", "both")) as {
    ok: boolean;
    phrase: {
      index: number;
      module: string;
      is_task: boolean;
      display_type: string | null;
      err_type: string | null;
      show_fn: string | null;
      type_descriptor: CompiledPhrasePayload["type_descriptor"];
    };
    vm: {
      module: string;
      entry: unknown;
      show_entry: unknown;
      root: unknown;
      memory_ir_cbor_b64: string;
    };
    js: JsChunkPayload | null;
    js_request?: CompiledJsRequest | null;
  };
  assert.equal(p2.ok, true);
  const p2Js = await resolveJs(p2.js, p2.js_request);

  const vmStart = JSON.parse(
    vm.start_phrase(
      p2.vm.memory_ir_cbor_b64,
      JSON.stringify({
        kind: "expression",
        module: p2.vm.module,
        entry: p2.vm.entry,
        show_entry: p2.vm.show_entry,
        root: p2.vm.root,
        await_task: p2.phrase.is_task,
        type_descriptor: p2.phrase.type_descriptor,
      }),
    ),
  ) as { ok: boolean };
  assert.equal(vmStart.ok, true);
  let vmOutcome: { kind: string; wireValue?: WireValue } | undefined;
  while (vmOutcome === undefined) {
    const step = JSON.parse(vm.step_phrase(50_000)) as {
      status: string;
      outcome?: { kind: string; wireValue?: WireValue };
    };
    if (step.status === "completed") vmOutcome = step.outcome;
  }
  assert.equal(vmOutcome.kind, "value");
  const vmFormatted = compilerMod.format_repl_value(
    JSON.stringify(vmOutcome.wireValue),
    p2.phrase.display_type ?? undefined,
    80,
  );

  const jsOutcome = await jsRt.evalChunk({
    kind: "expression",
    index: p2.phrase.index,
    module: p2.phrase.module,
    source: "double 21",
    is_task: p2.phrase.is_task,
    display_type: p2.phrase.display_type,
    err_type: p2.phrase.err_type,
    show_fn: p2.phrase.show_fn,
    type_descriptor: p2.phrase.type_descriptor,
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: p2Js,
  });
  assert.equal(jsOutcome.kind, "value");
  const p2Builtins = emittedBuiltinModules(p2Js.builtins);
  if (p2Builtins.length > 0) session.confirm_js_builtins?.(JSON.stringify(p2Builtins));
  const jsFormatted = compilerMod.format_repl_value(
    JSON.stringify(jsOutcome.wireValue),
    jsOutcome.displayType ?? undefined,
    80,
  );

  assert.equal(vmFormatted, "42 : Int");
  assert.equal(jsFormatted, vmFormatted);

  await jsRt.reset();
  vm.shutdown();
});

test("compiled wasm32 ReplSession filters CLI-only commands and measures :alloc on declared bindings", async (t) => {
  const compilerJs = path.join(repo, "docs/src/playground/wasm/flick_wasm.js");
  const compilerWasm = path.join(repo, "docs/src/playground/wasm/flick_wasm_bg.wasm");
  const vmJs = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm.js");
  const vmWasm = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm_bg.wasm");
  if (!existsSync(compilerJs) || !existsSync(vmJs)) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  const compilerMod = (await import(compilerJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplSession: new () => {
      submit(input: string): string;
      complete(input: string, at: number, dotted: boolean): string;
      compile_measure_with_engine(expr: string, engine: string): string;
    };
    format_repl_value: (json: string, displayType: string | undefined, width: number | undefined) => string;
  };
  const vmMod = (await import(vmJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplVmSession: new (cfg?: string) => {
      eval_declarations(cbor: string, mod: string, entries: string, root?: string): string;
      measure_alloc(cbor: string, req: string): string;
      shutdown(): void;
    };
  };

  await compilerMod.default(readFileSync(compilerWasm));
  await vmMod.default(readFileSync(vmWasm));

  const compiler = new compilerMod.ReplSession();
  const vm = new vmMod.ReplVmSession();

  // Command catalog in wasm32 only exposes browser-supported commands and backends.
  const commands = JSON.parse(compiler.complete(":", 1, false)) as ReadonlyArray<{
    readonly label: string;
  }>;
  const labels = new Set(commands.map((c) => c.label));
  for (const supported of [":alloc", ":time", ":search", ":ls", ":ir", ":bc", ":bytecode", ":b", ":fix!"]) {
    assert.ok(labels.has(supported), `expected wasm32 completion to include ${supported}`);
  }
  for (const cliOnly of [":load", ":save", ":tui", ":debug", ":go", ":quit", ":q", ":profile", ":bg"]) {
    assert.ok(!labels.has(cliOnly), `expected wasm32 completion to exclude CLI-only ${cliOnly}`);
  }

  const backends = JSON.parse(compiler.complete(":backend ", 9, false)) as ReadonlyArray<{
    readonly label: string;
  }>;
  assert.deepEqual(
    backends.map((b) => b.label),
    ["vm", "js"],
  );

  // Reproduces the exact user report: `let test = 10 - 10` followed by `:alloc test`.
  const p1 = JSON.parse(compiler.submit("let test = 10 - 10")) as {
    ok: boolean;
    vm: { module: string; entries: unknown; root: unknown; memory_ir_cbor_b64: string };
  };
  assert.equal(p1.ok, true);
  const d1 = JSON.parse(
    vm.eval_declarations(
      p1.vm.memory_ir_cbor_b64,
      p1.vm.module,
      JSON.stringify(p1.vm.entries),
      p1.vm.root == null ? undefined : JSON.stringify(p1.vm.root),
    ),
  ) as { kind: string };
  assert.equal(d1.kind, "declaration");

  const compiled = JSON.parse(compiler.compile_measure_with_engine("test", "vm")) as {
    ok: boolean;
    phrase: { is_task: boolean; display_type: string | null; type_descriptor: unknown };
    vm: { entry: unknown; root: unknown; memory_ir_cbor_b64: string };
  };
  assert.equal(compiled.ok, true);
  assert.equal(compiled.phrase.display_type, "Int");

  const measured = JSON.parse(
    vm.measure_alloc(
      compiled.vm.memory_ir_cbor_b64,
      JSON.stringify({
        entry: compiled.vm.entry,
        root: compiled.vm.root ?? null,
        await_task: compiled.phrase.is_task,
        type_descriptor: compiled.phrase.type_descriptor ?? null,
      }),
    ),
  ) as {
    outcome: { kind: string; wireValue?: WireValue };
    stats: { allocations: number; leaked_objects: number };
    leak_check_error: string | null;
  };
  assert.equal(measured.outcome.kind, "value");
  assert.equal(
    compilerMod.format_repl_value(JSON.stringify(measured.outcome.wireValue), compiled.phrase.display_type ?? undefined, 80),
    "0 : Int",
  );
  assert.equal(measured.stats.allocations, 0);
  assert.equal(measured.stats.leaked_objects, 0);
  assert.equal(measured.leak_check_error, null);

  vm.shutdown();
});

test("compiled wasm32 ReplVmSession runs browser WebAssembly loops/regions with guard-bailout parity and cleanup", async (t) => {
  const compilerJs = path.join(repo, "docs/src/playground/wasm/flick_wasm.js");
  const compilerWasm = path.join(repo, "docs/src/playground/wasm/flick_wasm_bg.wasm");
  const vmJs = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm.js");
  const vmWasm = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm_bg.wasm");
  if (!existsSync(compilerJs) || !existsSync(vmJs)) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  const compilerMod = (await import(compilerJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplSession: new () => { submit(input: string): string; reset(): void };
    format_repl_value: (json: string, displayType: string | undefined, width: number | undefined) => string;
  };
  const vmMod = (await import(vmJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    active_region_handles: () => number;
    ReplVmSession: new (cfg?: string) => {
      eval_declarations(cbor: string, mod: string, entries: string, root?: string): string;
      start_phrase(cbor: string, req: string): string;
      step_phrase(fuel: number): string;
      native_enabled(): boolean;
      set_native_enabled(enabled: boolean): void;
      set_force_region_guard_fail(enabled: boolean): void;
      region_stats(): string;
      shutdown(): void;
      free(): void;
    };
  };

  await compilerMod.default(readFileSync(compilerWasm));
  await vmMod.default(readFileSync(vmWasm));

  const compiler = new compilerMod.ReplSession();
  const vm = new vmMod.ReplVmSession(JSON.stringify({ fuel: 100_000_000, wallTimeMs: 30_000 }));
  assert.equal(vm.native_enabled(), true);

  interface SubmitJson {
    readonly ok: boolean;
    readonly phrase: {
      readonly expression?: boolean;
      readonly is_task?: boolean;
      readonly display_type?: string | null;
      readonly type_descriptor?: unknown;
    };
    readonly vm: {
      readonly module: string;
      readonly entries: ReadonlyArray<unknown>;
      readonly entry?: unknown;
      readonly show_entry?: unknown;
      readonly root?: unknown;
      readonly memory_ir_cbor_b64: string;
    };
  }
  interface RegionStatsJson {
    readonly enabled: boolean;
    readonly available: boolean;
    readonly forceGuardFail: boolean;
    readonly activeHandles: number;
    readonly lastCounters: {
      readonly nativeCalls: number;
      readonly loopBailouts: number;
      readonly regionCalls: number;
      readonly regionBailouts: number;
    } | null;
  }

  const evalDecl = (src: string): void => {
    const res = JSON.parse(compiler.submit(src)) as SubmitJson;
    assert.equal(res.ok, true, `declaration failed: ${src}`);
    const out = JSON.parse(
      vm.eval_declarations(
        res.vm.memory_ir_cbor_b64,
        res.vm.module,
        JSON.stringify(res.vm.entries),
        res.vm.root == null ? undefined : JSON.stringify(res.vm.root),
      ),
    ) as { readonly kind: string };
    assert.equal(out.kind, "declaration");
  };

  const evalExpr = (src: string): string => {
    const res = JSON.parse(compiler.submit(src)) as SubmitJson;
    assert.equal(res.ok, true, `expression failed: ${src}`);
    const started = JSON.parse(
      vm.start_phrase(
        res.vm.memory_ir_cbor_b64,
        JSON.stringify({
          kind: "expression",
          module: res.vm.module,
          entry: res.vm.entry,
          show_entry: res.vm.show_entry,
          root: res.vm.root,
          await_task: res.phrase.is_task ?? false,
          type_descriptor: res.phrase.type_descriptor ?? null,
        }),
      ),
    ) as { readonly ok: boolean };
    assert.equal(started.ok, true);
    let outcome: { readonly kind: string; readonly wireValue?: WireValue } | undefined;
    while (outcome === undefined) {
      const step = JSON.parse(vm.step_phrase(200_000)) as {
        readonly status: string;
        readonly outcome?: { readonly kind: string; readonly wireValue?: WireValue };
      };
      if (step.status === "completed") outcome = step.outcome;
      else if (step.status !== "yielded") throw new Error(`unexpected step: ${JSON.stringify(step)}`);
    }
    assert.equal(outcome.kind, "value");
    return compilerMod.format_repl_value(
      JSON.stringify(outcome.wireValue),
      res.phrase.display_type ?? undefined,
      80,
    );
  };

  // 1. Hot integer while loop executes via browser WebAssembly loop module.
  evalDecl(
    [
      "let sum_mod n =",
      "  let mut acc = 0",
      "  let mut i = n",
      "  while i > 0 do",
      "    acc = acc + i % 7",
      "    i = i - 1",
      "  acc",
    ].join("\n"),
  );
  const loopT2 = evalExpr("sum_mod 200000");
  const loopStats = JSON.parse(vm.region_stats()) as RegionStatsJson;
  assert.equal(loopStats.enabled, true);
  assert.equal(loopStats.available, true);
  assert.ok(
    loopStats.lastCounters !== null && loopStats.lastCounters.nativeCalls >= 1,
    `expected browser Wasm loop nativeCalls >= 1, got ${JSON.stringify(loopStats)}`,
  );
  assert.equal(loopStats.lastCounters.loopBailouts, 0);

  // Compare against the interpreted Engine (`native: false`).
  vm.set_native_enabled(false);
  assert.equal(vm.native_enabled(), false);
  const loopT1 = evalExpr("sum_mod 200000");
  assert.equal(loopT2, loopT1);

  // 2. Pure higher-order state/closure region + forced guard bailout replay.
  vm.set_native_enabled(true);
  evalDecl(
    [
      "let bind_s m k s =",
      "  let (a, s1) = m s",
      "  k a s1",
    ].join("\n"),
  );
  evalDecl("let inc_s s = (s, s + 3)");
  evalDecl("let add_s a s = (a + s, s)");
  evalDecl(
    [
      "let run_state init steps =",
      "  let step_fn = bind_s inc_s add_s",
      "  let mut i = 0",
      "  let mut st = init",
      "  let mut total = 0",
      "  while i < steps do",
      "    let (v, next_s) = step_fn st",
      "    total = total + v",
      "    st = next_s",
      "    i = i + 1",
      "  total + st",
    ].join("\n"),
  );
  // so many turns that the VM compiles the program while it runs
  const regionT2 = evalExpr("run_state 5 20000");
  const regionStats = JSON.parse(vm.region_stats()) as RegionStatsJson;
  assert.ok(
    regionStats.lastCounters !== null && regionStats.lastCounters.regionCalls >= 1,
    `expected browser Wasm pure regionCalls >= 1, got ${JSON.stringify(regionStats)}`,
  );
  assert.equal(regionStats.lastCounters.regionBailouts, 0);

  vm.set_force_region_guard_fail(true);
  const regionBailed = evalExpr("run_state 5 20000");
  const bailStats = JSON.parse(vm.region_stats()) as RegionStatsJson;
  assert.equal(regionBailed, regionT2);
  assert.equal(bailStats.forceGuardFail, true);
  assert.ok(
    bailStats.lastCounters !== null && bailStats.lastCounters.regionBailouts >= 1,
    `expected forced guard bailout >= 1, got ${JSON.stringify(bailStats)}`,
  );

  vm.shutdown();
  vm.free();
  assert.equal(vmMod.active_region_handles(), 0);
});
