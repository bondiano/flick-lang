import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import type { Namespace } from "../src/playground/loader.ts";
import { createJsReplRuntime } from "../src/repl/js-runtime.ts";
import type { CompiledPhrasePayload, WireValue } from "../src/repl/protocol.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");

const toDataUrl = (code: string): string =>
  `data:text/javascript;base64,${Buffer.from(code, "utf8").toString("base64")}`;

const loadNodeRuntimePackage = async (spec: string): Promise<Namespace> => {
  if (spec.startsWith("@flick-lang/runtime")) {
    return (await import(spec)) as Namespace;
  }
  throw new Error(`unexpected test package ${spec}`);
};

test("compiled wasm ReplSession + ReplVmSession + js-runtime print identical `value : Type` output", async (t) => {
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

  // Phrase 1: define a function `double`
  const p1 = JSON.parse(session.submit("let double n = n * 2")) as {
    ok: boolean;
    phrase: { index: number; module: string };
    vm: { module: string; entries: ReadonlyArray<unknown>; root: unknown; memory_ir_cbor_b64: string };
    js: CompiledPhrasePayload["js"];
  };
  assert.equal(p1.ok, true);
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
    js: p1.js,
  });
  assert.equal(jsDecl.kind, "declaration");

  // Phrase 2: call `double 21` and assert BOTH VM and JS produce byte-identical `42 : Int`!
  const p2 = JSON.parse(session.submit("double 21")) as {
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
    js: CompiledPhrasePayload["js"];
  };
  assert.equal(p2.ok, true);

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
    js: p2.js,
  });
  assert.equal(jsOutcome.kind, "value");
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
