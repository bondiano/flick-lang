import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import type { CompiledJsRequest } from "../src/playground/component-types.ts";
import { createJsReplRuntime } from "../src/repl/js-runtime.ts";
import type { CompiledPhrasePayload, JsChunkPayload } from "../src/repl/protocol.ts";
import { emittedBuiltinModules } from "../src/repl/session-host.ts";
import { createJsPhraseResolver, loadNodeRuntimePackage, toDataUrl } from "./helpers/repl-wasm.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");

test("compiled wasm32 ReplSession JS delegation confirms emitted builtins across phrases and avoids stale :time cache", async (t) => {
  const compilerJs = path.join(repo, "docs/src/playground/wasm/flick_wasm.js");
  const compilerWasm = path.join(repo, "docs/src/playground/wasm/flick_wasm_bg.wasm");
  if (!existsSync(compilerJs) || !existsSync(compilerWasm)) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }

  const emitChunk = await createJsPhraseResolver(repo);

  const compilerMod = (await import(compilerJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplSession: new () => {
      submit_with_engine(input: string, engine: string): string;
      compile_measure_with_engine(expr: string, engine: string): string;
      confirm_js_builtins?: (namesJson: string) => void;
      reset(): void;
    };
    format_repl_value: (json: string, displayType: string | undefined, width: number | undefined) => string;
  };
  await compilerMod.default(readFileSync(compilerWasm));

  const runJsPhrase = async (
    session: InstanceType<typeof compilerMod.ReplSession>,
    rt: ReturnType<typeof createJsReplRuntime>,
    source: string,
  ): Promise<string> => {
    const raw = JSON.parse(session.submit_with_engine(source, "js")) as {
      ok: boolean;
      phrase: {
        index: number;
        module: string;
        is_task: boolean;
        display_type: string | null;
        err_type: string | null;
        show_fn: string | null;
        type_descriptor: CompiledPhrasePayload["type_descriptor"];
        let_bang?: { binders: ReadonlyArray<string>; binder_types?: CompiledPhrasePayload["let_bang_binder_types"] } | null;
      };
      js: JsChunkPayload | null;
      js_request?: CompiledJsRequest | null;
    };
    assert.equal(raw.ok, true, `submit failed for ${source}`);
    const chunk = await emitChunk(raw.js, raw.js_request);
    const out = await rt.evalChunk({
      kind: raw.phrase.let_bang != null ? "let_bang" : "expression",
      index: raw.phrase.index,
      module: raw.phrase.module,
      source,
      is_task: raw.phrase.is_task,
      display_type: raw.phrase.display_type,
      err_type: raw.phrase.err_type,
      show_fn: raw.phrase.show_fn,
      type_descriptor: raw.phrase.type_descriptor,
      let_bang_binders: raw.phrase.let_bang?.binders ?? [],
      let_bang_binder_types: raw.phrase.let_bang?.binder_types ?? [],
      js: chunk,
    });
    assert.equal(out.kind, "value", `expected value for ${source}, got ${JSON.stringify(out)}`);
    const confirmed = emittedBuiltinModules(chunk.builtins);
    if (confirmed.length > 0) {
      session.confirm_js_builtins?.(JSON.stringify(confirmed));
    }
    return compilerMod.format_repl_value(JSON.stringify(out.wireValue), out.displayType ?? undefined, 80);
  };

  // Regression 1: `List.map (* 2) [1, 2, 3]` followed by `show 42` must not fail with missing Instances.js.
  {
    const session = new compilerMod.ReplSession();
    const rt = createJsReplRuntime({ loadPackage: loadNodeRuntimePackage, toModuleUrl: toDataUrl });
    assert.equal(await runJsPhrase(session, rt, "List.map (* 2) [1, 2, 3]"), "[2, 4, 6] : List Int");
    assert.equal(await runJsPhrase(session, rt, "show 42"), '"42" : String');
    await rt.reset();
  }

  // Regression 2: `Some 1` followed by `Option.with_default 0 (Some 1)` must not fail with missing Option.js.
  {
    const session = new compilerMod.ReplSession();
    const rt = createJsReplRuntime({ loadPackage: loadNodeRuntimePackage, toModuleUrl: toDataUrl });
    assert.equal(await runJsPhrase(session, rt, "Some 1"), "Some 1 : (Option Int)^{none}");
    assert.equal(await runJsPhrase(session, rt, "Option.with_default 0 (Some 1)"), "1 : Int");
    await rt.reset();
  }

  // Regression 3: Repeated `:time` calls (`10 + 1`, `20 + 2`) followed by `30 + 3` must not return stale values.
  {
    const session = new compilerMod.ReplSession();
    const rt = createJsReplRuntime({ loadPackage: loadNodeRuntimePackage, toModuleUrl: toDataUrl });
    const runMeasure = async (expr: string): Promise<string> => {
      const raw = JSON.parse(session.compile_measure_with_engine(expr, "js")) as {
        ok: boolean;
        phrase: {
          module: string;
          is_task: boolean;
          display_type: string | null;
          err_type: string | null;
          type_descriptor: CompiledPhrasePayload["type_descriptor"];
        };
        js: JsChunkPayload | null;
        js_request?: CompiledJsRequest | null;
      };
      assert.equal(raw.ok, true, `compile_measure failed for ${expr}`);
      const chunk = await emitChunk(raw.js, raw.js_request);
      const out = await rt.evalChunk(
        {
          kind: "expression",
          index: 0,
          module: raw.phrase.module,
          source: expr,
          is_task: raw.phrase.is_task,
          display_type: raw.phrase.display_type,
          err_type: raw.phrase.err_type,
          show_fn: null,
          type_descriptor: raw.phrase.type_descriptor,
          let_bang_binders: [],
          let_bang_binder_types: [],
          js: chunk,
        },
        undefined,
        { ephemeral: true },
      );
      assert.equal(out.kind, "value");
      return compilerMod.format_repl_value(JSON.stringify(out.wireValue), out.displayType ?? undefined, 80);
    };

    assert.equal(await runMeasure("10 + 1"), "11 : Int");
    assert.equal(await runMeasure("20 + 2"), "22 : Int");
    assert.equal(await runJsPhrase(session, rt, "30 + 3"), "33 : Int");
    await rt.reset();
  }
});
