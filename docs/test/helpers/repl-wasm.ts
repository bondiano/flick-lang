import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";

import {
  BackendComponent,
  base64ToBytes,
  type BackendPin,
} from "../../src/playground/backend-component.ts";
import type { CompiledJsRequest } from "../../src/playground/component-types.ts";
import type { Namespace } from "../../src/playground/loader.ts";
import type { JsChunkPayload } from "../../src/repl/protocol.ts";

export const toDataUrl = (code: string): string =>
  `data:text/javascript;base64,${Buffer.from(code, "utf8").toString("base64")}`;

export const loadNodeRuntimePackage = async (spec: string): Promise<Namespace> => {
  if (spec.startsWith("@flick-lang/runtime")) {
    return (await import(spec)) as Namespace;
  }
  throw new Error(`unexpected test package ${spec}`);
};

export const createJsPhraseResolver = async (repo: string) => {
  const componentBytes = new Uint8Array(readFileSync(path.join(repo, "backends/js/package/component.wasm")));
  const componentPin = JSON.parse(
    readFileSync(path.join(repo, "backends/js/package/backend.json"), "utf8"),
  ) as BackendPin;
  const backend = await BackendComponent.load(componentBytes, componentPin);
  const decoder = new TextDecoder("utf-8", { fatal: true });

  return async (
    js: JsChunkPayload | null,
    jsRequest: CompiledJsRequest | null | undefined,
  ): Promise<JsChunkPayload> => {
    if (js !== null) return js;
    assert.ok(jsRequest != null, "expected either inline js or js_request");
    const emitted = await backend.emitPhrase({
      backend: jsRequest.backend,
      phrase_id: jsRequest.phrase_id,
      module: jsRequest.module,
      kind: jsRequest.kind,
      entry: jsRequest.entry,
      is_task: jsRequest.is_task,
      show_entry: jsRequest.show_entry,
      exports: jsRequest.exports,
      program: base64ToBytes(jsRequest.program_b64),
      prior_phrases: jsRequest.prior_phrases.map((prior) => ({
        id: prior.id,
        module: prior.module,
        exports: prior.exports,
        artifact_path: prior.artifact_path,
        interface: new Uint8Array(0),
      })),
      options: jsRequest.options,
    });
    assert.equal(emitted.ok, true, `emitPhrase failed: ${JSON.stringify(emitted)}`);
    let code = "";
    const builtins: Record<string, string> = {};
    for (const artifact of emitted.value.artifacts) {
      if (artifact.path === emitted.value.entry_artifact) {
        code = decoder.decode(artifact.bytes);
      } else if (artifact.kind === "Source") {
        builtins[artifact.path] = decoder.decode(artifact.bytes);
      }
    }
    return {
      module: jsRequest.module,
      path: emitted.value.entry_artifact,
      code,
      imports: [],
      entry_symbol: emitted.value.entry_symbol,
      builtins,
    };
  };
};
