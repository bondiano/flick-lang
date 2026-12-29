// JS worker message types for the browser REPL (#1029).

import type { CompiledPhrasePayload, PrintLimits } from "./protocol.ts";

export type JsWorkerOperation =
  | { readonly action: "init" }
  | {
      readonly action: "eval_chunk";
      readonly compiled: CompiledPhrasePayload;
      readonly limits?: PrintLimits | undefined;
      readonly ephemeral?: boolean | undefined;
    }
  | { readonly action: "interrupt" }
  | { readonly action: "reset" };

export type JsWorkerRequest = JsWorkerOperation & { readonly id: number };

export type JsWorkerEvent =
  | { readonly stream: "stdout" | "stderr"; readonly text: string }
  | { readonly id: number; readonly ok: true; readonly result: unknown }
  | { readonly id: number; readonly ok: false; readonly error: string };
