// Routes editor feature requests through the shared compiler worker so the
// playground loads only one `flick_wasm` instance and one stdlib initialization.
import { codeActions, semanticTokens, signatureHelp } from "./compiler.ts";
import type { Action, Signature, Tokens } from "./ide-worker.ts";

export type Operation =
  | { readonly action: "tokens"; readonly source: string }
  | { readonly action: "signature"; readonly source: string; readonly at: number }
  | { readonly action: "actions"; readonly source: string; readonly from: number; readonly to: number };

export type Request = Operation & { readonly id: number };
export type Result = Tokens | Signature | ReadonlyArray<Action> | null;
export type Reply = { readonly id: number; readonly result: Result } | { readonly id: number; readonly error: string };

/** Asks the compiler worker for editor `operation`; rejects when it fails or `signal` aborts. */
export const request = (operation: Operation, signal?: AbortSignal): Promise<Result> => {
  switch (operation.action) {
    case "tokens":
      return semanticTokens(operation.source, signal);
    case "signature":
      return signatureHelp(operation.source, operation.at, signal);
    case "actions":
      return codeActions(operation.source, operation.from, operation.to, signal);
  }
};
