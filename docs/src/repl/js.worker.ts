// Dedicated Web Worker (#1029) running a persistent `rt` JS REPL session
// behind `:backend js`. Reuses `docs/src/playground/runtime.ts` package loading
// and `docs/src/playground/loader.ts` linking without forking the runtime.

import { loadRuntimePackage } from "../playground/runtime.ts";
import { createJsReplRuntime } from "./js-runtime.ts";
import type { JsWorkerEvent, JsWorkerRequest } from "./protocol.ts";

const post = (event: JsWorkerEvent): void => {
  postMessage(event);
};

const runtime = createJsReplRuntime({
  loadPackage: loadRuntimePackage,
  toModuleUrl: (code) => URL.createObjectURL(new Blob([code], { type: "text/javascript" })),
  revokeUrl: (url) => URL.revokeObjectURL(url),
  onStdout: (text) => post({ stream: "stdout", text }),
  onStderr: (text) => post({ stream: "stderr", text }),
});

const dispatch = async (req: JsWorkerRequest): Promise<unknown> => {
  switch (req.action) {
    case "init":
      return { ready: true };
    case "eval_chunk":
      return runtime.evalChunk(
        req.compiled,
        req.limits,
        req.ephemeral === true ? { ephemeral: true } : undefined,
      );
    case "interrupt":
      runtime.interrupt();
      return { signaled: true };
    case "reset":
      await runtime.reset();
      return { reset: true };
  }
};

onmessage = (event: MessageEvent<JsWorkerRequest>): void => {
  const req = event.data;
  if (req.action === "interrupt") {
    runtime.interrupt();
    post({ id: req.id, ok: true, result: { signaled: true } });
    return;
  }
  void dispatch(req).then(
    (result) => post({ id: req.id, ok: true, result }),
    (error: unknown) => {
      const message = error instanceof Error ? (error.stack ?? error.message) : String(error);
      post({ id: req.id, ok: false, error: message });
    },
  );
};
