// Isolated playground Flick VM runner worker (#2541).
// Lazy-loads `flick_vm_wasm.js` ONLY when a whole-program VM run is triggered
// (never imported on the main thread or in `compiler.worker.ts`, and never
// downloads or references LLVM). Every run creates a fresh sandboxed `VmSession`
// with reset heap, timers, output, and capabilities, steps cooperatively in
// bounded fuel slices so Stop/cancel unwinds cleanly, and ignores stale replies.

export interface VmRunLimits {
  readonly fuel?: number;
  readonly heapBytes?: number;
  readonly wallTimeMs?: number;
  readonly maxStackDepth?: number;
  readonly sliceFuel?: number;
  readonly yieldIntervalMs?: number;
  readonly capabilities?: ReadonlyArray<string>;
  readonly native?: boolean;
}

export interface VmRunRequest {
  readonly action: "run";
  readonly revision: number;
  readonly blob: ArrayBuffer;
  readonly module: string;
  readonly entry: string;
  readonly rootModule: string | null;
  readonly rootName: string | null;
  readonly mode: "main" | "tests";
  readonly filter?: string;
  readonly limits?: VmRunLimits;
}

export interface VmCancelRequest {
  readonly action: "cancel";
  readonly revision: number;
}

export type VmRunnerRequest = VmRunRequest | VmCancelRequest;

export type VmRunnerReply =
  | { readonly revision: number; readonly stream: "stdout"; readonly text: string }
  | { readonly revision: number; readonly stream: "stderr"; readonly text: string }
  | { readonly revision: number; readonly stream: "done"; readonly status: string; readonly detail: string };

export interface VmHostCallbacks {
  readonly writeStdout: (text: string) => void;
  readonly writeStderr: (text: string) => void;
  readonly currentTimeMillis: () => number;
  readonly currentTimeNanos: () => number;
  readonly monotonicTimeNanos: () => number;
  readonly randomNext: () => number;
}

export interface VmSessionHandle {
  set_host_callbacks(callbacks: VmHostCallbacks): void;
  load_program_cbor(cbor: Uint8Array, rootModule?: string, rootName?: string): void;
  start_eval(module: string, name: string, mainProtocol: boolean): string;
  step(fuel: number): string;
  abandon(): string;
  has_active_eval(): boolean;
  run_loaded_test_suite(
    module: string,
    name: string,
    seed: number,
    fuelPerTest: number,
    skipGroupsJson?: string,
    filter?: string,
  ): string;
  shutdown(): void;
  free(): void;
}

export interface VmRuntimeModule {
  readonly VmSession: new (configJson?: string) => VmSessionHandle;
}

interface VmEvalOutcomeJson {
  readonly kind: string;
  readonly rendered?: string;
  readonly stdout?: string;
  readonly effect?: string;
  readonly op?: string;
  readonly capability?: string;
  readonly binding?: string;
  readonly span?: { readonly file: number; readonly start: number; readonly end: number } | null;
  readonly limit?: string;
  readonly message?: string;
}

interface VmStepOutcomeJson {
  readonly status: "yielded" | "completed" | "limitExceeded" | "faulted";
  readonly fuelUsed?: number;
  readonly outcome?: VmEvalOutcomeJson;
  readonly limit?: string;
  readonly message?: string;
  readonly stdout?: string;
  readonly stderr?: string;
}

interface VmTestCaseJson {
  readonly name: string;
  readonly place?: string;
  readonly passed: boolean;
  readonly skipped: boolean;
  readonly message?: string;
}

const DEFAULT_FUEL = 100_000_000;
const DEFAULT_HEAP_BYTES = 32 * 1024 * 1024;
const DEFAULT_WALL_TIME_MS = 10_000;
const DEFAULT_MAX_STACK_DEPTH = 512;
const DEFAULT_STEP_FUEL_SLICE = 50_000;
const DEFAULT_YIELD_INTERVAL_MS = 8;
const DEFAULT_TEST_FUEL = 5_000_000;

const browserRandomNext = (): number => {
  if (typeof crypto !== "undefined" && typeof crypto.getRandomValues === "function") {
    const words = new Uint32Array(2);
    crypto.getRandomValues(words);
    const hi = (words[0] ?? 0) >>> 5;
    const lo = (words[1] ?? 0) >>> 6;
    return (hi * 67108864 + lo) / 2 ** 53;
  }
  return Math.random();
};

const browserMonotonicNanos = (): number => {
  const ms =
    typeof performance !== "undefined" && typeof performance.now === "function"
      ? performance.now()
      : Date.now();
  return Math.max(0, Math.floor(ms * 1_000_000));
};

const formatError = (error: unknown): string =>
  error instanceof Error ? error.message : String(error);

const mapEvalOutcome = (outcome: VmEvalOutcomeJson): { readonly status: string; readonly detail: string } => {
  switch (outcome.kind) {
    case "value":
    case "declaration":
      return { status: "exit", detail: "0" };
    case "typedError":
      return { status: "failure", detail: outcome.rendered ?? "Unhandled typed error" };
    case "unhandledEffect":
      return {
        status: "failure",
        detail: `Unhandled effect ${outcome.effect ?? "unknown"}.${outcome.op ?? "unknown"}`,
      };
    case "interrupted":
      return { status: "stopped", detail: "" };
    case "capabilityDenied":
      return {
        status: "failure",
        detail: `Capability denied (${outcome.capability ?? "unknown"}): ${outcome.binding ?? "unknown"}`,
      };
    case "limitExceeded":
      if (outcome.limit === "wall_time") return { status: "timeout", detail: "" };
      return {
        status: "failure",
        detail: `VM limit exceeded (${outcome.limit ?? "limit"}): ${outcome.message ?? "resource limit reached"}`,
      };
    default:
      return { status: "failure", detail: outcome.message ?? "VM execution faulted" };
  }
};

const formatTestSuiteOutput = (
  cases: ReadonlyArray<VmTestCaseJson>,
): { readonly text: string; readonly failed: number } => {
  const lines: Array<string> = [];
  let passed = 0;
  let failed = 0;
  let skipped = 0;
  for (const tc of cases) {
    if (tc.skipped) {
      skipped += 1;
      lines.push(`  - ${tc.name}`);
    } else if (tc.passed) {
      passed += 1;
      lines.push(`  ✓ ${tc.name}`);
    } else {
      failed += 1;
      lines.push(`  ✗ ${tc.name}`);
      if (tc.place) lines.push(`    at ${tc.place}`);
      if (tc.message) {
        for (const msgLine of tc.message.split("\n")) {
          lines.push(`    ${msgLine}`);
        }
      }
    }
  }
  const summaryParts: Array<string> = [];
  if (passed > 0) summaryParts.push(`${passed} passed`);
  if (failed > 0) summaryParts.push(`${failed} failed`);
  if (skipped > 0) summaryParts.push(`${skipped} skipped`);
  const summary = summaryParts.length > 0 ? summaryParts.join(", ") : "0 tests";
  lines.push("");
  lines.push(`  Tests  ${summary} (${cases.length} total)`);
  lines.push("");
  return { text: lines.join("\n"), failed };
};

export interface VmRunnerController {
  handleMessage(request: VmRunnerRequest): void;
  dispose(): void;
}

/**
 * Creates a stateful single-worker VM execution controller.
 * Exported so Node tests can verify real `flick-vm-wasm` cooperative stepping,
 * cancellation, reset isolation, and stale-revision handling directly.
 */
export const createVmRunner = (
  loadRuntime: () => Promise<VmRuntimeModule>,
  post: (reply: VmRunnerReply) => void,
): VmRunnerController => {
  let latestRevision = 0;
  let cancelledRevision = 0;
  let yieldTimer: ReturnType<typeof setTimeout> | undefined;
  let wakeYield: (() => void) | undefined;
  let queue: Promise<void> = Promise.resolve();

  const clearYieldTimer = (): void => {
    if (yieldTimer !== undefined) {
      clearTimeout(yieldTimer);
      yieldTimer = undefined;
    }
    const wake = wakeYield;
    wakeYield = undefined;
    wake?.();
  };

  const yieldTurn = (): Promise<void> =>
    new Promise((resolve) => {
      wakeYield = resolve;
      yieldTimer = setTimeout(() => {
        yieldTimer = undefined;
        wakeYield = undefined;
        resolve();
      }, 0);
    });

  const isStaleOrCancelled = (revision: number): boolean =>
    revision !== latestRevision || revision <= cancelledRevision;

  const emitReply = (reply: VmRunnerReply): void => {
    if (reply.revision !== latestRevision) return;
    post(reply);
  };

  const executeRun = async (req: VmRunRequest): Promise<void> => {
    if (isStaleOrCancelled(req.revision)) {
      if (req.revision === latestRevision) {
        emitReply({ revision: req.revision, stream: "done", status: "stopped", detail: "" });
      }
      return;
    }

    let runtime: VmRuntimeModule;
    try {
      runtime = await loadRuntime();
    } catch (error) {
      emitReply({
        revision: req.revision,
        stream: "done",
        status: "failure",
        detail: `Failed to load Flick VM runtime: ${formatError(error)}`,
      });
      return;
    }

    if (isStaleOrCancelled(req.revision)) {
      if (req.revision === latestRevision) {
        emitReply({ revision: req.revision, stream: "done", status: "stopped", detail: "" });
      }
      return;
    }

    const limits = req.limits;
    const config = {
      preset: "untrusted",
      capabilities: [...(limits?.capabilities ?? ["clock", "random", "env"])],
      hostMode: "live",
      fuel: limits?.fuel ?? DEFAULT_FUEL,
      heapBytes: limits?.heapBytes ?? DEFAULT_HEAP_BYTES,
      wallTimeMs: limits?.wallTimeMs ?? DEFAULT_WALL_TIME_MS,
      maxStackDepth: limits?.maxStackDepth ?? DEFAULT_MAX_STACK_DEPTH,
      native: limits?.native ?? true,
    };

    let session: VmSessionHandle | undefined;
    let streamedStdoutLen = 0;
    let streamedStderrLen = 0;

    const flushTail = (stdout?: string, stderr?: string): void => {
      if (stdout !== undefined && stdout.length > streamedStdoutLen) {
        const tail = stdout.slice(streamedStdoutLen);
        streamedStdoutLen = stdout.length;
        emitReply({ revision: req.revision, stream: "stdout", text: tail });
      }
      if (stderr !== undefined && stderr.length > streamedStderrLen) {
        const tail = stderr.slice(streamedStderrLen);
        streamedStderrLen = stderr.length;
        emitReply({ revision: req.revision, stream: "stderr", text: tail });
      }
    };

    try {
      session = new runtime.VmSession(JSON.stringify(config));
      session.set_host_callbacks({
        writeStdout(text: string) {
          streamedStdoutLen += text.length;
          emitReply({ revision: req.revision, stream: "stdout", text });
        },
        writeStderr(text: string) {
          streamedStderrLen += text.length;
          emitReply({ revision: req.revision, stream: "stderr", text });
        },
        currentTimeMillis: () => Date.now(),
        currentTimeNanos: () => Date.now() * 1_000_000,
        monotonicTimeNanos: browserMonotonicNanos,
        randomNext: browserRandomNext,
      });

      const cbor = new Uint8Array(req.blob);
      session.load_program_cbor(cbor, req.rootModule ?? undefined, req.rootName ?? undefined);

      if (req.mode === "tests") {
        const fuelPerTest = Math.min(limits?.fuel ?? DEFAULT_TEST_FUEL, 0xffff_ffff);
        const rawCases = JSON.parse(
          session.run_loaded_test_suite(
            req.module,
            req.entry,
            0,
            fuelPerTest,
            undefined,
            req.filter && req.filter.length > 0 ? req.filter : undefined,
          ),
        ) as Array<VmTestCaseJson>;
        if (isStaleOrCancelled(req.revision)) {
          if (req.revision === latestRevision) {
            emitReply({ revision: req.revision, stream: "done", status: "stopped", detail: "" });
          }
          return;
        }
        const formatted = formatTestSuiteOutput(rawCases);
        emitReply({ revision: req.revision, stream: "stdout", text: formatted.text });
        emitReply({
          revision: req.revision,
          stream: "done",
          status: "exit",
          detail: formatted.failed > 0 ? "1" : "0",
        });
        return;
      }

      const started = JSON.parse(session.start_eval(req.module, req.entry, true)) as {
        readonly ok: boolean;
        readonly outcome?: VmEvalOutcomeJson;
      };
      if (!started.ok) {
        const outcome = started.outcome ?? { kind: "fault", message: "failed to start VM evaluation" };
        flushTail(outcome.stdout);
        const mapped = mapEvalOutcome(outcome);
        emitReply({ revision: req.revision, stream: "done", ...mapped });
        return;
      }

      const sliceFuel = limits?.sliceFuel ?? DEFAULT_STEP_FUEL_SLICE;
      const yieldIntervalMs = limits?.yieldIntervalMs ?? DEFAULT_YIELD_INTERVAL_MS;
      let lastYieldMs = performance.now();

      while (true) {
        if (isStaleOrCancelled(req.revision)) {
          const abandoned = JSON.parse(session.abandon()) as VmEvalOutcomeJson;
          flushTail(abandoned.stdout);
          if (req.revision === latestRevision) {
            emitReply({ revision: req.revision, stream: "done", status: "stopped", detail: "" });
          }
          return;
        }
        const stepped = JSON.parse(session.step(sliceFuel)) as VmStepOutcomeJson;
        if (stepped.status === "yielded") {
          const now = performance.now();
          if (now - lastYieldMs >= yieldIntervalMs) {
            await yieldTurn();
            lastYieldMs = performance.now();
          }
          continue;
        }
        if (stepped.status === "completed" && stepped.outcome !== undefined) {
          flushTail(stepped.outcome.stdout);
          const mapped = mapEvalOutcome(stepped.outcome);
          emitReply({ revision: req.revision, stream: "done", ...mapped });
          return;
        }
        if (stepped.status === "limitExceeded") {
          flushTail(stepped.stdout, stepped.stderr);
          if (stepped.limit === "wall_time") {
            emitReply({ revision: req.revision, stream: "done", status: "timeout", detail: "" });
          } else {
            emitReply({
              revision: req.revision,
              stream: "done",
              status: "failure",
              detail: `VM limit exceeded (${stepped.limit ?? "limit"}): ${stepped.message ?? "resource limit reached"}`,
            });
          }
          return;
        }
        flushTail(stepped.stdout, stepped.stderr);
        emitReply({
          revision: req.revision,
          stream: "done",
          status: "failure",
          detail: stepped.message ?? "VM execution faulted",
        });
        return;
      }
    } catch (error) {
      emitReply({
        revision: req.revision,
        stream: "done",
        status: "failure",
        detail: formatError(error),
      });
    } finally {
      clearYieldTimer();
      if (session !== undefined) {
        try {
          if (session.has_active_eval()) session.abandon();
        } catch {
          // best-effort unwind before shutdown
        }
        try {
          session.shutdown();
        } catch {
          // best-effort shutdown before freeing wasm handle
        }
        try {
          session.free();
        } catch {
          // wasm handle already released
        }
      }
    }
  };

  return {
    handleMessage(request: VmRunnerRequest): void {
      if (request.action === "cancel") {
        if (request.revision > cancelledRevision) cancelledRevision = request.revision;
        clearYieldTimer();
        return;
      }
      if (request.revision <= latestRevision) return;
      latestRevision = request.revision;
      clearYieldTimer();
      queue = queue.then(() => executeRun(request));
    },
    dispose(): void {
      cancelledRevision = Math.max(cancelledRevision, latestRevision + 1);
      clearYieldTimer();
    },
  };
};

let runtimePromise: Promise<VmRuntimeModule> | undefined;

const loadBrowserVmRuntime = (): Promise<VmRuntimeModule> => {
  runtimePromise ??= import("./wasm/flick_vm_wasm.js")
    .then(async (mod) => {
      await mod.default();
      return { VmSession: mod.VmSession as unknown as VmRuntimeModule["VmSession"] };
    })
    .catch((error) => {
      runtimePromise = undefined;
      throw error;
    });
  return runtimePromise;
};

if (typeof self !== "undefined" && typeof self.postMessage === "function") {
  const runner = createVmRunner(loadBrowserVmRuntime, (reply) => {
    self.postMessage(reply);
  });
  self.onmessage = (event: MessageEvent<VmRunnerRequest>): void => {
    runner.handleMessage(event.data);
  };
  self.onmessageerror = (): void => {
    self.postMessage({
      revision: 0,
      stream: "done",
      status: "failure",
      detail: "VM runner worker received an unreadable message",
    } satisfies VmRunnerReply);
  };
}
