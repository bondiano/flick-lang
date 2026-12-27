import assert from "node:assert/strict";
import { test } from "node:test";

import type { BackendWorkerReply, BackendWorkerRequest } from "../src/playground/backend.worker.ts";
import type { Namespace } from "../src/playground/loader.ts";
import { buildValueDisplay, toDiagnosticViews } from "../src/repl/excerpt.ts";
import { createJsReplRuntime } from "../src/repl/js-runtime.ts";
import type {
  CompiledJsRequest,
  CompiledPhrasePayload,
  JsWorkerEvent,
  JsWorkerRequest,
  ReplEvalOutcome,
  SubmitResult,
  VmWorkerEvent,
  VmWorkerRequest,
  WireValue,
} from "../src/repl/protocol.ts";
import { ReplSessionHost, emittedBuiltinModules, type WorkerPort } from "../src/repl/session-host.ts";
import { formatWireValue, isPlainData, wireValueToFlickLiteral } from "../src/repl/value.ts";

const toDataUrl = (code: string): string =>
  `data:text/javascript;base64,${Buffer.from(code, "utf8").toString("base64")}`;

const loadNodeRuntimePackage = async (spec: string): Promise<Namespace> => {
  if (spec.startsWith("@flick-lang/runtime")) {
    return (await import(spec)) as Namespace;
  }
  throw new Error(`unexpected test package ${spec}`);
};

test("WireValue plain-data classifier and Flick literal serializer enforce #1016 policy", () => {
  const plainCases: ReadonlyArray<readonly [WireValue, string]> = [
    [{ kind: "unit" }, "()"],
    [{ kind: "bool", value: true }, "true"],
    [{ kind: "number", text: "1700000000000.0" }, "1700000000000.0"],
    [{ kind: "string", value: 'hi\n"there"' }, '"hi\\n\\"there\\""'],
    [
      { kind: "list", items: [{ kind: "number", text: "1" }, { kind: "number", text: "2" }], truncated: 0 },
      "[1, 2]",
    ],
    [
      { kind: "tuple", items: [{ kind: "number", text: "1" }, { kind: "string", value: "a" }] },
      '(1, "a")',
    ],
    [
      {
        kind: "record",
        fields: [
          ["x", { kind: "number", text: "10" }],
          ["ok", { kind: "bool", value: false }],
        ],
        truncated: 0,
      },
      "{ x = 10; ok = false }",
    ],
    [
      {
        kind: "record",
        fields: [
          [
            "x",
            {
              kind: "record",
              fields: [
                ["a", { kind: "number", text: "1" }],
                ["b", { kind: "number", text: "2" }],
              ],
              truncated: 0,
            },
          ],
          ["y", { kind: "number", text: "3" }],
        ],
        truncated: 0,
      },
      "{ x = { a = 1; b = 2 }; y = 3 }",
    ],
    [
      {
        kind: "constructor",
        name: "Some",
        fields: [{ kind: "constructor", name: "Ok", fields: [{ kind: "number", text: "-3" }] }],
      },
      "Some (Ok (-3))",
    ],
  ];

  for (const [wire, expected] of plainCases) {
    assert.equal(isPlainData(wire), true);
    assert.equal(wireValueToFlickLiteral(wire), expected);
  }

  const nonDataCases: ReadonlyArray<WireValue> = [
    { kind: "function" },
    { kind: "task" },
    { kind: "ref", inner: { kind: "number", text: "0" } },
    { kind: "opaque", type_name: "Handle" },
    { kind: "shown", text: "custom" },
    { kind: "cycle" },
    { kind: "ellipsis" },
    { kind: "number", text: "NaN" },
    { kind: "list", items: [{ kind: "number", text: "1" }], truncated: 2 },
    { kind: "record", fields: [["f", { kind: "function" }]], truncated: 0 },
  ];

  for (const wire of nonDataCases) {
    assert.equal(isPlainData(wire), false);
    assert.equal(wireValueToFlickLiteral(wire), undefined);
  }
});

test("js-runtime links incremental phrase chunks via loader.ts without re-instantiating prior modules", async () => {
  const stdout: Array<string> = [];
  const rt = createJsReplRuntime({
    loadPackage: loadNodeRuntimePackage,
    toModuleUrl: toDataUrl,
    onStdout: (text) => stdout.push(text),
  });

  // Phrase 1: declaration exporting a pure helper + module-init counter.
  const p1: CompiledPhrasePayload = {
    kind: "declaration",
    index: 1,
    module: "Repl.P1",
    source: "let add a b = a + b",
    is_task: false,
    display_type: null,
    err_type: null,
    show_fn: null,
    type_descriptor: null,
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: {
      module: "Repl.P1",
      path: "Repl/P1_c1.js",
      code: `export let initCount = 1;\nexport const add = (a) => (b) => a + b;\nexport const bump = () => { initCount += 1; return initCount; };\n`,
      imports: [],
      entry_symbol: null,
      builtins: {},
    },
  };
  const r1 = await rt.evalChunk(p1);
  assert.equal(r1.kind, "declaration");

  // Phrase 2: expression importing Repl/P1_c1.js.
  const p2: CompiledPhrasePayload = {
    kind: "expression",
    index: 2,
    module: "Repl.P2",
    source: "add 20 22",
    is_task: false,
    display_type: "Int",
    err_type: null,
    show_fn: null,
    type_descriptor: { display: "Int" },
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: {
      module: "Repl.P2",
      path: "Repl/P2_c2.js",
      code: `import { add, bump } from "./P1_c1.js";\nexport let it;\nexport const __repl_eval_it = () => { bump(); it = add(20)(22); return it; };\n`,
      imports: ["Repl.P1"],
      entry_symbol: "__repl_eval_it",
      builtins: {},
    },
  };
  const r2 = await rt.evalChunk(p2);
  assert.equal(r2.kind, "value");
  assert.deepEqual(r2.wireValue, { kind: "number", text: "42" });
  assert.equal(r2.formatted, "42 : Int");

  // Phrase 3: reads initCount from Repl/P1_c1.js — proves P1 stayed instantiated (initCount === 2).
  const p3: CompiledPhrasePayload = {
    kind: "expression",
    index: 3,
    module: "Repl.P3",
    source: "initCount",
    is_task: false,
    display_type: "Int",
    err_type: null,
    show_fn: null,
    type_descriptor: { display: "Int" },
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: {
      module: "Repl.P3",
      path: "Repl/P3_c3.js",
      code: `import { initCount } from "./P1_c1.js";\nexport let it;\nexport const __repl_eval_it = () => { it = initCount; return it; };\n`,
      imports: ["Repl.P1"],
      entry_symbol: "__repl_eval_it",
      builtins: {},
    },
  };
  const r3 = await rt.evalChunk(p3);
  assert.equal(r3.kind, "value");
  assert.deepEqual(r3.wireValue, { kind: "number", text: "2" });

  // Phrase 4: explicit Show override wins over structural encoding.
  const p4: CompiledPhrasePayload = {
    kind: "expression",
    index: 4,
    module: "Repl.P4",
    source: "Box 9",
    is_task: false,
    display_type: "Box",
    err_type: null,
    show_fn: "__repl_show_fn",
    type_descriptor: { display: "Box" },
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: {
      module: "Repl.P4",
      path: "Repl/P4_c4.js",
      code: `export const __repl_show_fn = (b) => "Box#" + String(b._0);\nexport let it;\nexport const __repl_eval_it = () => { it = { _tag: "Box", _0: 9 }; return it; };\n`,
      imports: [],
      entry_symbol: "__repl_eval_it",
      builtins: {},
    },
  };
  const r4 = await rt.evalChunk(p4);
  assert.equal(r4.kind, "value");
  assert.deepEqual(r4.wireValue, { kind: "shown", text: "Box#9" });
  assert.equal(r4.formatted, "Box#9 : Box");

  // Phrase 5: let! commits binder and returns extracted WireValue + streams console.
  const p5: CompiledPhrasePayload = {
    kind: "let_bang",
    index: 5,
    module: "Repl.P5",
    source: 'let! t = Host.Clock.current_time_millis ()',
    is_task: true,
    display_type: null,
    err_type: null,
    show_fn: null,
    type_descriptor: null,
    let_bang_binders: ["t"],
    let_bang_binder_types: [{ name: "t", type_descriptor: { display: "Float", shape: { kind: "float" } } }],
    js: {
      module: "Repl.P5",
      path: "Repl/P5_c5.js",
      code: `import { operation, service } from "@flick-lang/runtime/rt/handle";\nconst stdoutLine = operation(service("Host.Console"), "stdout_line", 1);\nexport const __repl_let_bang_rhs = () => { stdoutLine("tick"); return 1234.5; };\nexport let t;\nexport const __repl_let_bang_commit = (__v) => { t = __v; };\n`,
      imports: [],
      entry_symbol: "__repl_let_bang_rhs",
      builtins: {},
    },
  };
  const r5 = await rt.evalChunk(p5);
  assert.equal(r5.kind, "let_bang");
  assert.deepEqual(r5.binders, [{ name: "t", wireValue: { kind: "number", text: "1234.5" } }]);
  assert.deepEqual(stdout, ["tick\n"]);

  await rt.reset();
});

test("ReplSessionHost switches :backend js/vm, transfers plain-data let!, reports lost non-data let!, and recovers after interrupt", async () => {
  const vmReplayed: Array<string> = [];
  const jsReplayed: Array<string> = [];
  let vmSpawns = 0;
  let jsSpawns = 0;
  const hung = Promise.withResolvers<void>();

  const makeVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    vmSpawns++;
    const spawnId = vmSpawns;
    const vmState = new Map<string, WireValue>();
    let terminated = false;
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {
        terminated = true;
      },
      postMessage(req: VmWorkerRequest) {
        if (terminated) return;
        const reply = (result: unknown): void => {
          queueMicrotask(() => {
            if (!terminated) port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
          });
        };
        if (req.action === "init") return reply({ ready: true });
        if (req.action === "switch_backend") return reply({ backend: req.backend });
        if (req.action === "format_value") {
          return reply(formatWireValue(req.wireValue, req.displayType, req.width));
        }
        if (req.action === "interrupt") return reply({ signaled: true });
        if (req.action === "reset") {
          vmState.clear();
          return reply({ reset: true });
        }
        if (req.action === "compile_only") {
          const compiled: CompiledPhrasePayload = {
            kind: req.input.startsWith("let ") ? "declaration" : "expression",
            index: 1,
            module: "Repl.P",
            source: req.input,
            is_task: false,
            display_type: "Int",
            err_type: null,
            show_fn: null,
            type_descriptor: { display: "Int" },
            let_bang_binders: [],
            let_bang_binder_types: [],
            js: { module: "Repl.P", path: "Repl/P.js", code: "", imports: [], entry_symbol: null, builtins: {} },
          };
          const out: SubmitResult = { outcome: { kind: "declaration", stdout: "", stderr: "" }, compiled, warnings: [] };
          return reply(out);
        }
        if (req.action === "submit") {
          if (req.input === "spin ()") {
            // Signal that the request arrived, then leave it unanswered.
            hung.resolve();
            return;
          }
          if (req.input === "crash ()") {
            port.onerror?.({ message: "worker crashed" } as ErrorEvent);
            return;
          }
          vmReplayed.push(`[vm#${spawnId}] ${req.input}`);
          if (req.input === "let! clock = Host.Clock.current_time_millis ()") {
            vmState.set("clock", { kind: "number", text: "1700000000000.0" });
            return reply({
              outcome: {
                kind: "let_bang",
                binders: [{ name: "clock", wireValue: { kind: "number", text: "1700000000000.0" } }],
                stdout: "",
                stderr: "",
              },
              compiled: { kind: "let_bang", index: 1, module: "Repl.P1", source: req.input } as CompiledPhrasePayload,
              warnings: [],
            });
          }
          if (req.input === "let! mk = task { fun x -> x + 1 }") {
            vmState.set("mk", { kind: "function" });
            return reply({
              outcome: {
                kind: "let_bang",
                binders: [{ name: "mk", wireValue: { kind: "function" } }],
                stdout: "",
                stderr: "",
              },
              compiled: { kind: "let_bang", index: 2, module: "Repl.P2", source: req.input } as CompiledPhrasePayload,
              warnings: [],
            });
          }
          if (req.input.startsWith("let ")) {
            return reply({
              outcome: { kind: "declaration", stdout: "", stderr: "" },
              compiled: { kind: "declaration", index: 3, module: "Repl.P3", source: req.input } as CompiledPhrasePayload,
              warnings: [],
            });
          }
          return reply({
            outcome: {
              kind: "value",
              wireValue: { kind: "number", text: "1" },
              formatted: "1 : Int",
              displayType: "Int",
              typeLinks: [],
              stdout: "",
              stderr: "",
            },
            compiled: { kind: "expression", index: 4, module: "Repl.P4", source: req.input } as CompiledPhrasePayload,
            warnings: [],
          });
        }
        return reply({});
      },
    };
    return port;
  };

  const makeJsWorker = (): WorkerPort<JsWorkerRequest, JsWorkerEvent> => {
    jsSpawns++;
    const spawnId = jsSpawns;
    let terminated = false;
    const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {
        terminated = true;
      },
      postMessage(req: JsWorkerRequest) {
        if (terminated) return;
        const reply = (result: unknown): void => {
          queueMicrotask(() => {
            if (!terminated) port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<JsWorkerEvent>);
          });
        };
        if (req.action === "init") return reply({ ready: true });
        if (req.action === "reset") return reply({ reset: true });
        if (req.action === "eval_chunk") {
          jsReplayed.push(`[js#${spawnId}] ${req.compiled.source}`);
          const outcome: ReplEvalOutcome = req.compiled.kind === "declaration"
            ? { kind: "declaration", stdout: "", stderr: "" }
            : {
                kind: "value",
                wireValue: { kind: "number", text: "42" },
                formatted: "42 : Int",
                displayType: "Int",
                typeLinks: [],
                stdout: "",
                stderr: "",
              };
          return reply(outcome);
        }
        return reply({});
      },
    };
    return port;
  };

  const host = new ReplSessionHost({
    interruptGraceMs: 40,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });

  // Define a declaration, a plain-data let! (clock), and a non-data let! (closure) on VM.
  await host.submit("let inc x = x + 1");
  await host.submit("let! clock = Host.Clock.current_time_millis ()");
  await host.submit("let! mk = task { fun x -> x + 1 }");

  // Switch to `:backend js`: declaration replays, `clock` restores as literal without re-running clock, `mk` reported lost.
  const toJs = await host.switchBackend("js");
  assert.equal(toJs.backend, "js");
  assert.equal(toJs.replayedDeclarations, 1);
  assert.deepEqual(toJs.restoredLetBang, ["clock"]);
  assert.deepEqual(toJs.lostLetBang, ["mk"]);
  assert.deepEqual(jsReplayed, [
    "[js#1] let inc x = x + 1",
    "[js#1] let clock = 1700000000000.0",
  ]);

  // Switch back to `:backend vm`: VM was kept alive (not re-spawned!) so nothing needs replay.
  const backToVm = await host.switchBackend("vm");
  assert.equal(backToVm.backend, "vm");
  assert.equal(vmSpawns, 1);
  assert.equal(backToVm.replayedDeclarations, 0);
  assert.deepEqual(backToVm.lostLetBang, []);

  // Switch to JS and interrupt: terminates JS worker #1, spawns #2, and replays declarations + plain-data let!.
  await host.switchBackend("js");
  const jsInterrupt = await host.interrupt();
  assert.equal(jsInterrupt.restarted, true);
  assert.equal(jsSpawns, 2);
  assert.deepEqual(jsInterrupt.lostLetBang, ["mk"]);
  assert.ok(jsReplayed.includes("[js#2] let inc x = x + 1"));
  assert.ok(jsReplayed.includes("[js#2] let clock = 1700000000000.0"));

  // Switch back to VM and simulate an unresponsive phrase past grace period -> VM restarts and replays!
  await host.switchBackend("vm");
  const phrase = host.submit("spin ()").then((outcome) => {
    // The prompt accepts input again as soon as the phrase finishes.
    assert.ok(vmReplayed.includes("[vm#2] let inc x = x + 1"));
    assert.ok(vmReplayed.includes("[vm#2] let clock = 1700000000000.0"));
    return outcome;
  });
  await hung.promise;
  const [outcome, vmInterrupt] = await Promise.all([phrase, host.interrupt()]);
  assert.equal(outcome.kind, "interrupted");
  assert.equal(vmInterrupt.restarted, true);
  assert.equal(vmSpawns, 2);
  assert.deepEqual(vmInterrupt.lostLetBang, ["mk"]);
  await assert.rejects(host.submit("crash ()"), /worker crashed/);

  host.dispose();
});

test("an interrupt waits for the phrase it stops, not for the one sent right after it", async () => {
  let spawns = 0;
  let stopPhrase = (): void => {};
  const makeVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    spawns++;
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: VmWorkerRequest) {
        const reply = (result: unknown): void => {
          port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
        };
        if (req.action === "submit") {
          stopPhrase = () => reply({ outcome: { kind: "interrupted", stdout: "", stderr: "" }, warnings: [] });
          return;
        }
        if (req.action === "interrupt") stopPhrase();
        queueMicrotask(() => reply({ ready: true }));
      },
    };
    return port;
  };
  const host = new ReplSessionHost({ interruptGraceMs: 60, createVmWorker: makeVmWorker });
  await host.ready();

  const first = host.submit("spin ()");
  await new Promise((r) => setTimeout(r, 5));
  const stopping = host.interrupt();
  assert.equal((await first).kind, "interrupted");
  const second = host.submit("spin ()");
  assert.equal((await stopping).restarted, false);
  assert.equal(spawns, 1);

  await host.interrupt();
  assert.equal((await second).kind, "interrupted");
  host.dispose();
});

test("excerpt.ts builds render_human carets, applies safe fixes, and folds large lists/records", () => {
  const source = "let x = 1\nx + \"hi\"";
  const diags = toDiagnosticViews(source, [
    {
      code: "FLICK-T003",
      severity: "error",
      message: "expected `Int`, found `String`",
      at: "<repl:1>:2:5",
      from: 14,
      to: 18,
      fixes: [
        { message: "replace with 0", safe: true, edits: [{ from: 14, to: 18, replacement: "0" }] },
        { message: "annotate", safe: false, edits: [] },
      ],
    },
  ]);
  assert.equal(diags.length, 1);
  assert.equal(diags[0]?.lines.length, 1);
  assert.equal(diags[0]?.lines[0]?.line_no, "2");
  assert.equal(diags[0]?.lines[0]?.text, 'x + "hi"');
  assert.equal(diags[0]?.lines[0]?.caret, "    ^^^^");
  assert.equal(diags[0]?.fixes[0]?.rewritten, "let x = 1\nx + 0");
  assert.equal(diags[0]?.fixes[1]?.rewritten, "");

  const small = buildValueDisplay({ kind: "number", text: "42" }, "42 : Int", "Int");
  assert.equal(small.foldable, false);
  assert.equal(small.value_text, "42");

  const largeList: WireValue = {
    kind: "list",
    items: [1, 2, 3, 4, 5, 6].map((n) => ({ kind: "number", text: String(n) })),
    truncated: 0,
  };
  const folded = buildValueDisplay(largeList, "[1, 2, 3, 4, 5, 6] : List Int", "List Int");
  assert.equal(folded.foldable, true);
  assert.equal(folded.fold_summary, "[1, 2, … (6 items)]");
  assert.equal(folded.fold_full, "[1, 2, 3, 4, 5, 6]");
});
test("tokenizeOperands classifies registers, function refs, jumps, tags, strings, and literals", async () => {
  const { tokenizeOperands } = await import("../src/repl/bridge.ts");
  const callTokens = tokenizeOperands("r0 <- f12(r1, cell[r2], 42)");
  assert.ok(callTokens.some((t) => t.tok_kind === "reg" && t.text === "r0"));
  assert.ok(callTokens.some((t) => t.tok_kind === "fn" && t.text === "f12" && t.fn_index === 12));
  assert.ok(callTokens.some((t) => t.tok_kind === "reg" && t.text === "cell[r2]"));
  assert.ok(callTokens.some((t) => t.tok_kind === "num" && t.text === "42"));

  const branchTokens = tokenizeOperands('r0 == "ok" -> 0008 else 0012');
  assert.ok(branchTokens.some((t) => t.tok_kind === "str" && t.text === '"ok"'));
  assert.equal(branchTokens.filter((t) => t.tok_kind === "jump").length, 2);
});

test("measure.ts formats :alloc and :time summaries and shifts type links cleanly", async () => {
  const {
    formatAllocSummary,
    formatMeasuredOutput,
    formatSeconds,
    formatTimeSummary,
    medianAndIqr,
    shiftTypeLinksForValue,
  } = await import("../src/repl/measure.ts");

  assert.equal(formatSeconds(5e-7), "500 ns");
  assert.equal(formatSeconds(2.5e-4), "250.0 µs");
  assert.equal(formatSeconds(0.0123), "12.30 ms");
  assert.equal(formatSeconds(1.25), "1.250 s");

  const [med, iqr] = medianAndIqr([0.04, 0.01, 0.02, 0.03, 0.05]);
  assert.ok(Math.abs(med - 0.03) < 1e-9);
  assert.ok(Math.abs(iqr - 0.02) < 1e-9);

  assert.equal(formatTimeSummary("vm", [0.002]), "wall: 2.00 ms (backend: vm)");
  assert.equal(
    formatTimeSummary("js", [0.001, 0.002, 0.003]),
    "runs: 3 | median: 2.00 ms | IQR: 1.00 ms (backend: js)",
  );

  const stats = {
    allocations: 3,
    frees: 3,
    reuses: 1,
    reuse_fallbacks: 0,
    dups: 2,
    drops: 2,
    peak_live_objects: 2,
    leaked_objects: 0,
  };
  assert.equal(
    formatAllocSummary(stats, false),
    "allocations: 3 | frees: 3 | reuse (FBIP): 1 | RC inc: 2 | RC dec: 2 | peak live: 2",
  );
  assert.equal(
    formatAllocSummary(stats, true),
    "allocations: 3 | frees: 3 | reuse (FBIP): 1 | RC inc: 2 | RC dec: 2 | peak live: 2 | leaks: 0 (ok)",
  );
  assert.equal(
    formatMeasuredOutput("0 : Int", "allocations: 0"),
    "0 : Int\nallocations: 0",
  );

  const shifted = shiftTypeLinksForValue("0 : Int", "Int", [
    { from: 0, to: 3, target: "Int", kind: "type" },
  ]);
  assert.deepEqual(shifted, [{ from: 4, to: 7, target: "Int", kind: "type" }]);
});

test("ReplSessionHost measureAlloc requires VM backend and measureTime works across VM and JS", async () => {
  const vmActions: Array<string> = [];
  const makeVm = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: VmWorkerRequest) {
        vmActions.push(req.action);
        const reply = (result: unknown): void => {
          queueMicrotask(() => {
            port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
          });
        };
        if (req.action === "init") return reply({ ready: true });
        if (req.action === "switch_backend") return reply({ backend: req.backend });
        if (req.action === "measure_alloc") {
          return reply({
            ok: true,
            formatted: "0 : Int\nallocations: 0 | frees: 0 | reuse (FBIP): 0 | RC inc: 0 | RC dec: 0 | peak live: 0",
            typeLinks: [],
            stdout: "",
            stderr: "",
          });
        }
        if (req.action === "measure_time") {
          return reply({
            ok: true,
            formatted: "0 : Int\nwall: 10.0 µs (backend: vm)",
            typeLinks: [],
            stdout: "",
            stderr: "",
          });
        }
        if (req.action === "compile_measure") {
          return reply({
            ok: true,
            phrase: {
              module: "Repl.P1",
              is_task: false,
              display_type: "Int",
              err_type: null,
              type_descriptor: { display: "Int" },
              type_links: [],
            },
            vm: { module: "Repl.P1", entry: { module: "Repl.P1", name: "it" }, root: null, memory_ir_cbor_b64: null },
            js: { module: "Repl.P1", path: "Repl/P1.js", code: "", imports: [], entry_symbol: "it", builtins: {} },
          });
        }
        if (req.action === "format_value") return reply("0 : Int");
        return reply({});
      },
    };
    return port;
  };

  let jsRuns = 0;
  const makeJs = (): WorkerPort<JsWorkerRequest, JsWorkerEvent> => {
    const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: JsWorkerRequest) {
        const reply = (result: unknown): void => {
          queueMicrotask(() => {
            port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<JsWorkerEvent>);
          });
        };
        if (req.action === "init") return reply({ ready: true });
        if (req.action === "eval_chunk") {
          jsRuns++;
          return reply({
            kind: "value",
            wireValue: { kind: "number", text: "0" },
            formatted: "",
            displayType: "Int",
            typeLinks: [],
            stdout: "",
            stderr: "",
          });
        }
        return reply({});
      },
    };
    return port;
  };

  const host = new ReplSessionHost({ createVmWorker: makeVm, createJsWorker: makeJs });
  const allocVm = await host.measureAlloc("test", false);
  assert.equal(allocVm.ok, true);
  assert.ok(allocVm.formatted.includes("allocations: 0"));

  const timeVm = await host.measureTime("test", 1);
  assert.equal(timeVm.ok, true);
  assert.ok(timeVm.formatted.includes("backend: vm"));

  await host.switchBackend("js");
  const allocJs = await host.measureAlloc("test", false);
  assert.equal(allocJs.ok, false);
  assert.equal(allocJs.outcome.kind, "fault");
  assert.ok(allocJs.outcome.message.includes(":backend vm"));

  const timeJs = await host.measureTime("test", 3);
  assert.equal(timeJs.ok, true);
  assert.equal(jsRuns, 3);
  assert.ok(timeJs.formatted.includes("runs: 3"));
  assert.ok(timeJs.formatted.includes("backend: js"));

  host.dispose();
});

test("ReplSessionHost lazily delegates js_request to createBackendWorker for JS submit and measureTime", async () => {
  const backendRequests: Array<BackendWorkerRequest> = [];
  let backendSpawns = 0;
  let backendTerminated = false;

  const sampleJsRequest = (module: string, path: string): CompiledJsRequest => ({
    backend: { identity: { id: "flick/js", version: "0.1.0" }, sha256: "00".repeat(32) },
    phrase_id: 1,
    module,
    kind: "Expression",
    entry: "it",
    is_task: false,
    show_entry: null,
    exports: [],
    program_b64: "",
    prior_phrases: [],
    options: [{ key: "session.chunk_seq", value: "1" }],
    path,
    emitted_builtin_names: [],
  });

  const makeBackendWorker = (): WorkerPort<BackendWorkerRequest, BackendWorkerReply> => {
    backendSpawns++;
    const port: WorkerPort<BackendWorkerRequest, BackendWorkerReply> = {
      onmessage: null,
      onerror: null,
      terminate() {
        backendTerminated = true;
      },
      postMessage(req: BackendWorkerRequest) {
        backendRequests.push(req);
        queueMicrotask(() => {
          if (req.action === "emit_phrase") {
            port.onmessage?.({
              data: {
                id: req.id,
                payload: {
                  status: "phrase_ok",
                  chunk: {
                    module: req.request.module,
                    path: req.request.path,
                    code: "export const __repl_eval_it = () => 42;",
                    imports: [],
                    entry_symbol: "__repl_eval_it",
                    builtins: {},
                  },
                },
              },
            } as unknown as MessageEvent<BackendWorkerReply>);
          }
        });
      },
    };
    return port;
  };

  const evaledChunks: Array<CompiledPhrasePayload> = [];
  const host = new ReplSessionHost({
    createVmWorker: () => {
      const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: VmWorkerRequest) {
          const reply = (result: unknown): void => {
            queueMicrotask(() => {
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
            });
          };
          if (req.action === "init") return reply({ ready: true });
          if (req.action === "switch_backend") return reply({ backend: req.backend });
          if (req.action === "format_value") return reply("42 : Int");
          if (req.action === "compile_only") {
            return reply({
              outcome: { kind: "declaration", stdout: "", stderr: "" },
              compiled: {
                kind: "expression",
                index: 1,
                module: "Repl.P1",
                source: req.input,
                is_task: false,
                display_type: "Int",
                err_type: null,
                show_fn: null,
                type_descriptor: { display: "Int" },
                let_bang_binders: [],
                let_bang_binder_types: [],
                js: null,
                js_request: sampleJsRequest("Repl.P1", "Repl/P1_c1.js"),
              },
              warnings: [],
            } satisfies SubmitResult);
          }
          if (req.action === "compile_measure") {
            assert.equal(req.engine, "js");
            return reply({
              ok: true,
              phrase: {
                module: "Repl.P2",
                is_task: false,
                display_type: "Int",
                err_type: null,
                type_descriptor: { display: "Int" },
                type_links: [],
              },
              vm: null,
              js: null,
              js_request: sampleJsRequest("Repl.P2", "Repl/P2_c2.js"),
            });
          }
          return reply({});
        },
      };
      return port;
    },
    createJsWorker: () => {
      const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: JsWorkerRequest) {
          const reply = (result: unknown): void => {
            queueMicrotask(() => {
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<JsWorkerEvent>);
            });
          };
          if (req.action === "init") return reply({ ready: true });
          if (req.action === "eval_chunk") {
            evaledChunks.push(req.compiled);
            return reply({
              kind: "value",
              wireValue: { kind: "number", text: "42" },
              formatted: "",
              displayType: "Int",
              typeLinks: [],
              stdout: "",
              stderr: "",
            } satisfies ReplEvalOutcome);
          }
          return reply({});
        },
      };
      return port;
    },
    createBackendWorker: makeBackendWorker,
  });

  // Backend worker stays unspawned until JS mode actually delegates a js_request.
  await host.ready();
  assert.equal(backendSpawns, 0);

  await host.switchBackend("js");
  assert.equal(backendSpawns, 0);

  const sub = await host.submit("40 + 2");
  assert.equal(sub.kind, "value");
  if (sub.kind === "value") assert.equal(sub.formatted, "42 : Int");
  assert.equal(backendSpawns, 1);
  assert.equal(backendRequests.length, 1);
  assert.equal(evaledChunks[0]?.js.path, "Repl/P1_c1.js");
  assert.equal(evaledChunks[0]?.js.entry_symbol, "__repl_eval_it");

  const timed = await host.measureTime("40 + 2", 2);
  assert.equal(timed.ok, true);
  assert.equal(backendSpawns, 1);
  assert.equal(backendRequests.length, 2);
  assert.equal(evaledChunks.length, 3);
  assert.equal(evaledChunks[1]?.js.path, "Repl/P2_c2.js");

  host.dispose();
  assert.equal(backendTerminated, true);
});

test("ReplSessionHost confirms emitted JS builtins only after phrase commit and cleans up ephemeral :time chunks", async () => {
  assert.deepEqual(
    emittedBuiltinModules({
      "List.js": "",
      "List/Core.js": "",
      "Repl/P1_c1.js": "",
      "Repl/P1_c1.js.map": "",
      "Option.js": "",
    }),
    ["List", "List.Core", "Option"],
  );

  const confirmedBatches: Array<ReadonlyArray<string>> = [];
  const evalOptionsSeen: Array<{ readonly path: string; readonly ephemeral: boolean }> = [];
  let failNextEmit = false;
  let failNextEval = false;
  let dropCalls = 0;

  const sampleJsRequest = (module: string, p: string): CompiledJsRequest => ({
    backend: { identity: { id: "flick/js", version: "0.1.0" }, sha256: "00".repeat(32) },
    phrase_id: 1,
    module,
    kind: "Expression",
    entry: "it",
    is_task: false,
    show_entry: null,
    exports: [],
    program_b64: "",
    prior_phrases: [],
    options: [{ key: "session.chunk_seq", value: "1" }],
    path: p,
    emitted_builtin_names: ["Instances", "Option"],
  });

  const host = new ReplSessionHost({
    createVmWorker: () => {
      const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: VmWorkerRequest) {
          const reply = (result: unknown): void => {
            queueMicrotask(() => {
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
            });
          };
          if (req.action === "init") return reply({ ready: true });
          if (req.action === "switch_backend") return reply({ backend: req.backend });
          if (req.action === "format_value") return reply("42 : Int");
          if (req.action === "drop_last") {
            dropCalls++;
            return reply({ dropped: true });
          }
          if (req.action === "confirm_js_builtins") {
            confirmedBatches.push(req.modules);
            return reply({ confirmed: req.modules.length });
          }
          if (req.action === "compile_only") {
            return reply({
              outcome: { kind: "declaration", stdout: "", stderr: "" },
              compiled: {
                kind: "expression",
                index: 1,
                module: "Repl.P1",
                source: req.input,
                is_task: false,
                display_type: "Int",
                err_type: null,
                show_fn: null,
                type_descriptor: { display: "Int" },
                let_bang_binders: [],
                let_bang_binder_types: [],
                js: null,
                js_request: sampleJsRequest("Repl.P1", "Repl/P1_c1.js"),
              },
              warnings: [],
            } satisfies SubmitResult);
          }
          if (req.action === "compile_measure") {
            return reply({
              ok: true,
              phrase: {
                module: "Repl.P2",
                is_task: false,
                display_type: "Int",
                err_type: null,
                type_descriptor: { display: "Int" },
                type_links: [],
              },
              vm: null,
              js: null,
              js_request: sampleJsRequest("Repl.P2", "Repl/P2_c2147483649.js"),
            });
          }
          return reply({});
        },
      };
      return port;
    },
    createBackendWorker: () => {
      const port: WorkerPort<BackendWorkerRequest, BackendWorkerReply> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: BackendWorkerRequest) {
          queueMicrotask(() => {
            if (req.action !== "emit_phrase") return;
            if (failNextEmit) {
              failNextEmit = false;
              port.onmessage?.({
                data: {
                  id: req.id,
                  payload: { status: "transport_error", message: "emit failed" },
                },
              } as unknown as MessageEvent<BackendWorkerReply>);
              return;
            }
            port.onmessage?.({
              data: {
                id: req.id,
                payload: {
                  status: "phrase_ok",
                  chunk: {
                    module: req.request.module,
                    path: req.request.path,
                    code: "export const __repl_eval_it = () => 42;",
                    imports: [],
                    entry_symbol: "__repl_eval_it",
                    builtins: {
                      "List.js": "export const id = 1;",
                      "List/Core.js": "export const core = 1;",
                    },
                  },
                },
              },
            } as unknown as MessageEvent<BackendWorkerReply>);
          });
        },
      };
      return port;
    },
    createJsWorker: () => {
      const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: JsWorkerRequest) {
          const reply = (result: unknown): void => {
            queueMicrotask(() => {
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<JsWorkerEvent>);
            });
          };
          if (req.action === "init") return reply({ ready: true });
          if (req.action === "eval_chunk") {
            evalOptionsSeen.push({ path: req.compiled.js.path, ephemeral: req.ephemeral === true });
            if (failNextEval) {
              failNextEval = false;
              return reply({ kind: "typed_error", rendered: "boom", errorType: "Err", stdout: "", stderr: "" });
            }
            return reply({
              kind: "value",
              wireValue: { kind: "number", text: "42" },
              formatted: "",
              displayType: "Int",
              typeLinks: [],
              stdout: "",
              stderr: "",
            } satisfies ReplEvalOutcome);
          }
          return reply({});
        },
      };
      return port;
    },
  });

  await host.switchBackend("js");

  // Failed emit_phrase drops the phrase and does NOT confirm builtins.
  failNextEmit = true;
  const failedEmit = await host.submit("1");
  assert.equal(failedEmit.kind, "fault");
  assert.equal(dropCalls, 1);
  assert.deepEqual(confirmedBatches, []);

  // Failed eval_chunk drops the phrase and does NOT confirm builtins.
  failNextEval = true;
  const failedEval = await host.submit("2");
  assert.equal(failedEval.kind, "typed_error");
  assert.equal(dropCalls, 2);
  assert.deepEqual(confirmedBatches, []);

  // Successful submit confirms ONLY the actually emitted builtins.
  const okSub = await host.submit("3");
  assert.equal(okSub.kind, "value");
  assert.deepEqual(confirmedBatches, [["List", "List.Core"]]);
  assert.deepEqual(evalOptionsSeen.at(-1), { path: "Repl/P1_c1.js", ephemeral: false });

  // measureTime marks eval_chunk ephemeral and does NOT confirm builtins.
  const timed = await host.measureTime("4", 1);
  assert.equal(timed.ok, true);
  assert.deepEqual(confirmedBatches, [["List", "List.Core"]]);
  assert.deepEqual(evalOptionsSeen.at(-1), { path: "Repl/P2_c2147483649.js", ephemeral: true });

  host.dispose();
});

test("js-runtime with ephemeral option cleans up temporary :time modules without stale cache hits", async () => {
  const revoked: Array<string> = [];
  let seq = 0;
  const rt = createJsReplRuntime({
    loadPackage: loadNodeRuntimePackage,
    toModuleUrl: (code) => {
      seq++;
      return `data:text/javascript;base64,${Buffer.from(`${code}\n// seq=${seq}`, "utf8").toString("base64")}`;
    },
    revokeUrl: (url) => revoked.push(url),
  });

  const makeTimePhrase = (val: number): CompiledPhrasePayload => ({
    kind: "expression",
    index: 0,
    module: "Repl.P1",
    source: `${val}`,
    is_task: false,
    display_type: "Int",
    err_type: null,
    show_fn: null,
    type_descriptor: { display: "Int" },
    let_bang_binders: [],
    let_bang_binder_types: [],
    js: {
      module: "Repl.P1",
      // Deliberately reuse the same path to prove ephemeral cleanup prevents stale linkCache hits.
      path: "Repl/P1_time.js",
      code: `export let it;\nexport const __repl_eval_it = () => { it = ${val}; return it; };\n`,
      imports: [],
      entry_symbol: "__repl_eval_it",
      builtins: {},
    },
  });

  const r1 = await rt.evalChunk(makeTimePhrase(11), undefined, { ephemeral: true });
  assert.equal(r1.kind, "value");
  assert.deepEqual(r1.wireValue, { kind: "number", text: "11" });

  const r2 = await rt.evalChunk(makeTimePhrase(22), undefined, { ephemeral: true });
  assert.equal(r2.kind, "value");
  assert.deepEqual(r2.wireValue, { kind: "number", text: "22" });

  const r3 = await rt.evalChunk({
    ...makeTimePhrase(33),
    index: 1,
    js: {
      module: "Repl.P1",
      path: "Repl/P1_c1.js",
      code: `export let it;\nexport const __repl_eval_it = () => { it = 33; return it; };\n`,
      imports: [],
      entry_symbol: "__repl_eval_it",
      builtins: {},
    },
  });
  assert.equal(r3.kind, "value");
  assert.deepEqual(r3.wireValue, { kind: "number", text: "33" });
  assert.equal(revoked.length, 2);

  await rt.reset();
});
