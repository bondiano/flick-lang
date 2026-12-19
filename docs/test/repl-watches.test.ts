import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import type { JsWorkerEvent, JsWorkerRequest, VmWorkerEvent, VmWorkerRequest } from "../src/repl/protocol.ts";
import { ReplSessionHost, type WorkerPort } from "../src/repl/session-host.ts";
import type { VmOutcomeJson, VmStepJson } from "../src/repl/vm.worker.codec.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const wasmDir = path.join(here, "../src/playground/wasm");

interface Vm {
  start_phrase(cbor: string, request: string): string;
  step_phrase(fuel: number): string;
  free(): void;
}

/** Runs a started phrase to its outcome, as the worker's cooperative loop does. */
const run = async (vm: Vm, cbor: string, request: unknown): Promise<VmOutcomeJson> => {
  const started = JSON.parse(vm.start_phrase(cbor, JSON.stringify(request))) as {
    ok: boolean;
    outcome?: VmOutcomeJson;
  };
  if (!started.ok) return started.outcome ?? { kind: "fault", message: "start failed" };
  while (true) {
    const stepped = JSON.parse(vm.step_phrase(50_000)) as VmStepJson;
    if (stepped.status === "yielded") continue;
    return stepped.outcome ?? { kind: "fault", message: stepped.message ?? stepped.status };
  }
};

test("source saves become revisions phrases import and watches calculate in fresh VMs", async (t) => {
  if (!existsSync(path.join(wasmDir, "flick_wasm.js")) || !existsSync(path.join(wasmDir, "flick_vm_wasm.js"))) {
    t.skip("docs-wasm artifacts not generated yet; run `just docs-wasm` first");
    return;
  }
  const compilerMod = await import("../src/playground/wasm/flick_wasm.js");
  const vmMod = await import("../src/playground/wasm/flick_vm_wasm.js");
  await compilerMod.default({ module_or_path: readFileSync(path.join(wasmDir, "flick_wasm_bg.wasm")) });
  await vmMod.default({ module_or_path: readFileSync(path.join(wasmDir, "flick_vm_wasm_bg.wasm")) });
  const { handleRunWatches, handleSaveSource } = await import("../src/repl/vm.worker.watches.ts");

  const compiler = new compilerMod.ReplSession();
  const live = new vmMod.ReplVmSession();
  const watch = (exprs: ReadonlyArray<string>) => handleRunWatches(compiler, undefined, exprs, 80, undefined, run);
  const phrase = async (input: string): Promise<string> => {
    const raw = JSON.parse(compiler.submit(input)) as {
      ok: boolean;
      phrase?: { expression?: boolean; type_descriptor?: unknown; display_type?: string };
      vm?: { module: string; entry?: unknown; root?: unknown; memory_ir_cbor_b64?: string; entries?: unknown };
    };
    assert.equal(raw.ok, true, input);
    if (!raw.phrase?.expression) return "";
    const outcome = await run(live, raw.vm?.memory_ir_cbor_b64 ?? "", {
      kind: "expression",
      module: raw.vm?.module,
      entry: raw.vm?.entry ?? null,
      root: raw.vm?.root ?? null,
      type_descriptor: raw.phrase.type_descriptor ?? null,
    });
    assert.equal(outcome.kind, "value", JSON.stringify(outcome));
    return compilerMod.format_repl_value(JSON.stringify(outcome.wireValue), raw.phrase.display_type, 80);
  };

  const first = handleSaveSource(compiler, live, "module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 2\n");
  assert.deepEqual([first.ok, first.revision], [true, 1]);
  await phrase("import Scratch");
  assert.equal(await phrase("Scratch.price 1"), "2 : Int");

  const both = await watch(["Scratch.price 21", "Scratch.missing"]);
  assert.equal(both.revision, 1);
  assert.deepEqual(both.watches[0], { status: "current", value: "42", type: "Int" });
  assert.equal(both.watches[1]?.status, "refused");

  // a save that does not check leaves revision 1 and its values in place
  const rejected = handleSaveSource(compiler, live, "module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n ++ \"\"\n");
  assert.deepEqual([rejected.ok, rejected.revision], [false, 1]);
  assert.ok(rejected.diagnostics.some((d) => d.severity === "error"));
  assert.deepEqual((await watch(["Scratch.price 21"])).watches[0], { status: "current", value: "42", type: "Int" });

  // an accepted re-save reaches later phrases and watches alike
  const second = handleSaveSource(compiler, live, "module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 3\n");
  assert.deepEqual([second.ok, second.revision], [true, 2]);
  assert.equal(await phrase("Scratch.price 1"), "3 : Int");
  const after = await watch(["Scratch.price 21"]);
  assert.equal(after.revision, 2);
  assert.deepEqual(after.watches[0], { status: "current", value: "63", type: "Int" });

  // a calculation that never ends fails without touching the session
  const spin =
    "module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 3\n\nspin : Int -> Int\nlet rec spin n = if n < 0 then n else spin n\n";
  assert.equal(handleSaveSource(compiler, live, spin).ok, true);
  const spun = await watch(["Scratch.spin 0"]);
  assert.equal(spun.watches[0]?.status, "failed", JSON.stringify(spun.watches[0]));
  // the sandbox's fuel or the 10 s budget stops it, whichever comes first
  assert.match(spun.watches[0]?.status === "failed" ? spun.watches[0].message : "", /fuel limit|stopped after 10000 ms/);
});

test("Save anyway replays the session against the new module, losing let! bindings and naming phrases that fail", async () => {
  const seen: Array<string> = [];
  let reloadAccepted = false;
  const declared = (index: number) => ({
    outcome: { kind: "declaration", stdout: "", stderr: "" },
    compiled: { index },
    warnings: [],
  });
  const makeVm = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: VmWorkerRequest) {
        const reply = (result: unknown): void => {
          queueMicrotask(() => port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>));
        };
        switch (req.action) {
          case "init":
            return reply({ ready: true });
          case "submit":
            if (req.input.startsWith("let!")) {
              const binders = [{ name: "seed", wireValue: { kind: "number", text: "4" }, displayType: "Int" }];
              return reply({ outcome: { kind: "let_bang", binders, stdout: "", stderr: "" }, compiled: { index: 2 }, warnings: [] });
            }
            if (req.input === "quoted + 1") {
              return reply({ outcome: { kind: "value", formatted: "43" }, compiled: { index: 4 }, warnings: [] });
            }
            return reply(declared(req.input === "import Scratch" ? 1 : 3));
          case "reload_source":
            seen.push("reload_source");
            return reply({ ok: reloadAccepted, revision: reloadAccepted ? 2 : 1, diagnostics: [], incompatible: null });
          case "replay_declaration":
            seen.push(`replay ${req.input}`);
            if (req.input.includes("Scratch.price")) {
              const diagnostics = [{ code: "FLICK-R001", message: "unknown name `Scratch.price`" }];
              return reply({ outcome: { kind: "diagnostics", diagnostics, fix: null }, warnings: [] });
            }
            return reply(declared(req.phraseId));
          case "enter_lost_let_bang":
            seen.push(`lost ${req.source} (${req.reason})`);
            return reply({ binders: req.binders });
          default:
            return reply({});
        }
      },
    };
    return port;
  };
  const makeJs = (): WorkerPort<JsWorkerRequest, JsWorkerEvent> => {
    const port: WorkerPort<JsWorkerRequest, JsWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: JsWorkerRequest) {
        queueMicrotask(() => port.onmessage?.({ data: { id: req.id, ok: true, result: { ready: true } } } as MessageEvent<JsWorkerEvent>));
      },
    };
    return port;
  };

  const host = new ReplSessionHost({ createVmWorker: makeVm, createJsWorker: makeJs });
  for (const input of ["import Scratch", "let! seed = Random.int 6", "let quoted = Scratch.price 21", "quoted + 1"]) {
    await host.submit(input);
  }

  // a reload whose save does not check replays nothing
  const refused = await host.reloadSource("module Scratch exposing (..)\n");
  assert.deepEqual([refused.ok, refused.lostBindings, refused.failedPhrases], [false, [], []]);
  assert.deepEqual(seen, ["reload_source"]);

  reloadAccepted = true;
  seen.length = 0;
  const reloaded = await host.reloadSource("module Scratch exposing (..)\n");
  assert.deepEqual([reloaded.ok, reloaded.revision], [true, 2]);
  assert.deepEqual(reloaded.lostBindings, ["seed"]);
  assert.deepEqual(reloaded.failedPhrases, [
    { id: 3, source: "let quoted = Scratch.price 21", message: "FLICK-R001: unknown name `Scratch.price`" },
  ]);
  // in phrase order; the expression is not session state and does not replay
  assert.deepEqual(seen, [
    "reload_source",
    "replay import Scratch",
    "lost let! seed = Random.int 6 (a full reload of the source)",
    "replay let quoted = Scratch.price 21",
  ]);
  host.dispose();
});
