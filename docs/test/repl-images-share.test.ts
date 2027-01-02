import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { test } from "node:test";

import type {
  CompiledPhrasePayload,
  JsWorkerEvent,
  JsWorkerRequest,
  LoadReplImageResult,
  ReplEvalOutcome,
  SaveReplImageResult,
  SubmitResult,
  VmInitResult,
  VmWorkerEvent,
  VmWorkerRequest,
} from "../src/repl/protocol.ts";
import { ReplSessionHost, type WorkerPort } from "../src/repl/session-host.ts";
import {
  MAX_SHARE_BYTES,
  SHARE_PARAM,
  buildReplShareHash,
  buildReplShareUrl,
  decodeReplShareHash,
  encodeReplSharePayload,
  extractLetBangBinders,
  isLetBangPhrase,
  mentionsAnyIdentifier,
} from "../src/repl/share.ts";
import {
  checkImageCompatibility,
  createIndexedDbReplStorage,
  createMemoryReplStorage,
  createUnavailableReplStorage,
  readImageHeaderHashes,
} from "../src/repl/storage.ts";

const makeFlkmHeader = (compilerHashHex: string, memoryIrHashHex: string): Uint8Array => {
  const bytes = new Uint8Array(80);
  // Magic: "FLKM"
  bytes[0] = 0x46;
  bytes[1] = 0x4c;
  bytes[2] = 0x4b;
  bytes[3] = 0x4d;
  // format_version = 2 (LE)
  new DataView(bytes.buffer).setUint32(4, 3, true);
  for (let i = 0; i < 32; i++) {
    bytes[8 + i] = Number.parseInt(compilerHashHex.slice(i * 2, i * 2 + 2), 16);
    bytes[40 + i] = Number.parseInt(memoryIrHashHex.slice(i * 2, i * 2 + 2), 16);
  }
  return bytes;
};

test("the web REPL accepts only current headers even when an older image has the same hashes", () => {
  const compilerHash = "ab".repeat(32);
  const memoryIrHash = "cd".repeat(32);
  const bytes = makeFlkmHeader(compilerHash, memoryIrHash);
  assert.deepEqual(readImageHeaderHashes(bytes), { compilerHash, memoryIrHash });
  new DataView(bytes.buffer).setUint32(4, 2, true);
  assert.equal(readImageHeaderHashes(bytes), null);
});

test("share link codec round-trips phrases, backend, packages and the source pane, and rejects anything else", async () => {
  const phrases = [
    "let double x = x * 2",
    "double 21",
    'let! msg = task { "Привет, Flick!" }',
  ];
  const source = "module Scratch exposing (..)\n\nprice : Int -> Int\nlet price n = n * 2\n";
  const url = await buildReplShareUrl("https://flick.example/flick-lang/repl/", {
    backend: "js",
    phrases,
    packages: ["std", "http"],
    source,
    watches: ["Scratch.price 21"],
  });
  const parsedUrl = new URL(url);
  assert.ok(parsedUrl.hash.startsWith(`#${SHARE_PARAM}=`));
  const token = new URLSearchParams(parsedUrl.hash.slice(1)).get(SHARE_PARAM);
  assert.ok(token !== null && /^[A-Za-z0-9_-]+$/.test(token));

  const decoded = await decodeReplShareHash(parsedUrl.hash);
  assert.deepEqual(decoded, {
    status: "ok",
    session: {
      backend: "js",
      phrases,
      packages: ["std", "http"],
      source,
      watches: ["Scratch.price 21"],
    },
  });

  // An older link, or one missing or misshaping a field, is no link.
  const complete = { backend: "vm", phrases: ["1 + 1"], packages: ["std"], source: "", watches: [] };
  const encoded = (payload: unknown): string => gzipSync(Buffer.from(JSON.stringify(payload))).toString("base64url");
  for (const payload of [
    { v: 1, backend: "vm", phrases: ["1 + 1"] },
    { v: 1, backend: "vm", phrases: ["1 + 1"], packages: ["std"] },
    { ...complete, backend: undefined },
    { ...complete, packages: "http" },
    { ...complete, source: undefined },
    { ...complete, watches: [1] },
  ]) {
    assert.deepEqual(await decodeReplShareHash(`#session=${encoded(payload)}`), { status: "invalid" }, JSON.stringify(payload));
  }
  assert.deepEqual(await decodeReplShareHash(`#session=${encoded(complete)}`), { status: "ok", session: complete });

  // Empty or unrelated hash returns status: "none".
  assert.deepEqual(await decodeReplShareHash(""), { status: "none" });
  assert.deepEqual(await decodeReplShareHash("#other=123"), { status: "none" });

  // Corrupt base64url / gzip returns status: "invalid".
  assert.deepEqual(await decodeReplShareHash("#session=not!!valid"), { status: "invalid" });
  assert.deepEqual(await decodeReplShareHash("#session=YWJjZA"), { status: "invalid" });

  // Embedded image payload in JSON is explicitly rejected.
  assert.deepEqual(await decodeReplShareHash(`#session=${encoded({ ...complete, imageBytes: [1, 2, 3] })}`), {
    status: "invalid",
  });

  // Oversized input is rejected on both encode and decode.
  const huge = "x".repeat(MAX_SHARE_BYTES + 1024);
  await assert.rejects(
    () => encodeReplSharePayload({ backend: "vm", phrases: [huge], packages: ["std"], source: "", watches: [] }),
    RangeError,
  );
  assert.deepEqual(await decodeReplShareHash(`#session=${"a".repeat(MAX_SHARE_BYTES + 10)}`), {
    status: "too-large",
  });

  // Hash helper matches URL hash.
  const hashOnly = await buildReplShareHash({ backend: "vm", phrases: ["1 + 2"], packages: [], source: "", watches: [] });
  assert.deepEqual(await decodeReplShareHash(hashOnly), {
    status: "ok",
    session: { backend: "vm", phrases: ["1 + 2"], packages: [], source: "", watches: [] },
  });
});

test("isLetBangPhrase, extractLetBangBinders, and mentionsAnyIdentifier handle comments, patterns, and strings", () => {
  assert.equal(isLetBangPhrase("let! c = Ref.make 0"), true);
  assert.equal(isLetBangPhrase("  -- leading comment\n  /* block */ let ! (a, b) = pair ()"), true);
  assert.equal(isLetBangPhrase("let x = 10"), false);
  assert.equal(isLetBangPhrase('let x = "let! fake = 1"'), false);
  assert.equal(isLetBangPhrase("let neq = 1 != 2"), false);

  assert.deepEqual(extractLetBangBinders("let! c = Ref.make 0"), ["c"]);
  assert.deepEqual(extractLetBangBinders("let! (left, Some right) = fetch_pair ()"), ["left", "right"]);
  assert.deepEqual(extractLetBangBinders('let! () = Host.Console.stdout_line "hi"'), []);
  assert.deepEqual(extractLetBangBinders("let! _ = side_effect ()"), []);

  const pending = new Set(["c"]);
  assert.equal(mentionsAnyIdentifier("Ref.get c", pending), true);
  assert.equal(mentionsAnyIdentifier('"Ref.get c"', pending), false);
  assert.equal(mentionsAnyIdentifier("-- Ref.get c\n1 + 2", pending), false);
  assert.equal(mentionsAnyIdentifier("record.c", pending), false);
});

test("ReplSessionHost saves/loads named images, refuses version/hash mismatches while keeping the image, and runs #1016 reload fallback", async () => {
  const hashA = "aa".repeat(32);
  const hashIr = "bb".repeat(32);
  const hashOld = "cc".repeat(32);

  let currentVersion = "0.2.0";
  let currentHash = hashA;
  const vmExecuted: Array<string> = [];
  const jsExecuted: Array<string> = [];
  const lostEntered: Array<{ readonly id: number; readonly source: string; readonly reason: string }> = [];

  const makeVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    let terminated = false;
    let savedPhrases: LoadReplImageResult["phrases"] = [];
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
            if (!terminated) {
              port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
            }
          });
        };
        if (req.action === "init") {
          return reply({
            ready: true,
            compilerVersion: currentVersion,
            compilerHash: currentHash,
            memoryIrHash: hashIr,
            offeredPackages: ["std", "http"],
          } satisfies VmInitResult);
        }
        if (req.action === "select_packages") return reply(req.packages);
        if (req.action === "switch_backend") return reply({ backend: req.backend });
        if (req.action === "reset") {
          savedPhrases = [];
          return reply({ reset: true });
        }
        if (req.action === "save_image") {
          const bytes = makeFlkmHeader(currentHash, hashIr);
          return reply({
            bytes,
            compilerVersion: currentVersion,
            compilerHash: currentHash,
            memoryIrHash: hashIr,
            moduleCount: savedPhrases.length,
            skippedHostResources: [],
          } satisfies SaveReplImageResult);
        }
        if (req.action === "load_image") {
          return reply({
            loadedModules: ["Repl.P1", "Repl.P2"],
            restoredValues: 1,
            phrases: [
              {
                id: 1,
                module: "Repl.P1",
                kind: "let_bang",
                source: "let! c = Ref.make 0",
                letBangBinders: ["c"],
              },
              {
                id: 2,
                module: "Repl.P2",
                kind: "declaration",
                source: "let inc x = x + 1",
                letBangBinders: [],
              },
            ],
            lostBindings: [],
          } satisfies LoadReplImageResult);
        }
        if (req.action === "enter_lost_let_bang") {
          lostEntered.push({ id: req.phraseId, source: req.source, reason: req.reason });
          return reply({ ok: true, binders: req.binders ?? ["c"] });
        }
        if (req.action === "replay_declaration") {
          if (req.evaluate) vmExecuted.push(`replay:${req.input}`);
          const compiled: CompiledPhrasePayload = {
            kind: "declaration",
            index: req.phraseId,
            module: `Repl.P${req.phraseId}`,
            source: req.input,
            is_task: false,
            display_type: null,
            err_type: null,
            show_fn: null,
            type_descriptor: null,
            let_bang_binders: [],
            let_bang_binder_types: [],
            js: {
              module: `Repl.P${req.phraseId}`,
              path: `Repl/P${req.phraseId}.js`,
              code: "",
              imports: [],
              entry_symbol: null,
              builtins: {},
            },
          };
          return reply({
            outcome: { kind: "declaration", stdout: "", stderr: "" },
            compiled,
            warnings: [],
          } satisfies SubmitResult);
        }
        if (req.action === "compile_only") {
          const isLb = req.input.startsWith("let!");
          const compiled: CompiledPhrasePayload = {
            kind: isLb ? "let_bang" : "declaration",
            index: savedPhrases.length + 1,
            module: `Repl.P${savedPhrases.length + 1}`,
            source: req.input,
            is_task: false,
            display_type: null,
            err_type: null,
            show_fn: null,
            type_descriptor: null,
            let_bang_binders: isLb ? ["c"] : [],
            let_bang_binder_types: [],
            js: { module: "Repl.P", path: "Repl/P.js", code: "", imports: [], entry_symbol: null, builtins: {} },
          };
          return reply({
            outcome: { kind: "declaration", stdout: "", stderr: "" },
            compiled,
            warnings: [],
          } satisfies SubmitResult);
        }
        if (req.action === "submit") {
          vmExecuted.push(req.input);
          const id = savedPhrases.length + 1;
          const isLb = req.input.startsWith("let!");
          savedPhrases = [
            ...savedPhrases,
            {
              id,
              module: `Repl.P${id}`,
              kind: isLb ? "let_bang" : "declaration",
              source: req.input,
              letBangBinders: isLb ? ["c"] : [],
            },
          ];
          return reply({
            outcome: isLb
              ? {
                  kind: "let_bang",
                  binders: [{ name: "c", wireValue: { kind: "ref", inner: { kind: "number", text: "0" } } }],
                  stdout: "",
                  stderr: "",
                }
              : { kind: "declaration", stdout: "", stderr: "" },
            compiled: {
              kind: isLb ? "let_bang" : "declaration",
              index: id,
              module: `Repl.P${id}`,
              source: req.input,
              is_task: false,
              display_type: null,
              err_type: null,
              show_fn: null,
              type_descriptor: null,
              let_bang_binders: isLb ? ["c"] : [],
              let_bang_binder_types: [],
              js: { module: `Repl.P${id}`, path: `Repl/P${id}.js`, code: "", imports: [], entry_symbol: null, builtins: {} },
            },
            warnings: [],
          } satisfies SubmitResult);
        }
        return reply({});
      },
    };
    return port;
  };

  const makeJsWorker = (): WorkerPort<JsWorkerRequest, JsWorkerEvent> => {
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
        if (req.action === "reset") return reply({ reset: true });
        if (req.action === "eval_chunk") {
          jsExecuted.push(req.compiled.source);
          const out: ReplEvalOutcome = req.compiled.kind === "let_bang"
            ? {
                kind: "let_bang",
                binders: [{ name: "c", wireValue: { kind: "ref", inner: { kind: "number", text: "0" } } }],
                stdout: "",
                stderr: "",
              }
            : { kind: "declaration", stdout: "", stderr: "" };
          return reply(out);
        }
        return reply({});
      },
    };
    return port;
  };

  const storage = createMemoryReplStorage();
  const host = new ReplSessionHost({
    storage,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });

  await host.submit("let! c = Ref.make 0");
  await host.submit("let inc x = x + 1");

  const saveRes = await host.saveNamedImage("demo", "en");
  assert.equal(saveRes.ok, true);
  assert.match(saveRes.message, /Saved image "demo"/);
  assert.match(saveRes.message, /0\.2\.0/);

  const list1 = await host.listNamedImages("en");
  assert.equal(list1.ok, true);
  assert.match(list1.text, /demo.*Flick 0\.2\.0.*compatible/);

  await host.reset();
  assert.deepEqual(host.sessionPhrases(), []);
  const loadedDemo = await host.loadNamedImage("demo", "en");
  assert.equal(loadedDemo.ok, true);
  assert.deepEqual(host.sessionPhrases(), ["let! c = Ref.make 0", "let inc x = x + 1"]);

  // Save a second image built by an older compiler ("0.1.5" with hashOld).
  await storage.saveImage({
    name: "legacy",
    bytes: makeFlkmHeader(hashOld, hashIr),
    compilerVersion: "0.1.5",
    compilerHash: hashOld,
    memoryIrHash: hashIr,
    moduleCount: 2,
    byteLength: 80,
    savedAt: 1000,
  });

  // Loading `legacy` MUST be refused naming BOTH versions ("0.1.5" and "0.2.0") in EN and RU,
  // and `legacy` MUST remain in storage (not deleted!).
  const refusedEn = await host.loadNamedImage("legacy", "en");
  assert.equal(refusedEn.ok, false);
  assert.match(refusedEn.message, /0\.1\.5/);
  assert.match(refusedEn.message, /0\.2\.0/);

  const refusedRu = await host.loadNamedImage("legacy", "ru");
  assert.equal(refusedRu.ok, false);
  assert.match(refusedRu.message, /0\.1\.5/);
  assert.match(refusedRu.message, /0\.2\.0/);

  const stillStored = await storage.loadImage("legacy");
  assert.equal(stillStored.ok, true);
  assert.notEqual(stillStored.ok && stillStored.value, null, "refused image must be kept in IndexedDB");

  const list2 = await host.listNamedImages("en");
  assert.match(list2.text, /legacy.*0\.1\.5.*incompatible with Flick 0\.2\.0/);

  // Tampering with the binary FLKM header hash is also detected by readImageHeaderHashes + checkImageCompatibility.
  const tamperedBytes = makeFlkmHeader(hashA, hashIr);
  tamperedBytes[8]! ^= 0xff;
  assert.notEqual(readImageHeaderHashes(tamperedBytes)?.compilerHash, hashA);
  const compatTampered = checkImageCompatibility(
    {
      compilerVersion: "0.2.0",
      compilerHash: hashA,
      memoryIrHash: hashIr,
      bytes: tamperedBytes,
    },
    { compilerVersion: "0.2.0", compilerHash: hashA, memoryIrHash: hashIr },
  );
  assert.equal(compatTampered.compatible, false);

  // Autosave on VM + reload with matching compiler restores the live VM image directly (zero let! re-execution).
  const savedAuto = await host.saveAutosaveSession(
    [{ id: 1, input: "let! c = Ref.make 0", backend: "vm", tag: "let_bang", formatted: "", value_text: "", display_type: "", foldable: false, fold_summary: "", fold_full: "", stdout: "", stderr: "", message: "bound c" }],
    ["let! c = Ref.make 0", "let inc x = x + 1"],
    { source: "", watches: [] },
  );
  assert.equal(savedAuto, true);
  vmExecuted.length = 0;

  const hostReload1 = new ReplSessionHost({
    storage,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });
  const restoredImg = await hostReload1.restoreAutosavedSession("en");
  assert.equal(restoredImg.kind, "restored_image");
  assert.deepEqual(vmExecuted, [], "VM image restore must not re-run phrases");
  hostReload1.dispose();

  // Simulate compiler upgrade (`0.3.0`, new hash) -> reload falls back to #1016 policy:
  // replays declarations (`let inc x = x + 1`) and marks `let!` (`c`) lost without running it!
  currentVersion = "0.3.0";
  currentHash = "dd".repeat(32);
  vmExecuted.length = 0;
  lostEntered.length = 0;

  const hostReload2 = new ReplSessionHost({
    storage,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });
  const restoredFallback = await hostReload2.restoreAutosavedSession("en");
  assert.equal(restoredFallback.kind, "restored_fallback");
  if (restoredFallback.kind === "restored_fallback") {
    assert.equal(restoredFallback.hashChanged, true);
    assert.match(restoredFallback.savedBuild, /0\.2\.0/);
    assert.match(restoredFallback.currentBuild, /0\.3\.0/);
    assert.deepEqual(restoredFallback.lostBindings, ["c"]);
  }
  assert.deepEqual(vmExecuted, ["replay:let inc x = x + 1"]);
  assert.equal(lostEntered.length, 1);
  assert.equal(lostEntered[0]?.source, "let! c = Ref.make 0");
  hostReload2.dispose();

  // JS backend session autosave + reload -> replays declarations on JS worker and marks `let!` lost.
  const hostJs = new ReplSessionHost({
    storage,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });
  await hostJs.switchBackend("js");
  jsExecuted.length = 0;
  await hostJs.submit("let! c = Ref.make 0");
  await hostJs.submit("let double x = x * 2");
  await hostJs.saveAutosaveSession([], ["let! c = Ref.make 0", "let double x = x * 2"], { source: "", watches: [] });
  hostJs.dispose();

  jsExecuted.length = 0;
  lostEntered.length = 0;
  const hostJsReload = new ReplSessionHost({
    storage,
    createVmWorker: makeVmWorker,
    createJsWorker: makeJsWorker,
  });
  const jsRestored = await hostJsReload.restoreAutosavedSession("en");
  assert.equal(jsRestored.kind, "restored_fallback");
  if (jsRestored.kind === "restored_fallback") {
    assert.equal(jsRestored.backend, "js");
    assert.equal(jsRestored.hashChanged, false);
    assert.deepEqual(jsRestored.lostBindings, ["c"]);
  }
  assert.deepEqual(jsExecuted, ["let double x = x * 2"]);
  assert.equal(lostEntered.length, 1);

  hostJsReload.dispose();
  host.dispose();
});

test("IndexedDB storage wrapper contains SecurityError / open failures and REPL keeps evaluating when storage is unavailable", async () => {
  // 1. Getter throwing SecurityError
  const throwingStorage = createIndexedDbReplStorage(() => {
    throw new Error("SecurityError: The operation is insecure.");
  });
  assert.equal(await throwingStorage.probe(), false);
  assert.equal((await throwingStorage.loadAutosave()).ok, false);
  assert.equal((await throwingStorage.listImages()).ok, false);

  // 2. open() throwing InvalidStateError synchronously
  const openThrowingStorage = createIndexedDbReplStorage(
    () =>
      ({
        open() {
          throw new Error("InvalidStateError: A mutation operation was attempted");
        },
      }) as unknown as IDBFactory,
  );
  assert.equal(await openThrowingStorage.probe(), false);

  // 3. ReplSessionHost with unavailable storage still evaluates phrases and reports notice
  const host = new ReplSessionHost({
    storage: createUnavailableReplStorage(),
    createVmWorker: () => {
      const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
        onmessage: null,
        onerror: null,
        terminate() {},
        postMessage(req: VmWorkerRequest) {
          queueMicrotask(() => {
            const result = req.action === "init"
              ? { ready: true, compilerVersion: "0.2.0", compilerHash: "aa".repeat(32), memoryIrHash: "bb".repeat(32) }
              : req.action === "save_image"
                ? {
                    bytes: makeFlkmHeader("aa".repeat(32), "bb".repeat(32)),
                    compilerVersion: "0.2.0",
                    compilerHash: "aa".repeat(32),
                    memoryIrHash: "bb".repeat(32),
                    moduleCount: 1,
                    skippedHostResources: [],
                  }
                : {
                    outcome: {
                      kind: "value",
                      wireValue: { kind: "number", text: "42" },
                      formatted: "42 : Int",
                      displayType: "Int",
                      typeLinks: [],
                      stdout: "",
                      stderr: "",
                    },
                    warnings: [],
                  };
            port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>);
          });
        },
      };
      return port;
    },
  });

  const bootRestore = await host.restoreAutosavedSession("en");
  assert.equal(bootRestore.kind, "unavailable");
  assert.equal(host.storageAvailable, false);

  // Phrase evaluation still works normally!
  const evalOut = await host.submit("40 + 2");
  assert.equal(evalOut.kind, "value");
  if (evalOut.kind === "value") {
    assert.equal(evalOut.formatted, "42 : Int");
  }

  // `:image save` gracefully reports storage unavailable without throwing.
  const saveOut = await host.saveNamedImage("demo", "en");
  assert.equal(saveOut.ok, false);
  assert.equal(saveOut.storageAvailable, false);
  assert.match(saveOut.message, /not saved/i);

  host.dispose();
});

test("compiled wasm ReplSession + ReplVmSession round-trip live Ref state and phrase metadata through .fvm bytes", async (t) => {
  const here = path.dirname(fileURLToPath(import.meta.url));
  const repo = path.join(here, "../..");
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
      type_of(expr: string): string;
      export_phrase_interfaces(): Uint8Array;
      export_repl_meta(): Uint8Array;
      import_image_meta(meta: Uint8Array): string;
    };
  };
  const vmMod = (await import(vmJs)) as {
    default: (bytes: BufferSource) => Promise<unknown>;
    ReplVmSession: new (cfg?: string) => {
      start_phrase(cbor: string, req: string): string;
      step_phrase(fuel: number): string;
      save_repl_image(ifaces: Uint8Array, meta: Uint8Array): Uint8Array;
      load_repl_image(bytes: Uint8Array): string;
      shutdown(): void;
    };
  };

  await compilerMod.default(readFileSync(compilerWasm));
  await vmMod.default(readFileSync(vmWasm));

  const runVmExpr = (
    session: InstanceType<typeof compilerMod.ReplSession>,
    vm: InstanceType<typeof vmMod.ReplVmSession>,
    source: string,
  ): Record<string, unknown> => {
    const compiled = JSON.parse(session.submit(source)) as {
      ok: boolean;
      phrase: {
        is_task: boolean;
        show_fn: string | null;
        type_descriptor: unknown;
        let_bang?: { rhs_binding: string; val_binding: string; binders: ReadonlyArray<string> } | null;
      };
      vm: {
        module: string;
        entry: unknown;
        show_entry: unknown;
        root: unknown;
        memory_ir_cbor_b64: string;
        let_bang?: { rhs_entry: unknown; val_entry: unknown; binder_entries: ReadonlyArray<unknown> } | null;
      };
    };
    assert.equal(compiled.ok, true);
    const req = compiled.vm.let_bang != null
      ? {
          kind: "let_bang",
          module: compiled.vm.module,
          root: compiled.vm.root ?? null,
          await_task: compiled.phrase.is_task,
          limits: null,
          let_bang: {
            rhs_entry: compiled.vm.let_bang.rhs_entry,
            val_entry: compiled.vm.let_bang.val_entry,
            binder_entries: compiled.vm.let_bang.binder_entries,
            binder_types: [],
          },
        }
      : {
          kind: "expression",
          module: compiled.vm.module,
          entry: compiled.vm.entry,
          show_entry: compiled.vm.show_entry,
          root: compiled.vm.root,
          await_task: compiled.phrase.is_task,
          type_descriptor: compiled.phrase.type_descriptor,
        };
    const started = JSON.parse(vm.start_phrase(compiled.vm.memory_ir_cbor_b64, JSON.stringify(req))) as {
      ok: boolean;
    };
    assert.equal(started.ok, true);
    for (;;) {
      const stepped = JSON.parse(vm.step_phrase(50_000)) as {
        status: string;
        outcome?: Record<string, unknown>;
      };
      if (stepped.status === "completed") return stepped.outcome!;
    }
  };

  const session1 = new compilerMod.ReplSession();
  const vm1 = new vmMod.ReplVmSession();
  // `Ref` is a module of `std` that its prelude does not bring
  assert.equal((JSON.parse(session1.submit("import Ref")) as { ok: boolean }).ok, true);
  assert.equal(runVmExpr(session1, vm1, "let! counter = Ref.make 10").kind, "letBang");
  assert.equal(runVmExpr(session1, vm1, "Ref.update counter (+ 32)").kind, "value");

  const fvmBytes = vm1.save_repl_image(session1.export_phrase_interfaces(), session1.export_repl_meta());
  assert.ok(fvmBytes.byteLength > 72);
  assert.notEqual(readImageHeaderHashes(fvmBytes), null);

  const session2 = new compilerMod.ReplSession();
  const vm2 = new vmMod.ReplVmSession();
  const loaded = JSON.parse(vm2.load_repl_image(fvmBytes)) as {
    restoredValues: number;
    replMetaB64: string;
  };
  assert.ok(loaded.restoredValues >= 1);
  const metaBytes = new Uint8Array(Buffer.from(loaded.replMetaB64, "base64"));
  const metaJson = JSON.parse(session2.import_image_meta(metaBytes)) as {
    phrases: ReadonlyArray<{ source: string }>;
  };
  assert.equal(metaJson.phrases.length, 3);
  assert.equal((JSON.parse(session2.type_of("counter")) as { text: string }).text, "Ref Int");

  const readBack = runVmExpr(session2, vm2, "Ref.get counter") as {
    kind: string;
    wireValue: { kind: string; text: string };
  };
  assert.equal(readBack.kind, "value");
  assert.equal(readBack.wireValue.text, "42");

  vm1.shutdown();
  vm2.shutdown();
});

test("an autosaved session comes back with its packages and unsaved source pane; an older record is no session", async () => {
  const selections: Array<ReadonlyArray<string>> = [];
  const makeVmWorker = (): WorkerPort<VmWorkerRequest, VmWorkerEvent> => {
    const port: WorkerPort<VmWorkerRequest, VmWorkerEvent> = {
      onmessage: null,
      onerror: null,
      terminate() {},
      postMessage(req: VmWorkerRequest) {
        const reply = (result: unknown): void => {
          queueMicrotask(() => port.onmessage?.({ data: { id: req.id, ok: true, result } } as MessageEvent<VmWorkerEvent>));
        };
        if (req.action === "init") {
          if (req.packages !== undefined) selections.push(req.packages);
          return reply({ ready: true, compilerVersion: "0.3.0", compilerHash: "", memoryIrHash: "", offeredPackages: ["std", "stream", "http"] } satisfies VmInitResult);
        }
        if (req.action === "select_packages") {
          selections.push(req.packages);
          // the compiler adds what the selection uses
          return reply(req.packages.includes("http") ? ["std", "stream", "http"] : req.packages);
        }
        return reply({});
      },
    };
    return port;
  };
  const storage = createMemoryReplStorage();
  const cell = { id: 1, input: "1 + 1", backend: "vm" as const, tag: "value", formatted: "2 : Int", value_text: "2", display_type: "Int", foldable: false, fold_summary: "", fold_full: "", stdout: "", stderr: "", message: "" };

  const first = new ReplSessionHost({ storage, createVmWorker: makeVmWorker });
  assert.deepEqual(await first.offeredPackages(), ["std", "stream", "http"]);
  assert.deepEqual(first.packages, ["std"]);
  assert.deepEqual(await first.selectPackages(["std", "http"]), ["std", "stream", "http"]);
  const pane = { source: "module Scratch exposing (..)\n", watches: ["Scratch.price 21"] };
  assert.equal(await first.saveAutosaveSession([cell], ["1 + 1"], pane), true);
  first.dispose();

  const second = new ReplSessionHost({ storage, createVmWorker: makeVmWorker });
  const restored = await second.restoreAutosavedSession("en");
  assert.deepEqual(second.packages, ["std", "stream", "http"]);
  assert.ok(restored.kind === "restored_fallback");
  assert.deepEqual(restored.pane, pane);
  second.dispose();

  // a pane alone is a session worth restoring
  await first.clearAutosavedSession();
  const paneOnly = new ReplSessionHost({ storage, createVmWorker: makeVmWorker });
  assert.equal(await paneOnly.saveAutosaveSession([], [], pane), true);
  const fromPane = await paneOnly.restoreAutosavedSession("en");
  assert.ok(fromPane.kind === "restored_fallback");
  assert.deepEqual(fromPane.pane, pane);
  paneOnly.dispose();

  const loaded = await storage.loadAutosave();
  assert.ok(loaded.ok && loaded.value !== null);
  const { packages: _, source: __, ...older } = loaded.value;
  await storage.saveAutosave(older as typeof loaded.value);
  assert.deepEqual(await storage.loadAutosave(), { ok: true, value: null });
  const third = new ReplSessionHost({ storage, createVmWorker: makeVmWorker });
  assert.equal((await third.restoreAutosavedSession("en")).kind, "empty");
  assert.deepEqual(third.packages, ["std"]);
  third.dispose();
});
