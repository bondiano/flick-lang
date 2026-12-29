import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { needsPreview, packages } from "../src/playground/loader.ts";
import { PluginComponent } from "../src/playground/plugin-component.ts";

import {
  BackendComponent,
  extractCoreModule,
  sha256Hex,
  type BackendPin,
  type BuildRequest,
} from "../src/playground/backend-component.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");
const wasmPath = path.join(repoRoot, "backends/js/package/component.wasm");
const pinPath = path.join(repoRoot, "backends/js/package/backend.json");
const playgroundWasmDir = path.join(repoRoot, "docs/src/playground/wasm");

const componentBytes = new Uint8Array(readFileSync(wasmPath));
const componentPin = JSON.parse(readFileSync(pinPath, "utf8")) as BackendPin;

const loadPlaygroundWasm = async () => {
  const mod = await import("../src/playground/wasm/flick_wasm.js");
  const bgBytes = new Uint8Array(readFileSync(path.join(playgroundWasmDir, "flick_wasm_bg.wasm")));
  await mod.default({ module_or_path: bgBytes });
  return mod;
};

test("official JS component loads with verified SHA-256 and lifts full descriptor", async () => {
  const backend = await BackendComponent.load(componentBytes, componentPin);
  assert.deepEqual(backend.descriptor.identity, componentPin.identity);
  assert.ok(backend.descriptor.environments.some((e) => e.backend === "js" && e.platform === "browser"));
  assert.deepEqual(backend.descriptor.profiles, ["Debug", "Release"]);
  assert.ok(backend.descriptor.projections.some((p) => p.name === "flick.javascript" && p.version === "0.2.0"));
  assert.ok(backend.descriptor.value_abi !== null);
  assert.equal(backend.descriptor.value_abi.abi.name, "flick.javascript-ffi");
});

test("tampered component bytes are refused with explicit SHA-256 mismatch", async () => {
  const tampered = componentBytes.slice();
  tampered[tampered.length - 1] = (tampered[tampered.length - 1]! ^ 0xff) & 0xff;
  await assert.rejects(
    BackendComponent.load(tampered, componentPin),
    /SHA-256 mismatch/,
  );
});

test("mismatched identity pin is refused even when SHA-256 matches", async () => {
  const wrongIdentity: BackendPin = {
    identity: { id: "flick/other", version: componentPin.identity.version },
    sha256: componentPin.sha256,
  };
  await assert.rejects(
    BackendComponent.load(componentBytes, wrongIdentity),
    /identity mismatch/,
  );
});

test("malformed component header and forbidden imports are refused", async () => {
  assert.throws(
    () => extractCoreModule(new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7])),
    /Invalid WebAssembly component binary header/,
  );
  // Minimal core Wasm module importing `wasi:filesystem/types#open` -> `() -> ()`
  const coreModule = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    // type section: 1 type () -> ()
    0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
    // import section: "wasi:fs" "open" func 0
    0x02, 0x10, 0x01,
    0x07, ...new TextEncoder().encode("wasi:fs"),
    0x04, ...new TextEncoder().encode("open"),
    0x00, 0x00,
  ]);
  const component = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00,
    0x01, coreModule.length,
    ...coreModule,
  ]);
  const sha = await sha256Hex(component);
  await assert.rejects(
    BackendComponent.load(component, { identity: componentPin.identity, sha256: sha }),
    /forbidden import wasi:fs#open/,
  );
});

test("declared input manifest refuses undeclared, unavailable, and tampered inputs", async () => {
  const good = new TextEncoder().encode("hello");
  const goodSha = await sha256Hex(good);
  const reader = BackendComponent.createManifestReader(
    [
      { id: "source/0", kind: "Source", sha256: goodSha, size: good.byteLength },
      { id: "source/missing", kind: "Source", sha256: goodSha, size: good.byteLength },
      { id: "source/tampered", kind: "Source", sha256: goodSha, size: good.byteLength },
    ],
    new Map([
      ["source/0", good],
      ["source/tampered", new TextEncoder().encode("world")],
    ]),
  );
  assert.deepEqual(await reader("source/0"), { ok: true, bytes: good });
  assert.deepEqual(await reader("undeclared/secret"), { ok: false, code: 0 });
  assert.deepEqual(await reader("source/missing"), { ok: false, code: 1 });
  assert.deepEqual(await reader("source/tampered"), { ok: false, code: 2 });
});

test("official JS component exposes session emitPhrase lazily and validates PhraseRequest boundary", async () => {
  const backend = await BackendComponent.load(componentBytes, componentPin);
  const res = await backend.emitPhrase({
    backend: componentPin,
    phrase_id: 1,
    module: "Repl.P1",
    kind: "Expression",
    entry: "it",
    is_task: false,
    show_entry: null,
    exports: [],
    program: new Uint8Array([0xff]),
    prior_phrases: [],
    options: [{ key: "session.chunk_seq", value: "1" }],
  });
  assert.equal(res.ok, false);
  assert.ok(res.diagnostics.length >= 1);
  assert.equal(res.diagnostics[0]?.code, "P012");
});

test("playground prepare_emit -> component.wasm -> finish_emit_with_bytes round-trips debug, release, and guest diagnostics", async () => {
  if (!existsSync(path.join(playgroundWasmDir, "flick_wasm_bg.wasm"))) {
    // Only skipped when running `docs` tests standalone without `just docs-wasm`.
    return;
  }
  const { Session } = await loadPlaygroundWasm();
  const backend = await BackendComponent.load(componentBytes, componentPin);

  const runRoundTrip = async (source: string, profile: "debug" | "release", includeDeclarations = false, ui = false) => {
    const session = new Session();
    if (ui) {
      const manifest = JSON.parse(readFileSync(path.join(playgroundWasmDir, "ui-manifest.json"), "utf8")) as { sha256: string };
      const plugin = await PluginComponent.load("ui", readFileSync(path.join(playgroundWasmDir, "ui-plugin.wasm")), manifest.sha256);
      session.register_package("ui", readFileSync(path.join(playgroundWasmDir, "ui-sources.json"), "utf8"));
      session.register_plugin("ui", plugin);
      session.select_packages(["std", "ui"]);
    }
    session.update(source);
    const prepared = JSON.parse(session.prepare_emit(profile, includeDeclarations)) as
      | { readonly status: "done"; readonly emitted: Record<string, unknown> }
      | {
          readonly status: "ready";
          readonly pin: BackendPin;
          readonly request: Omit<BuildRequest, "program"> & { readonly program: ReadonlyArray<number> };
          readonly program_range: readonly [number, number];
          readonly input_ranges: Readonly<Record<string, readonly [number, number]>>;
        };
    if (prepared.status === "done") return prepared.emitted;

    const preparedBlob = session.take_prepared_blob();
    const [progStart, progLen] = prepared.program_range;
    const request: BuildRequest = {
      ...prepared.request,
      program: new Uint8Array(preparedBlob.buffer, preparedBlob.byteOffset + progStart, progLen),
    };
    const inputs = new Map<string, Uint8Array>();
    for (const [id, [start, len]] of Object.entries(prepared.input_ranges)) {
      inputs.set(id, new Uint8Array(preparedBlob.buffer, preparedBlob.byteOffset + start, len));
    }
    const checked = await backend.checkTarget(request, inputs);
    let reply: unknown;
    let replyBlob = new Uint8Array(0);
    if (!checked.ok) {
      reply = { status: "err", descriptor: backend.descriptor, diagnostics: checked.diagnostics };
    } else {
      const generated = await backend.generate(request, inputs);
      if (!generated.ok) {
        reply = { status: "err", descriptor: backend.descriptor, diagnostics: generated.diagnostics };
      } else {
        const artifacts = generated.value.artifacts;
        let total = 0;
        for (const a of artifacts) total += a.bytes.byteLength;
        replyBlob = new Uint8Array(total);
        const artifact_ranges: Array<readonly [number, number]> = [];
        let offset = 0;
        for (const a of artifacts) {
          replyBlob.set(a.bytes, offset);
          artifact_ranges.push([offset, a.bytes.byteLength]);
          offset += a.bytes.byteLength;
        }
        reply = {
          status: "ok",
          descriptor: backend.descriptor,
          result: {
            ...generated.value,
            artifacts: artifacts.map((a) => ({ id: a.id, path: a.path, kind: a.kind, bytes: [] })),
          },
          artifact_ranges,
        };
      }
    }
    return JSON.parse(
      session.finish_emit_with_bytes(profile, includeDeclarations, JSON.stringify(reply), replyBlob),
    ) as Record<string, unknown>;
  };

  const program = [
    "module Main exposing (answer, main)",
    "import Host",
    "import Platform",
    "answer : Int",
    "let answer = 21 * 2",
    "main : Unit ->{Host.Console} Unit",
    "let main () = Platform.stdout_line (show answer)",
  ].join("\n") + "\n";

  for (const profile of ["debug", "release"] as const) {
    const emitted = await runRoundTrip(program, profile, true);
    assert.deepEqual(emitted.diagnostics, []);
    assert.equal(emitted.entry, "flick-main.js");
    assert.equal(typeof emitted.js, "string");
    assert.equal(typeof emitted.dts, "string");
    assert.equal(emitted.declaration_entry, "Main.d.ts");
    const files = emitted.files as Record<string, string>;
    assert.ok(files["Main.js"]);
    assert.ok(files["flick-main.js"]);
    assert.ok(files["_flick/Platform.js"]);
    if (profile === "release") {
      // Constant folding in the release optimizer inside component.wasm folds 21 * 2 -> 42.
      assert.match(files["Main.js"]!, /\b42\b/);
    }
  }

  // The browser mount must use the matching rt host. An older backend
  // selected the Effect bridge here, leaving the preview frame empty.
  const counter = readFileSync(path.join(here, "../src/playground/examples/counter.fl"), "utf8");
  for (const profile of ["debug", "release"] as const) {
    const emitted = await runRoundTrip(counter, profile, false, true);
    assert.deepEqual(emitted.diagnostics, []);
    assert.equal(emitted.entry, "flick-main.js");
    const files = emitted.files as Record<string, string>;
    assert.equal(needsPreview(files, "flick-main.js"), true);
    assert.ok(packages(files, "flick-main.js").includes("@flick-lang/runtime/rt/browser"));
  }

  // The browser compiler lowers without types, and a storage primitive must keep its operands.
  const storage = [
    "module Main exposing (main)",
    "import Host",
    "import Local.Array exposing (IndexError)",
    "import MutableArray",
    "import Platform",
    "squares : Int ->{; IndexError} List Int",
    "let squares n = mut {",
    "  let out = Local.Array.make n 0",
    "  for i <- 0..<n do Local.Array.set out i (i * i)",
    "  Local.Array.to_list out",
    "}",
    "main : Unit ->{Host.Console, State} Unit",
    "let main () = Platform.stdout_line (show (MutableArray.to_list (MutableArray.from_list (try squares 3 with | IndexError _ -> []))))",
  ].join("\n") + "\n";
  for (const profile of ["debug", "release"] as const) {
    const emitted = await runRoundTrip(storage, profile);
    assert.deepEqual(emitted.diagnostics, [], profile);
    assert.equal(typeof emitted.js, "string");
  }

  // `@inline never` keeps one copy of a body held in a record; a list operation is a loop.
  const hinted = [
    "module Main exposing (doubled, held, main)",
    "import Host",
    "import List",
    "import Platform",
    "@inline never",
    "hidden : Int -> Int",
    "let hidden n = n * 7919 + 1",
    "ops : Int -> { run : Int -> Int; by : Int }",
    "let ops by = { run = hidden; by = by }",
    "held : Int -> Int",
    "let held = (ops 2).run",
    "doubled : List Int -> List Int",
    "let doubled xs = List.map (fun x -> x * 2 + 1) xs",
    "main : Unit ->{Host.Console} Unit",
    "let main () = Platform.stdout_line (show (held 1))",
  ].join("\n") + "\n";
  const kept = await runRoundTrip(hinted, "release");
  const code = (kept.files as Record<string, string>)["Main.js"]!;
  assert.equal(code.match(/7919/g)?.length, 1, code);
  assert.match(code, /for \(let/);

  // Guest diagnostic mapping: invalid inline JS syntax is rejected by `component.wasm`
  // with `FLICK-F011` and mapped back to UTF-16 offsets after a surrogate-pair emoji.
  const badInline = [
    "module Main exposing (bad)",
    "// привет 🚀",
    "bad : Int -> Int",
    "foreign pure bad from inline \"(x) => (\"",
  ].join("\n") + "\n";
  const rejected = await runRoundTrip(badInline, "debug");
  assert.equal(rejected.js, null);
  const diags = rejected.diagnostics as Array<{ readonly code: string; readonly from?: number; readonly to?: number }>;
  const f011 = diags.find((d) => d.code === "FLICK-F011");
  assert.ok(f011, `expected FLICK-F011 guest diagnostic, got ${JSON.stringify(diags)}`);
  assert.equal(typeof f011.from, "number");
  assert.equal(typeof f011.to, "number");
  assert.ok(f011.from! > 0 && f011.to! >= f011.from!);
});
