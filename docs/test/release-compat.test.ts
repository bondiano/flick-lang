// Verifies that the latest tagged release browser compiler (`docs/public/compiler/release/`)
// checks and compiles every browser tour lesson not pinned to `"main"`, and that emitted
// JavaScript executes cleanly against this checkout's `@flick-lang/runtime`.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import { BackendComponent, base64ToBytes, bytesToBase64, type BackendPin, type BuildRequest } from "../src/playground/backend-component.ts";
import { lessons } from "../tour/load.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const docsRoot = path.join(here, "..");
const repoRoot = path.join(docsRoot, "..");
const releaseDir = path.join(docsRoot, "public/compiler/release");
const manifestPath = path.join(releaseDir, "manifest.json");

interface ReleaseManifest {
  readonly tag: string;
  readonly version: string;
  readonly protocol: "b64" | "blob";
  readonly wasm: string;
  readonly glue: string;
  readonly backendWasm: string;
  readonly backendPin: string;
}

interface ReleaseSession {
  select_packages?(names: string[]): string[];
  update(source: string): string;
  prepare_emit(profile: string, include_declarations: boolean): string;
  take_prepared_blob?(): Uint8Array;
  finish_emit?(profile: string, include_declarations: boolean, result_json: string): string;
  finish_emit_with_bytes?(
    profile: string,
    include_declarations: boolean,
    result_json: string,
    reply_blob: Uint8Array,
  ): string;
}

interface ReleaseModule {
  readonly default: (input: { readonly module_or_path: Uint8Array }) => Promise<unknown>;
  readonly Session: new () => ReleaseSession;
  readonly compiler_version: () => string;
}

const hasRelease = existsSync(manifestPath);

test("release browser compiler checks tour lessons and runs emitted JS on bundled runtime", { skip: !hasRelease }, async () => {
  const manifest = JSON.parse(readFileSync(manifestPath, "utf8")) as ReleaseManifest;
  const mod = (await import(pathToFileURL(path.join(releaseDir, manifest.glue)).href)) as ReleaseModule;
  const wasmBytes = new Uint8Array(readFileSync(path.join(releaseDir, manifest.wasm)));
  await mod.default({ module_or_path: wasmBytes });
  assert.equal(mod.compiler_version(), manifest.version);

  const pin = JSON.parse(readFileSync(path.join(releaseDir, manifest.backendPin), "utf8")) as BackendPin;
  const backendBytes = new Uint8Array(readFileSync(path.join(releaseDir, manifest.backendWasm)));
  const backend = await BackendComponent.load(backendBytes, pin);

  const session = new mod.Session();
  const updateLesson = (source: string, packages: ReadonlyArray<string> = ["std"]) => {
    // Older releases predate the package picker and make all packages visible.
    session.select_packages?.([...packages]);
    return session.update(source);
  };

  // 1. Every tour lesson not pinned to `"main"` must check with the expected status on the release compiler.
  const tourLessons = lessons().filter((entry) => entry.compiler !== "main" && entry.file !== undefined && entry.expect !== "local");
  assert.ok(tourLessons.length > 20, "expected browser tour lessons");

  for (const entry of tourLessons) {
    const source = readFileSync(entry.file!, "utf8");
    const events = JSON.parse(updateLesson(source, entry.packages)) as Array<{ code: string; severity: string; message: string }>;
    const errors = events.filter((ev) => ev.severity === "error");
    if (entry.expect.startsWith("fail ")) {
      const expectedCode = entry.expect.slice("fail ".length);
      assert.ok(
        errors.some((ev) => ev.code === expectedCode),
        `${entry.id}: expected ${expectedCode} on ${manifest.tag}, got ${JSON.stringify(errors)}`,
      );
    } else {
      assert.deepEqual(
        errors,
        [],
        `${entry.id}: unexpected errors on ${manifest.tag} (mark "compiler": "main" in tour/index.json if this lesson uses unreleased features): ${JSON.stringify(errors)}`,
      );
    }
  }

  // 2. Compile representative `run` lessons with the release compiler + release JS backend and execute on current runtime.
  const runnableSample = ["hello", "numbers", "records", "services", "handlers", "concurrency", "schema", "config"];
  const tmpBase = path.join(repoRoot, "target/tmp/release-compat");
  rmSync(tmpBase, { recursive: true, force: true });

  for (const id of runnableSample) {
    const entry = tourLessons.find((l) => l.id === id);
    assert.ok(entry?.file && entry.stdout, `expected runnable lesson ${id}`);
    const source = readFileSync(entry.file, "utf8");
    updateLesson(source, entry.packages);
    const prepared = JSON.parse(session.prepare_emit("debug", false)) as {
      status: string;
      emitted?: { files: Record<string, string> | null; entry: string | null };
      request?: Omit<BuildRequest, "program"> & { program: ReadonlyArray<number> };
      program_b64?: string;
      inputs?: Readonly<Record<string, string>>;
      program_range?: readonly [number, number];
      input_ranges?: Readonly<Record<string, readonly [number, number]>>;
    };

    let emittedFiles: Record<string, string> | null = null;
    let entryFile: string | null = null;

    if (prepared.status === "done") {
      emittedFiles = prepared.emitted?.files ?? null;
      entryFile = prepared.emitted?.entry ?? null;
    } else if (manifest.protocol === "b64" && session.finish_emit) {
      const req: BuildRequest = { ...prepared.request!, program: base64ToBytes(prepared.program_b64 ?? "") };
      const inputs = new Map(Object.entries(prepared.inputs ?? {}).map(([k, v]) => [k, base64ToBytes(v)]));
      const checked = await backend.checkTarget(req, inputs);
      assert.ok(checked.ok, `${id}: release backend checkTarget failed`);
      const generated = await backend.generate(req, inputs);
      assert.ok(generated.ok, `${id}: release backend generate failed`);
      const payload = {
        status: "ok",
        descriptor: backend.descriptor,
        result: {
          ...generated.value,
          artifacts: generated.value.artifacts.map((a) => ({ id: a.id, path: a.path, kind: a.kind, bytes: [] })),
        },
        artifact_bytes_b64: generated.value.artifacts.map((a) => bytesToBase64(a.bytes)),
      };
      const done = JSON.parse(session.finish_emit("debug", false, JSON.stringify(payload))) as {
        files: Record<string, string> | null;
        entry: string | null;
      };
      emittedFiles = done.files;
      entryFile = done.entry;
    } else if (session.take_prepared_blob && session.finish_emit_with_bytes) {
      const blob = session.take_prepared_blob();
      const slice = (range: readonly [number, number]): Uint8Array => blob.subarray(range[0], range[0] + range[1]);
      const req: BuildRequest = { ...prepared.request!, program: slice(prepared.program_range ?? [0, 0]) };
      const inputs = new Map(Object.entries(prepared.input_ranges ?? {}).map(([k, r]) => [k, slice(r)]));
      const checked = await backend.checkTarget(req, inputs);
      assert.ok(checked.ok, `${id}: release backend checkTarget failed`);
      const generated = await backend.generate(req, inputs);
      assert.ok(generated.ok, `${id}: release backend generate failed`);
      const total = generated.value.artifacts.reduce((sum, a) => sum + a.bytes.byteLength, 0);
      const outBlob = new Uint8Array(total);
      const ranges: Array<readonly [number, number]> = [];
      let off = 0;
      for (const a of generated.value.artifacts) {
        outBlob.set(a.bytes, off);
        ranges.push([off, a.bytes.byteLength]);
        off += a.bytes.byteLength;
      }
      const payload = {
        status: "ok",
        descriptor: backend.descriptor,
        result: {
          ...generated.value,
          artifacts: generated.value.artifacts.map((a) => ({ id: a.id, path: a.path, kind: a.kind, bytes: [] })),
        },
        artifact_ranges: ranges,
      };
      const done = JSON.parse(session.finish_emit_with_bytes("debug", false, JSON.stringify(payload), outBlob)) as {
        files: Record<string, string> | null;
        entry: string | null;
      };
      emittedFiles = done.files;
      entryFile = done.entry;
    }

    assert.ok(emittedFiles && entryFile, `${id}: release compiler emitted no runnable files`);
    const outDir = path.join(tmpBase, id);
    for (const [relPath, contents] of Object.entries(emittedFiles)) {
      const target = path.join(outDir, relPath);
      mkdirSync(path.dirname(target), { recursive: true });
      writeFileSync(target, contents);
    }
    const stdout = execFileSync("node", [path.join(here, "run-linked.ts"), outDir, entryFile], {
      cwd: here,
      encoding: "utf8",
    });
    assert.equal(stdout, readFileSync(entry.stdout, "utf8"), `${id}: runtime output mismatch on ${manifest.tag}`);
  }

  // 3. Post-v0.3.0 `main`-only syntax (`linear type`) is rejected by `v0.3.0`.
  if (manifest.tag === "v0.3.0") {
    const linearEvents = JSON.parse(
      session.update("module Main exposing (Token)\nlinear type Token = Token\n"),
    ) as Array<{ severity: string }>;
    assert.ok(
      linearEvents.some((ev) => ev.severity === "error"),
      "v0.3.0 should reject post-0.3.0 `linear type` syntax",
    );
  }
});
