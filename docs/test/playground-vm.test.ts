// End-to-end whole-program browser Flick VM execution tests (#2541):
// - Console program execution without LLVM (with global `fetch` completely blocked)
// - `#2530` closed handler (`control adjust`) exact output (`15158`) on Flick VM
// - Ordinary compile & runtime failures with source spans
// - Filtered VM test suite execution
// - Interruptible infinite loop with LIFO finalizers + clean second run after cancel
// - Fuel and heap memory limit enforcement
// - Explicit refusal of JS-only foreign bindings before execution
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  createVmRunner,
  type VmRunLimits,
  type VmRunnerReply,
  type VmRuntimeModule,
} from "../src/playground/vm-runner.worker.ts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.join(here, "../..");

interface RawBuildVm {
  readonly ok: boolean;
  readonly module: string | null;
  readonly entry: string | null;
  readonly rootModule: string | null;
  readonly rootName: string | null;
  readonly mode: "main" | "tests";
  readonly diagnostics: ReadonlyArray<{
    readonly code: string;
    readonly severity: string;
    readonly message: string;
    readonly from?: number;
    readonly to?: number;
    readonly path?: string;
  }>;
  readonly unsupportedReason: string | null;
}

interface CompilerWasmApi {
  readonly default: (input: { readonly module_or_path: BufferSource }) => Promise<unknown>;
  readonly Session: new () => {
    update(source: string): string;
    select_packages(names: Array<string>): Array<string>;
    build_vm(profile: string, mode: string): string;
    take_prepared_vm_blob(): Uint8Array;
    free(): void;
  };
}

interface VmWasmApi extends VmRuntimeModule {
  readonly default: (input: { readonly module_or_path: BufferSource }) => Promise<unknown>;
}

const compilerJsPath = path.join(repo, "docs/src/playground/wasm/flick_wasm.js");
const compilerWasmPath = path.join(repo, "docs/src/playground/wasm/flick_wasm_bg.wasm");
const vmJsPath = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm.js");
const vmWasmPath = path.join(repo, "docs/src/playground/wasm/flick_vm_wasm_bg.wasm");
const hasWasm = existsSync(compilerJsPath) && existsSync(vmJsPath);

let loadedWasm: Promise<{ readonly compiler: CompilerWasmApi; readonly vm: VmWasmApi }> | undefined;

const loadWasm = (): Promise<{ readonly compiler: CompilerWasmApi; readonly vm: VmWasmApi }> => {
  loadedWasm ??= (async () => {
    const compiler = (await import(compilerJsPath)) as CompilerWasmApi;
    const vm = (await import(vmJsPath)) as VmWasmApi;
    await compiler.default({ module_or_path: readFileSync(compilerWasmPath) });
    await vm.default({ module_or_path: readFileSync(vmWasmPath) });
    return { compiler, vm };
  })();
  return loadedWasm;
};

const runWholeProgramOnVm = async (
  source: string,
  options: {
    readonly profile?: "debug" | "release";
    readonly mode?: "main" | "tests";
    readonly filter?: string;
    readonly packages?: ReadonlyArray<string>;
    readonly limits?: VmRunLimits;
  } = {},
): Promise<{
  readonly build: RawBuildVm;
  readonly stdout: string;
  readonly stderr: string;
  readonly status: string;
  readonly detail: string;
}> => {
  const { compiler, vm } = await loadWasm();
  const session = new compiler.Session();
  try {
    if (options.packages) session.select_packages([...options.packages]);
    session.update(source);
    const build = JSON.parse(
      session.build_vm(options.profile ?? "debug", options.mode ?? "main"),
    ) as RawBuildVm;
    if (!build.ok || build.module === null || build.entry === null) {
      return { build, stdout: "", stderr: "", status: "not-run", detail: build.unsupportedReason ?? "" };
    }
    const blob = session.take_prepared_vm_blob().slice().buffer;
    let stdout = "";
    let stderr = "";
    const { promise, resolve } = Promise.withResolvers<{ status: string; detail: string }>();
    const runner = createVmRunner(
      async () => vm,
      (reply) => {
        if (reply.stream === "stdout") stdout += reply.text;
        else if (reply.stream === "stderr") stderr += reply.text;
        else resolve({ status: reply.status, detail: reply.detail });
      },
    );
    runner.handleMessage({
      action: "run",
      revision: 1,
      blob,
      module: build.module,
      entry: build.entry,
      rootModule: build.rootModule,
      rootName: build.rootName,
      mode: build.mode,
      ...(options.filter ? { filter: options.filter } : {}),
      ...(options.limits ? { limits: options.limits } : {}),
    });
    const done = await promise;
    runner.dispose();
    return { build, stdout, stderr, status: done.status, detail: done.detail };
  } finally {
    session.free();
  }
};

test(
  "whole-program Flick VM executes console program, #2530 closed handler, ordinary failures with spans, filtered tests, limits, and cancellation with LLVM/network blocked",
  { skip: !hasWasm },
  async () => {
    const originalFetch = globalThis.fetch;
    let fetchCalls = 0;
    globalThis.fetch = (async () => {
      fetchCalls += 1;
      throw new Error("Network and LLVM downloads are completely blocked");
    }) as typeof fetch;

    try {
      // 1. Console program
      const consoleRes = await runWholeProgramOnVm(`module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "Hello from Flick VM"
  Platform.stdout_line (show (20 + 22))
`);
      assert.equal(consoleRes.build.ok, true);
      assert.equal(consoleRes.status, "exit");
      assert.equal(consoleRes.detail, "0");
      assert.equal(consoleRes.stdout, "Hello from Flick VM\n42\n");

      // 2. #2530 closed handler (control adjust) without LLVM
      const handlerRes = await runWholeProgramOnVm(
        `module Main exposing (main)

import Host
import Platform

effect Policy =
  control adjust : Int -> Int

score : Int -> Int -> Int
let score n seed =
  try
    let mut i = 0
    let mut x = seed
    while i < n do
      x = Policy.adjust ((x * 173 + 13849) % 65521)
      i = i + 1
    x
  with
  | Policy.adjust x -> resume (if x < 16384 then x + 23 else x - 7)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (score 1048576 12345))
`,
        { profile: "release", limits: { wallTimeMs: 60_000 } },
      );
      assert.equal(handlerRes.build.ok, true);
      assert.equal(handlerRes.status, "exit", handlerRes.detail);
      assert.equal(handlerRes.stdout, "15158\n");

      // 3. Ordinary compile failure with UTF-16 source spans
      const compileFail = await runWholeProgramOnVm(`module Main exposing (main)

// 😀
main : Int
let main = "not-an-int"
`);
      assert.equal(compileFail.build.ok, false);
      assert.equal(compileFail.build.unsupportedReason, null);
      assert.ok(compileFail.build.diagnostics.length > 0);
      const firstDiag = compileFail.build.diagnostics[0]!;
      assert.equal(firstDiag.code, "FLICK-T003");
      assert.equal(typeof firstDiag.from, "number");
      assert.equal(typeof firstDiag.to, "number");
      assert.ok((firstDiag.to ?? 0) > (firstDiag.from ?? 0));

      // 4. Ordinary runtime failure with source spans (`todo` and failing test `place`)
      const runtimeFail = await runWholeProgramOnVm(`module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "before failure"
  todo "implement me"
`);
      assert.equal(runtimeFail.build.ok, true);
      assert.equal(runtimeFail.status, "failure");
      assert.equal(runtimeFail.stdout, "before failure\n");
      assert.match(runtimeFail.detail, /implement me|Main\.fl/i);

      const suiteSrc = `module Main exposing (main)

import Test exposing (expect, to)
import Host
import Platform

suite "checks" {
  test "alpha ok" {
    expect (1 + 1) |> to.equal 2
  }
  test "beta fails" {
    expect (1 + 1) |> to.equal 3
  }
}

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "ok"
`;
      const failingSuite = await runWholeProgramOnVm(suiteSrc, { mode: "tests" });
      assert.equal(failingSuite.status, "exit");
      assert.equal(failingSuite.detail, "1");
      assert.match(failingSuite.stdout, /✓ Main > checks > alpha ok/);
      assert.match(failingSuite.stdout, /✗ Main > checks > beta fails/);
      assert.match(failingSuite.stdout, /at Main:\d+/);

      const filteredSuite = await runWholeProgramOnVm(suiteSrc, { mode: "tests", filter: "alpha" });
      assert.equal(filteredSuite.status, "exit");
      assert.equal(filteredSuite.detail, "0");
      assert.match(filteredSuite.stdout, /✓ Main > checks > alpha ok/);
      assert.doesNotMatch(filteredSuite.stdout, /beta fails/);

      // 5. Interruptible infinite loop + LIFO finalizers + clean second run on the same runner
      const { compiler, vm } = await loadWasm();
      const replies: Array<VmRunnerReply> = [];
      let resolveRev1!: (reply: VmRunnerReply) => void;
      let resolveRev2!: (reply: VmRunnerReply) => void;
      const rev1Done = new Promise<VmRunnerReply>((r) => {
        resolveRev1 = r;
      });
      const rev2Done = new Promise<VmRunnerReply>((r) => {
        resolveRev2 = r;
      });
      let cancelled = false;
      const sharedRunner = createVmRunner(
        async () => vm,
        (reply) => {
          replies.push(reply);
          if (reply.revision === 1 && reply.stream === "stdout" && reply.text.includes("entered") && !cancelled) {
            cancelled = true;
            sharedRunner.handleMessage({ action: "cancel", revision: 1 });
          }
          if (reply.stream === "done") {
            if (reply.revision === 1) resolveRev1(reply);
            if (reply.revision === 2) resolveRev2(reply);
          }
        },
      );

      const buildBlob = (src: string): { readonly meta: RawBuildVm; readonly blob: ArrayBuffer } => {
        const s = new compiler.Session();
        try {
          s.update(src);
          const meta = JSON.parse(s.build_vm("debug", "main")) as RawBuildVm;
          assert.equal(meta.ok, true, JSON.stringify(meta));
          return { meta, blob: s.take_prepared_vm_blob().slice().buffer };
        } finally {
          s.free();
        }
      };

      const loopProgram = buildBlob(`module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = scope {
  Scope.add_finalizer (task { Platform.stdout_line "fin-1" })
  Scope.add_finalizer (task { Platform.stdout_line "fin-2" })
  Platform.stdout_line "entered"
  let mut n = 0
  loop {
    n = n + 1
    if n < 0 then break ()
  }
}
`);
      sharedRunner.handleMessage({
        action: "run",
        revision: 1,
        blob: loopProgram.blob,
        module: loopProgram.meta.module!,
        entry: loopProgram.meta.entry!,
        rootModule: loopProgram.meta.rootModule,
        rootName: loopProgram.meta.rootName,
        mode: "main",
        limits: { sliceFuel: 500, yieldIntervalMs: 0, wallTimeMs: 5_000 },
      });
      const done1 = await rev1Done;
      assert.equal(done1.stream, "done");
      assert.equal(done1.status, "stopped");
      const rev1Stdout = replies
        .filter((r): r is Extract<VmRunnerReply, { stream: "stdout" }> => r.revision === 1 && r.stream === "stdout")
        .map((r) => r.text)
        .join("");
      assert.equal(rev1Stdout, "entered\nfin-2\nfin-1\n");

      const cleanProgram = buildBlob(`module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "clean-second-run"
`);
      sharedRunner.handleMessage({
        action: "run",
        revision: 2,
        blob: cleanProgram.blob,
        module: cleanProgram.meta.module!,
        entry: cleanProgram.meta.entry!,
        rootModule: cleanProgram.meta.rootModule,
        rootName: cleanProgram.meta.rootName,
        mode: "main",
      });
      const done2 = await rev2Done;
      assert.equal(done2.stream, "done");
      assert.equal(done2.status, "exit");
      assert.equal(done2.detail, "0");
      const rev2Stdout = replies
        .filter((r): r is Extract<VmRunnerReply, { stream: "stdout" }> => r.revision === 2 && r.stream === "stdout")
        .map((r) => r.text)
        .join("");
      assert.equal(rev2Stdout, "clean-second-run\n");
      sharedRunner.dispose();

      // 6. Fuel and heap memory limits
      const fuelLimited = await runWholeProgramOnVm(
        `module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let mut i = 0
  while i < 100000 do i = i + 1
  Platform.stdout_line (show i)
`,
        { limits: { fuel: 500, sliceFuel: 250, native: false } },
      );
      assert.equal(fuelLimited.status, "failure");
      assert.match(fuelLimited.detail, /VM limit exceeded \(fuel\)/);

      const heapLimited = await runWholeProgramOnVm(
        `module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let xs = List.range 0 5000
  Platform.stdout_line (show (List.length xs))
`,
        { limits: { heapBytes: 4096, native: false } },
      );
      assert.equal(heapLimited.status, "failure");
      assert.match(heapLimited.detail, /VM limit exceeded \(heap_memory\)/);

      // 7. JS-only foreign refusal before execution
      const jsRefusal = await runWholeProgramOnVm(`module Main exposing (main)

import Host
import Platform

cos_js : Float -> Float
foreign pure cos_js from global "Math.cos"

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (cos_js 0.0))
`);
      assert.equal(jsRefusal.build.ok, false);
      assert.match(jsRefusal.build.unsupportedReason ?? "", /cos_js|JS/);

      // 8. Zero network / LLVM fetches across every single VM run
      assert.equal(fetchCalls, 0, "VM execution must make zero network/LLVM fetch calls");
    } finally {
      globalThis.fetch = originalFetch;
    }
  },
);
