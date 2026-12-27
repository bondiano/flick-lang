#!/usr/bin/env node
// Compiles and executes the modular C99 native runtime (#491, #2532, #2531) with
// strict C99 flags at -O0 and -O2, cross-checks 32-bit vs 64-bit ABI layouts,
// verifies freestanding runtime subsets with zero WASI/libc imports, and audits
// linked symbols, dependencies, imports, and artifact sizes.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const runtimeRoot = resolve(here, "..");
const includeDir = join(runtimeRoot, "include");
const srcDir = join(runtimeRoot, "src");

const runtimeSources = [
  join(srcDir, "numeric.c"),
  join(srcDir, "rc.c"),
  join(srcDir, "string_utf16.c"),
  join(srcDir, "array.c"),
  join(srcDir, "bytes.c"),
  join(srcDir, "effects.c"),
  join(srcDir, "cps_frame.c"),
  join(srcDir, "arena.c"),
  join(srcDir, "boundary.c"),
  join(srcDir, "host_posix.c"),
];
const sources = [...runtimeSources, join(here, "c_abi_consumer.c")];
const collectionsSources = [...runtimeSources, join(here, "collections_consumer.c")];
const cpsSources = [...runtimeSources, join(here, "cps_consumer.c")];
const boundarySources = [...runtimeSources, join(here, "boundary_consumer.c")];

const work = mkdtempSync(join(tmpdir(), "flick-native-rt-"));

function run(cmd, args, env = process.env) {
  const res = spawnSync(cmd, args, { env, encoding: "utf8" });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  }
  return res;
}

function compileWasmObj(srcPath, outObj, env) {
  run(
    "clang",
    [
      "--target=wasm32-unknown-unknown",
      "-std=c99",
      "-Wall",
      "-Wextra",
      "-Werror",
      "-Wno-unused-command-line-argument",
      "-Wpedantic",
      "-ffreestanding",
      "-fno-builtin",
      "-O2",
      `-I${includeDir}`,
      "-c",
      srcPath,
      "-o",
      outObj,
    ],
    env,
  );
}

function assertZeroWasmImports(wasmPath, label) {
  const bytes = readFileSync(wasmPath);
  const mod = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(imports.length, 0, `${label} must have 0 Wasm imports, got: ${JSON.stringify(imports)}`);
  return { mod, size: bytes.length };
}

function assertNoForbiddenSymbols(objOrBin, forbiddenSubstrings, label) {
  const nm = run("llvm-nm", ["--defined-only", "--undefined-only", objOrBin]);
  const lines = nm.stdout.split(/\r?\n/).filter(Boolean);
  for (const needle of forbiddenSubstrings) {
    const hit = lines.find((line) => line.toLowerCase().includes(needle.toLowerCase()));
    assert.equal(hit, undefined, `${label} must not reference ${needle}, found: ${hit}`);
  }
  return lines.length;
}

try {
  // NixOS clang-wrapper injects _FORTIFY_SOURCE unless NIX_HARDENING_ENABLE is cleared at -O0.
  const clangEnv = { ...process.env, NIX_HARDENING_ENABLE: "" };
  for (const opt of ["-O0", "-O2"]) {
    const common = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wpedantic", opt, `-I${includeDir}`];

    const bin = join(work, `c_abi_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...sources, "-o", bin], clangEnv);
    const exec = run(bin, []);
    assert.equal(exec.stdout.trim(), "native-runtime-c99: PASS", `${opt}: unexpected stdout`);
    console.log(`c_abi_consumer (${opt}): PASS`);

    const collBin = join(work, `collections_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...collectionsSources, "-o", collBin], clangEnv);
    const collExec = run(collBin, []);
    assert.equal(collExec.stdout.trim(), "collections_consumer: PASS", `${opt}: unexpected collections stdout`);
    console.log(`collections_consumer (${opt}): PASS`);

    const cpsBin = join(work, `cps_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...cpsSources, "-o", cpsBin], clangEnv);
    const cpsExec = run(cpsBin, []);
    assert.match(cpsExec.stdout, /cps_consumer: all #2532/, `${opt}: unexpected cps stdout`);
    console.log(`cps_consumer (${opt}): PASS`);

    const boundaryBin = join(work, `boundary_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...boundarySources, "-o", boundaryBin], clangEnv);
    const boundaryExec = run(boundaryBin, []);
    assert.match(boundaryExec.stdout, /boundary_consumer: all #2531/, `${opt}: unexpected boundary stdout`);
    console.log(`boundary_consumer (${opt}): PASS`);

    if (opt === "-O2") {
      // Standalone native binary must carry zero LLVM, VM interpreter, or Wasmtime payloads.
      assertNoForbiddenSymbols(
        boundaryBin,
        ["llvm_", "wasmtime", "flick_vm_engine", "flick_vm_reference"],
        "standalone native boundary_consumer",
      );
      const boundarySize = statSync(boundaryBin).size;
      console.log(`audit native effectful binary: ${boundarySize} B, 0 LLVM/VM/Wasmtime symbols: PASS`);
    }
  }

  // Cross-check 32-bit (wasm32 ILP32) struct layouts against flick_boundary_layout_32()!
  const wasmRcObj = join(work, "rc_wasm.o");
  const wasmUtf16Obj = join(work, "utf16_wasm.o");
  const wasmArrayObj = join(work, "array_wasm.o");
  const wasmBytesObj = join(work, "bytes_wasm.o");
  const wasmCpsObj = join(work, "cps_wasm.o");
  const wasmBoundaryObj = join(work, "boundary_wasm.o");
  compileWasmObj(join(srcDir, "rc.c"), wasmRcObj, clangEnv);
  compileWasmObj(join(srcDir, "string_utf16.c"), wasmUtf16Obj, clangEnv);
  compileWasmObj(join(srcDir, "array.c"), wasmArrayObj, clangEnv);
  compileWasmObj(join(srcDir, "bytes.c"), wasmBytesObj, clangEnv);
  compileWasmObj(join(srcDir, "cps_frame.c"), wasmCpsObj, clangEnv);
  compileWasmObj(join(srcDir, "boundary.c"), wasmBoundaryObj, clangEnv);

  const probeSrc = join(work, "layout32_probe.c");
  const probeObj = join(work, "layout32_probe.o");
  const probeWasm = join(work, "layout32_probe.wasm");
  writeFileSync(
    probeSrc,
    `#include "flick_native.h"
uint32_t probe_layout32_matches(void) {
    flick_boundary_layout_t cur = flick_boundary_layout_current();
    flick_boundary_layout_t p32 = flick_boundary_layout_32();
    flick_boundary_layout_t p64 = flick_boundary_layout_64();
    flick_boundary_table_t tab = flick_boundary_table_init(FLICK_CAP_RC | FLICK_CAP_UTF16);
    flick_error_t ok = flick_boundary_check(&tab, &p32, FLICK_CAP_RC | FLICK_CAP_UTF16);
    flick_error_t mismatch = flick_boundary_check(&tab, &p64, FLICK_CAP_RC);
    return (flick_boundary_layout_eq(&cur, &p32)
        && !flick_boundary_layout_eq(&cur, &p64)
        && ok.kind == FLICK_OK
        && mismatch.kind == FLICK_ERR_LAYOUT_MISMATCH) ? 1u : 0u;
}
`,
  );
  compileWasmObj(probeSrc, probeObj, clangEnv);
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--gc-sections",
      "--export=probe_layout32_matches",
      wasmRcObj,
      wasmBoundaryObj,
      probeObj,
      "-o",
      probeWasm,
    ],
    clangEnv,
  );
  const { mod: probeMod } = assertZeroWasmImports(probeWasm, "32-bit layout probe");
  const probeInst = new WebAssembly.Instance(probeMod);
  assert.equal(probeInst.exports.probe_layout32_matches(), 1, "wasm32 ILP32 layout cross-check failed");
  console.log("32-bit wasm32 vs 64-bit native layout cross-check: PASS");

  // Subset 1: Arithmetic-only (zero runtime symbols, zero Wasm imports).
  const numObj = join(work, "numeric.o");
  run(
    "clang",
    [
      "-std=c99", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
      "-ffreestanding", "-O2", `-I${includeDir}`, "-c",
      join(srcDir, "numeric.c"), "-o", numObj,
    ],
    clangEnv,
  );
  assert.equal(run("llvm-nm", ["--undefined-only", numObj]).stdout.trim(), "", "numeric.c must not depend on libc");
  const scalarSrc = join(work, "scalar_leaf.c");
  const scalarObj = join(work, "scalar_leaf.o");
  const scalarWasmObj = join(work, "scalar_leaf_wasm.o");
  const scalarWasm = join(work, "scalar_leaf.wasm");
  writeFileSync(
    scalarSrc,
    "#include <stdint.h>\nint32_t flick_scalar_add(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }\n",
  );
  run("clang", ["-std=c99", "-ffreestanding", "-O2", "-c", scalarSrc, "-o", scalarObj], clangEnv);
  assert.equal(run("llvm-nm", ["--undefined-only", scalarObj]).stdout.trim(), "", "scalar leaf must have 0 runtime symbols");
  compileWasmObj(scalarSrc, scalarWasmObj, clangEnv);
  run("wasm-ld", ["--no-entry", "--export=flick_scalar_add", scalarWasmObj, "-o", scalarWasm], clangEnv);
  const scalarAudit = assertZeroWasmImports(scalarWasm, "arithmetic-only wasm32");
  console.log(`audit arithmetic-only subset: ${scalarAudit.size} B wasm, 0 runtime symbols, 0 imports: PASS`);

  // Subset 2: Managed-only (rc.c + string_utf16.c + array.c + bytes.c + boundary.c) — zero effects/arena/POSIX/LLVM/VM/Wasmtime.
  const managedWasm = join(work, "managed_subset.wasm");
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--export=flick_adt_new",
      "--export=flick_utf16_concat",
      "--export=flick_bytes_encode_utf8",
      "--export=flick_array_concat",
      "--export=flick_boundary_check",
      wasmRcObj,
      wasmUtf16Obj,
      wasmArrayObj,
      wasmBytesObj,
      wasmBoundaryObj,
      "-o",
      managedWasm,
    ],
    clangEnv,
  );
  const managedAudit = assertZeroWasmImports(managedWasm, "managed-only wasm32");
  assertNoForbiddenSymbols(
    wasmBoundaryObj,
    ["flick_scope_", "flick_cps_frame_alloc", "flick_handler_", "llvm_", "wasmtime"],
    "boundary.c object",
  );
  console.log(`audit managed subset (rc+utf16+boundary): ${managedAudit.size} B wasm, 0 imports, 0 effects/POSIX/LLVM/VM: PASS`);

  // Subset 3: Effectful freestanding wasm32 (rc.c + cps_frame.c + boundary.c) — zero WASI/libc/LLVM/VM/Wasmtime.
  const effectfulWasm = join(work, "effectful_subset.wasm");
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--export=flick_cps_frame_alloc",
      "--export=flick_cps_frame_drive",
      "--export=flick_cps_frame_drop",
      "--export=flick_boundary_check",
      wasmRcObj,
      wasmCpsObj,
      wasmBoundaryObj,
      "-o",
      effectfulWasm,
    ],
    clangEnv,
  );
  const effectfulAudit = assertZeroWasmImports(effectfulWasm, "effectful wasm32");
  console.log(`audit effectful subset (rc+cps+boundary): ${effectfulAudit.size} B wasm, 0 imports, 0 LLVM/VM/Wasmtime: PASS`);
} finally {
  rmSync(work, { recursive: true, force: true });
}
