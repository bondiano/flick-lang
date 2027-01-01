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

import { checkNoAlloc } from "./no_alloc.mjs";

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
  join(srcDir, "collections_common.c"),
  join(srcDir, "collections.c"),
  join(srcDir, "collections_hamt_remove.c"),
  join(srcDir, "collections_trie.c"),
  join(srcDir, "collections_hashring.c"),
  join(srcDir, "effects.c"),
  join(srcDir, "cps_frame.c"),
  join(srcDir, "bump_arena.c"),
  join(srcDir, "arena.c"),
  join(srcDir, "boundary.c"),
  join(srcDir, "host_posix.c"),
];
const parRuntimeSources = [
  ...runtimeSources,
  join(srcDir, "string_ops.c"),
  join(srcDir, "list_ops.c"),
  join(srcDir, "bigint.c"),
  join(srcDir, "bigint_ops.c"),
  join(srcDir, "duration.c"),
  join(srcDir, "dict.c"),
  join(srcDir, "dict_row.c"),
  join(srcDir, "seq.c"),
  join(srcDir, "seq_push.c"),
  join(srcDir, "seq_cur.c"),
  join(srcDir, "par_scope.c"),
  join(srcDir, "par_pool.c"),
  join(srcDir, "par_async.c"),
  join(srcDir, "par_blocking.c"),
  join(srcDir, "par_stream_iter.c"),
  join(srcDir, "par_stream_ops.c"),
  join(srcDir, "par_stream_hooks.c"),
  join(srcDir, "par_stream_par.c"),
  join(srcDir, "par_stream_scope.c"),
  join(srcDir, "par_stream.c"),
  join(srcDir, "par_queue.c"),
  join(srcDir, "par_queue_ext.c"),
  join(srcDir, "par_fiber.c"),
  join(srcDir, "par_par_ops.c"),
  join(srcDir, "par_schedule.c"),
  join(srcDir, "par_schedule_run.c"),
  join(srcDir, "par_effect.c"),
  join(srcDir, "par_cause.c"),
  join(srcDir, "par_effect_err.c"),
  join(srcDir, "par_cells.c"),
  join(srcDir, "par_dyn_eff.c"),
  join(srcDir, "par_layer.c"),
  join(srcDir, "par_atomic.c"),
  join(srcDir, "storage_slots.c"),
  join(srcDir, "storage_arena.c"),
  join(srcDir, "par_random.c"),
];
const sources = [...runtimeSources, join(here, "c_abi_consumer.c")];
const collectionsSources = [...runtimeSources, join(here, "collections_consumer.c")];
const transientsSources = [...runtimeSources, join(here, "transients_consumer.c")];
const cpsSources = [...runtimeSources, join(here, "cps_consumer.c")];
const boundarySources = [...runtimeSources, join(here, "boundary_consumer.c")];
const arenaSources = [...runtimeSources, join(here, "arena_consumer.c")];
const parSources = [...parRuntimeSources, join(here, "par_stream_consumer.c")];
const multicoreSources = [...parRuntimeSources, join(here, "multicore_consumer.c")];

const work = mkdtempSync(join(tmpdir(), "flick-native-rt-"));

function run(cmd, args, env = process.env) {
  const res = spawnSync(cmd, args, { env, encoding: "utf8" });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  }
  return res;
}

/** The LLVM IR of one unit for one target. */
function compileIr(srcPath, target) {
  const flags = target === "wasm32" ? ["--target=wasm32-unknown-unknown", "-ffreestanding", "-fno-builtin"] : ["-pthread"];
  const out = join(work, "unit.ll");
  const args = [...flags, "-std=c99", "-O0", `-I${includeDir}`, "-S", "-emit-llvm", srcPath, "-o", out];
  run("clang", args, { ...process.env, NIX_HARDENING_ENABLE: "" });
  return readFileSync(out, "utf8");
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
    const common = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-pthread", opt, `-I${includeDir}`];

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

    const trBin = join(work, `transients_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...transientsSources, "-o", trBin], clangEnv);
    const trExec = run(trBin, []);
    assert.equal(trExec.stdout.trim(), "transients_consumer: PASS", `${opt}: unexpected transients stdout`);
    console.log(`transients_consumer (${opt}): PASS`);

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

    const arenaBin = join(work, `arena_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...arenaSources, "-o", arenaBin], clangEnv);
    const arenaExec = run(arenaBin, []);
    assert.match(arenaExec.stdout, /arena_consumer: all #2564/, `${opt}: unexpected arena stdout`);
    console.log(`arena_consumer (${opt}): PASS`);

    const parBin = join(work, `par_stream_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...parSources, "-lm", "-o", parBin], clangEnv);
    const parExec = run(parBin, []);
    assert.equal(parExec.stdout.trim(), "par_stream_consumer: PASS", `${opt}: unexpected par_stream stdout`);
    console.log(`par_stream_consumer (${opt}): PASS`);

    const mcBin = join(work, `multicore_consumer_${opt.slice(1)}`);
    run("clang", [...common, ...multicoreSources, "-lm", "-o", mcBin], clangEnv);
    const mc1 = run(mcBin, [], { ...process.env, FLICK_MAX_WORKERS: "1" });
    assert.match(mc1.stdout, /multicore_consumer: PASS \(budget=1\)/, `${opt} W=1: unexpected multicore stdout`);
    const mc4 = run(mcBin, [], { ...process.env, FLICK_MAX_WORKERS: "4" });
    assert.match(mc4.stdout, /multicore_consumer: PASS \(budget=4\)/, `${opt} W=4: unexpected multicore stdout`);
    console.log(`multicore_consumer (${opt}, W=1 & W=4): PASS`);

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

  console.log(`no_alloc.txt: ${checkNoAlloc(runtimeRoot, compileIr)} functions reach no allocator: PASS`);

  // Cross-check 32-bit (wasm32 ILP32) struct layouts against flick_boundary_layout_32()!
  const wasmRcObj = join(work, "rc_wasm.o");
  const wasmUtf16Obj = join(work, "utf16_wasm.o");
  const wasmArrayObj = join(work, "array_wasm.o");
  const wasmBytesObj = join(work, "bytes_wasm.o");
  const wasmCollCommonObj = join(work, "coll_common_wasm.o");
  const wasmCollHamtObj = join(work, "coll_hamt_wasm.o");
  const wasmCollHamtRemObj = join(work, "coll_hamt_rem_wasm.o");
  const wasmCollTrieObj = join(work, "coll_trie_wasm.o");
  const wasmCollRingObj = join(work, "coll_ring_wasm.o");
  const wasmCpsObj = join(work, "cps_wasm.o");
  const wasmBumpArenaObj = join(work, "bump_arena_wasm.o");
  const wasmBoundaryObj = join(work, "boundary_wasm.o");
  compileWasmObj(join(srcDir, "rc.c"), wasmRcObj, clangEnv);
  compileWasmObj(join(srcDir, "string_utf16.c"), wasmUtf16Obj, clangEnv);
  compileWasmObj(join(srcDir, "array.c"), wasmArrayObj, clangEnv);
  compileWasmObj(join(srcDir, "bytes.c"), wasmBytesObj, clangEnv);
  compileWasmObj(join(srcDir, "collections_common.c"), wasmCollCommonObj, clangEnv);
  compileWasmObj(join(srcDir, "collections.c"), wasmCollHamtObj, clangEnv);
  compileWasmObj(join(srcDir, "collections_hamt_remove.c"), wasmCollHamtRemObj, clangEnv);
  compileWasmObj(join(srcDir, "collections_trie.c"), wasmCollTrieObj, clangEnv);
  compileWasmObj(join(srcDir, "collections_hashring.c"), wasmCollRingObj, clangEnv);
  compileWasmObj(join(srcDir, "cps_frame.c"), wasmCpsObj, clangEnv);
  compileWasmObj(join(srcDir, "bump_arena.c"), wasmBumpArenaObj, clangEnv);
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

  // Subset 4: Freestanding wasm32 transient collections (rc + utf16 + collections*) — 0 Wasm imports!
  const collProbeSrc = join(work, "coll_wasm_probe.c");
  const collProbeObj = join(work, "coll_wasm_probe.o");
  const collWasm = join(work, "collections_subset.wasm");
  writeFileSync(
    collProbeSrc,
    `#include "flick_native.h"
uint32_t probe_transients_wasm(void) {
    flick_alloc_stats_reset();
    flick_coll_stats_reset();
    flick_hamt_t *e = flick_hamt_empty(false);
    flick_hamt_transient_t *tr = flick_hamt_begin_transient(e);
    for (int32_t i = 0; i < 200; ++i) {
        if (!flick_hamt_insert_transient(tr, flick_val_i32(i), flick_val_i32(i * 2), NULL, NULL)) return 0u;
    }
    flick_hamt_t *f = flick_hamt_freeze(tr);
    flick_val_t v = flick_val_unit();
    bool ok = flick_hamt_size(f) == 200u
        && flick_hamt_get(f, flick_val_i32(77), NULL, NULL, &v)
        && v.as.i32 == 154
        && flick_coll_stats().sessions_entered == 1u
        && flick_coll_stats().in_place_edits > 100u;
    flick_rc_release((flick_header_t *)tr);
    flick_rc_release((flick_header_t *)f);
    flick_rc_release((flick_header_t *)e);
    return (ok && flick_coll_stats().live_nodes == 0u && flick_alloc_stats().live_allocations == 0u) ? 1u : 0u;
}
`,
  );
  compileWasmObj(collProbeSrc, collProbeObj, clangEnv);
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--gc-sections",
      "--export=probe_transients_wasm",
      wasmRcObj,
      wasmUtf16Obj,
      wasmCollCommonObj,
      wasmCollHamtObj,
      wasmCollHamtRemObj,
      wasmCollTrieObj,
      wasmCollRingObj,
      collProbeObj,
      "-o",
      collWasm,
    ],
    clangEnv,
  );
  const collAudit = assertZeroWasmImports(collWasm, "transient collections wasm32");
  const collInst = new WebAssembly.Instance(collAudit.mod);
  assert.equal(collInst.exports.probe_transients_wasm(), 1, "wasm32 freestanding transient collections probe failed");
  console.log(`audit transient collections subset (rc+utf16+collections*): ${collAudit.size} B wasm, 0 imports: PASS`);

  // Subset 5: Freestanding bounded bump-arena wasm32 (rc.c + bump_arena.c) — zero WASI/libc imports.
  const arenaProbeSrc = join(work, "arena_wasm_probe.c");
  const arenaProbeObj = join(work, "arena_wasm_probe.o");
  const arenaProbeWasm = join(work, "arena_wasm_probe.wasm");
  writeFileSync(
    arenaProbeSrc,
    `#include "flick_native.h"
uint32_t probe_bump_arena(void) {
    flick_alloc_stats_reset();
    flick_arena_stats_reset();
    flick_bump_arena_t *a = flick_bump_arena_create(4096u, 16384u);
    if (a == NULL) return 0u;
    flick_utf16_t *s1 = flick_bump_arena_utf16_from_ascii(a, "hello", 5u);
    flick_utf16_t *s2 = flick_bump_arena_utf16_from_ascii(a, "world", 5u);
    flick_utf16_t *cat = flick_bump_arena_utf16_concat(a, s1, s2);
    flick_utf16_t *prom = flick_utf16_promote_rc(cat);
    (void)flick_bump_arena_bytes_new(a, NULL, 32768u);
    flick_bump_arena_reset(a);
    bool recovered = flick_bump_arena_live_bytes(a) <= 16384u
        && flick_arena_stats().spike_slabs_freed >= 1u;
    flick_bump_arena_destroy(a);
    bool ok = recovered && prom != NULL && prom->len == 10u
        && flick_arena_stats().live_arena_bytes == 0u;
    flick_rc_release(&prom->header);
    return (ok && flick_alloc_stats().live_allocations == 0u) ? 1u : 0u;
}
`,
  );
  compileWasmObj(arenaProbeSrc, arenaProbeObj, clangEnv);
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--gc-sections",
      "--export=probe_bump_arena",
      wasmRcObj,
      wasmBumpArenaObj,
      arenaProbeObj,
      "-o",
      arenaProbeWasm,
    ],
    clangEnv,
  );
  const arenaWasmAudit = assertZeroWasmImports(arenaProbeWasm, "bump-arena wasm32");
  const arenaProbeInst = new WebAssembly.Instance(arenaWasmAudit.mod);
  assert.equal(arenaProbeInst.exports.probe_bump_arena(), 1, "wasm32 freestanding bump arena probe failed");
  console.log(`audit bump-arena wasm32 subset (rc+bump_arena): ${arenaWasmAudit.size} B wasm, 0 imports: PASS`);
} finally {
  rmSync(work, { recursive: true, force: true });
}
