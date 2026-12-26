#!/usr/bin/env node
// Compiles and executes the modular C99 native runtime (#491) with strict C99
// flags at -O0 and -O2, verifies freestanding numeric compilation with zero
// libc imports, and runs the independent foreign C ABI consumer.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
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
  join(srcDir, "effects.c"),
  join(srcDir, "cps_frame.c"),
  join(srcDir, "arena.c"),
  join(srcDir, "host_posix.c"),
];
const sources = [...runtimeSources, join(here, "c_abi_consumer.c")];
const cpsSources = [...runtimeSources, join(here, "cps_consumer.c")];

const work = mkdtempSync(join(tmpdir(), "flick-native-rt-"));

function run(cmd, args, env = process.env) {
  const res = spawnSync(cmd, args, { env, encoding: "utf8" });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  }
  return res;
}

try {
  // NixOS clang-wrapper injects _FORTIFY_SOURCE unless NIX_HARDENING_ENABLE is cleared at -O0.
  const clangEnv = { ...process.env, NIX_HARDENING_ENABLE: "" };
  for (const opt of ["-O0", "-O2"]) {
    const bin = join(work, `c_abi_consumer_${opt.slice(1)}`);
    run(
      "clang",
      [
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        opt,
        `-I${includeDir}`,
        ...sources,
        "-o",
        bin,
      ],
      clangEnv,
    );
    const exec = run(bin, []);
    assert.equal(exec.stdout.trim(), "native-runtime-c99: PASS", `${opt}: unexpected stdout`);
    console.log(`c_abi_consumer (${opt}): PASS`);

    const cpsBin = join(work, `cps_consumer_${opt.slice(1)}`);
    run(
      "clang",
      [
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        opt,
        `-I${includeDir}`,
        ...cpsSources,
        "-o",
        cpsBin,
      ],
      clangEnv,
    );
    const cpsExec = run(cpsBin, []);
    assert.match(cpsExec.stdout, /cps_consumer: all #2532/, `${opt}: unexpected cps stdout`);
    console.log(`cps_consumer (${opt}): PASS`);
  }

  // Verify freestanding wasm32 compilation of rc.c + cps_frame.c (zero libc/WASI imports).
  const wasmRcObj = join(work, "rc_wasm.o");
  const wasmCpsObj = join(work, "cps_wasm.o");
  const wasmLinked = join(work, "cps_wasm_check.wasm");
  for (const [src, out] of [
    [join(srcDir, "rc.c"), wasmRcObj],
    [join(srcDir, "cps_frame.c"), wasmCpsObj],
  ]) {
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
        src,
        "-o",
        out,
      ],
      clangEnv,
    );
  }
  run(
    "wasm-ld",
    [
      "--no-entry",
      "--export=flick_cps_frame_alloc",
      "--export=flick_cps_frame_drive",
      "--export=flick_cps_frame_drop",
      wasmRcObj,
      wasmCpsObj,
      "-o",
      wasmLinked,
    ],
    clangEnv,
  );
  console.log("cps_frame.c + rc.c freestanding wasm32 link (0 libc/WASI imports): PASS");

  // Verify portable numeric.c compiles standalone with zero undefined external symbols.
  const numObj = join(work, "numeric.o");
  run(
    "clang",
    [
      "-std=c99",
      "-Wall",
      "-Wextra",
      "-Werror",
      "-Wpedantic",
      "-ffreestanding",
      "-O2",
      `-I${includeDir}`,
      "-c",
      join(srcDir, "numeric.c"),
      "-o",
      numObj,
    ],
    clangEnv,
  );
  const nm = run("llvm-nm", ["--undefined-only", numObj]);
  assert.equal(nm.stdout.trim(), "", `numeric.c must not depend on libc: ${nm.stdout}`);
  console.log("numeric.c freestanding check (0 undefined symbols): PASS");

  // Verify pure scalar leaf compiles and links with zero runtime or POSIX dependencies.
  const scalarSrc = join(work, "scalar_leaf.c");
  const scalarObj = join(work, "scalar_leaf.o");
  writeFileSync(
    scalarSrc,
    "#include <stdint.h>\nint32_t flick_scalar_add(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }\n",
  );
  run("clang", ["-std=c99", "-ffreestanding", "-O2", "-c", scalarSrc, "-o", scalarObj], clangEnv);
  const nmScalar = run("llvm-nm", ["--undefined-only", scalarObj]);
  assert.equal(nmScalar.stdout.trim(), "", "scalar leaf must have zero runtime imports");
  console.log("pure scalar leaf check (0 runtime symbols): PASS");
} finally {
  rmSync(work, { recursive: true, force: true });
}
