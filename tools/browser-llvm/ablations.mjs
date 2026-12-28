#!/usr/bin/env node
// Runs the reproducible WebAssembly-only browser LLVM + LLD size ablation matrix
// (#2536), comparing single-module `llvm-wasm-driver.wasm` (full & slim) vs
// modular `llc.wasm` + `wasm-ld.wasm` (+ `opt.wasm`) across `-O2`, `-Oz`, dead
// stripping (`--gc-sections --strip-all`), ThinLTO, and Binaryen `wasm-opt -Oz`.
import { spawn, spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { REPO_ROOT, buildRuntimeArchives, measureBufferSizesAsync } from "./build-rt-archives.mjs";
import { assembleSourceView, buildLlvmVariant, createWasiWrapperScripts } from "./build.mjs";
import { buildManifestAsync } from "./emit-manifest.mjs";

const BINARYEN_FLAGS = [
  "-Oz",
  "--enable-bulk-memory",
  "--enable-sign-ext",
  "--enable-mutable-globals",
  "--enable-nontrapping-float-to-int",
];

const optimizeWasmAsync = (inputPath, outputPath, wasmOptBin) =>
  new Promise((resolvePromise, rejectPromise) => {
    const child = spawn(wasmOptBin, [...BINARYEN_FLAGS, inputPath, "-o", outputPath], { stdio: "inherit" });
    child.on("error", rejectPromise);
    child.on("close", (code) => {
      if (code !== 0) rejectPromise(new Error(`${wasmOptBin} failed (${code}) for ${inputPath}`));
      else measureBufferSizesAsync(readFileSync(outputPath)).then(resolvePromise, rejectPromise);
    });
  });

const here = dirname(fileURLToPath(import.meta.url));
const DRIVER_SRC_DIR = join(here, "driver");
const TOOLCHAIN_CMAKE = join(here, "cmake/wasm32-wasip1-toolchain.cmake");

const run = (cmd, args, env) => {
  const res = spawnSync(cmd, args, { stdio: "inherit", env, encoding: "utf8" });
  if (res.error) throw res.error;
  if (res.status !== 0) throw new Error(`${cmd} ${args.join(" ")} failed (${res.status})`);
};

const relinkDriverVariant = ({
  llvmBuildDir,
  workSrcDir,
  driverBuildDir,
  cxxFlags,
  ldFlags,
  slimDriver,
  cmakeBin,
  ninjaBin,
  env,
  jobs,
}) => {
  rmSync(driverBuildDir, { recursive: true, force: true });
  run(
    cmakeBin,
    [
      "-G", "Ninja",
      `-DCMAKE_MAKE_PROGRAM=${ninjaBin}`,
      "-S", DRIVER_SRC_DIR,
      "-B", driverBuildDir,
      `-DCMAKE_TOOLCHAIN_FILE=${TOOLCHAIN_CMAKE}`,
      "-DCMAKE_BUILD_TYPE=MinSizeRel",
      "-DCMAKE_CXX_FLAGS_MINSIZEREL=-Oz -DNDEBUG",
      `-DCMAKE_CXX_FLAGS=${cxxFlags}`,
      `-DCMAKE_EXE_LINKER_FLAGS=${ldFlags}`,
      `-DFLICK_DRIVER_SLIM=${slimDriver ? "ON" : "OFF"}`,
      `-DLLVM_BUILD_DIR=${llvmBuildDir}`,
      `-DLLVM_SOURCE_DIR=${join(workSrcDir, "llvm")}`,
      `-DLLD_SOURCE_DIR=${join(workSrcDir, "lld")}`,
    ],
    env,
  );
  run(ninjaBin, ["-C", driverBuildDir, `-j${jobs}`, "llvm-wasm-driver"], env);
  return join(driverBuildDir, "llvm-wasm-driver.wasm");
};

const measureFileAsync = (p) => measureBufferSizesAsync(readFileSync(p));

const parseArgs = (argv) => {
  const opts = {
    llvmSrc: process.env.FLICK_BROWSER_LLVM_SRC,
    lldSrc: process.env.FLICK_BROWSER_LLD_SRC,
    workRoot: join(REPO_ROOT, "target/browser-llvm/ablations-work"),
    distDir: join(REPO_ROOT, "target/browser-llvm/dist"),
    outJson: join(REPO_ROOT, "target/browser-llvm/ablations.json"),
    llvmVersion: "21.1.8",
    llvmTablegen: process.env.LLVM_TABLEGEN ?? "llvm-tblgen",
    cmakeBin: process.env.CMAKE ?? "cmake",
    ninjaBin: process.env.NINJA ?? "ninja",
    wasmOptBin: process.env.WASM_OPT ?? "wasm-opt",
    skipLto: false,
    skipO2: false,
    jobs: Math.max(1, cpus().length),
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--llvm-src" && argv[i + 1]) opts.llvmSrc = argv[++i];
    else if (a === "--lld-src" && argv[i + 1]) opts.lldSrc = argv[++i];
    else if (a === "--work-root" && argv[i + 1]) opts.workRoot = argv[++i];
    else if (a === "--dist-dir" && argv[i + 1]) opts.distDir = argv[++i];
    else if (a === "--out" && argv[i + 1]) opts.outJson = argv[++i];
    else if (a === "--tblgen" && argv[i + 1]) opts.llvmTablegen = argv[++i];
    else if (a === "--cmake" && argv[i + 1]) opts.cmakeBin = argv[++i];
    else if (a === "--ninja" && argv[i + 1]) opts.ninjaBin = argv[++i];
    else if (a === "--wasm-opt" && argv[i + 1]) opts.wasmOptBin = argv[++i];
    else if (a === "--skip-lto") opts.skipLto = true;
    else if (a === "--skip-o2") opts.skipO2 = true;
    else if (a === "--jobs" && argv[i + 1]) opts.jobs = Number(argv[++i]);
    else throw new Error(`unknown argument: ${a}`);
  }
  return opts;
};

const resolveWasiEnv = (workRoot) => {
  if (process.env.WASI_CC && process.env.WASI_CXX) {
    return {
      WASI_CC: process.env.WASI_CC,
      WASI_CXX: process.env.WASI_CXX,
      WASI_AR: process.env.WASI_AR ?? "llvm-ar",
      WASI_RANLIB: process.env.WASI_RANLIB ?? "llvm-ranlib",
    };
  }
  if (process.env.WASI_CLANG_RAW && process.env.WASI_LIBC && process.env.WASI_LIBCXX) {
    const { cc, cxx } = createWasiWrapperScripts(join(workRoot, "wasi-bin"), {
      clang: process.env.WASI_CLANG_RAW,
      clangxx: process.env.WASI_CLANGXX_RAW ?? `${process.env.WASI_CLANG_RAW}++`,
      wasmLd: process.env.WASI_WASM_LD ?? "wasm-ld",
      wasilibc: process.env.WASI_LIBC,
      wasilibcDev: process.env.WASI_LIBC_DEV ?? process.env.WASI_LIBC,
      libcxx: process.env.WASI_LIBCXX,
      libcxxDev: process.env.WASI_LIBCXX_DEV ?? process.env.WASI_LIBCXX,
      compilerRt: process.env.WASI_COMPILER_RT,
      clangBuiltinInc: process.env.WASI_CLANG_BUILTIN_INC,
    });
    return {
      WASI_CC: cc,
      WASI_CXX: cxx,
      WASI_AR: process.env.WASI_AR ?? "llvm-ar",
      WASI_RANLIB: process.env.WASI_RANLIB ?? "llvm-ranlib",
    };
  }
  throw new Error("Set WASI_CC/WASI_CXX (e.g. inside `nix develop .#browser-llvm`) or WASI_CLANG_RAW/WASI_LIBC/WASI_LIBCXX");
};

const main = async () => {
  const opts = parseArgs(process.argv.slice(2));
  if (!opts.llvmSrc || !opts.lldSrc) throw new Error("--llvm-src and --lld-src are required");

  mkdirSync(opts.workRoot, { recursive: true });
  const workSrcDir = join(opts.workRoot, "src-view");
  assembleSourceView({ llvmSrc: opts.llvmSrc, lldSrc: opts.lldSrc, workSrcDir });
  const wasiEnv = resolveWasiEnv(opts.workRoot);
  const fullEnv = { ...process.env, NIX_HARDENING_ENABLE: "", ...wasiEnv };
  const results = { llvmVersion: opts.llvmVersion, ablations: {}, runtimeArchives: {} };

  // 1. Primary `-Oz` + `-ffunction-sections -fdata-sections` + `--gc-sections --strip-all` build.
  const ozDir = join(opts.workRoot, "oz");
  const ozBuilt = buildLlvmVariant({
    workSrcDir,
    buildDir: ozDir,
    optLevel: "Oz",
    lto: false,
    sections: true,
    gcSections: true,
    stripAll: true,
    slimDriver: false,
    llvmTablegen: opts.llvmTablegen,
    cmakeBin: opts.cmakeBin,
    ninjaBin: opts.ninjaBin,
    wasiEnv,
    jobs: opts.jobs,
  });

  // Also link unstripped `-Oz` (no --gc-sections / --strip-all) and slim driver from the same `-Oz` libs.
  const baseOzCxx = `-Oz -I${join(here, "wasi-compat")} -D_WASI_EMULATED_SIGNAL -D_WASI_EMULATED_PROCESS_CLOCKS -D_WASI_EMULATED_GETPID -ffunction-sections -fdata-sections -fno-exceptions -fno-rtti`;
  const baseLd = "-nodefaultlibs -lc++ -lc++abi -lc -lwasi-emulated-signal -lwasi-emulated-process-clocks -lwasi-emulated-getpid -lclang_rt.builtins-wasm32 -Wl,--stack-first -Wl,-z,stack-size=8388608";
  const ozUnstrippedDriver = relinkDriverVariant({
    llvmBuildDir: join(ozDir, "llvm"),
    workSrcDir,
    driverBuildDir: join(ozDir, "driver-unstripped"),
    cxxFlags: baseOzCxx,
    ldFlags: baseLd,
    slimDriver: false,
    cmakeBin: opts.cmakeBin,
    ninjaBin: opts.ninjaBin,
    env: fullEnv,
    jobs: opts.jobs,
  });
  const ozSlimDriver = relinkDriverVariant({
    llvmBuildDir: join(ozDir, "llvm"),
    workSrcDir,
    driverBuildDir: join(ozDir, "driver-slim"),
    cxxFlags: baseOzCxx,
    ldFlags: `${baseLd} -Wl,--gc-sections -Wl,--strip-all`,
    slimDriver: true,
    cmakeBin: opts.cmakeBin,
    ninjaBin: opts.ninjaBin,
    env: fullEnv,
    jobs: opts.jobs,
  });

  const [ozUnstrippedDriverMetrics, ozDriverMetrics, ozDriverSlimMetrics, ozLlcMetrics, ozWasmLdMetrics, ozOptMetrics] =
    await Promise.all([
      measureFileAsync(ozUnstrippedDriver),
      measureFileAsync(ozBuilt.driverWasm),
      measureFileAsync(ozSlimDriver),
      measureFileAsync(ozBuilt.llcWasm),
      measureFileAsync(ozBuilt.lldWasm),
      existsSync(ozBuilt.optWasm) ? measureFileAsync(ozBuilt.optWasm) : Promise.resolve(null),
    ]);

  results.ablations["oz-unstripped"] = { driver: ozUnstrippedDriverMetrics };
  results.ablations["oz-gc-strip"] = {
    driver: ozDriverMetrics,
    driverSlim: ozDriverSlimMetrics,
    llc: ozLlcMetrics,
    wasmLd: ozWasmLdMetrics,
    opt: ozOptMetrics,
  };

  // Binaryen `wasm-opt -Oz` pass in parallel across all `-Oz` + `--gc-sections --strip-all` binaries.
  const binOut = join(opts.distDir, "bin");
  mkdirSync(binOut, { recursive: true });
  const optDriverOut = join(binOut, "llvm-wasm-driver.wasm");
  const optDriverSlimOut = join(ozDir, "llvm-wasm-driver-slim.opt.wasm");
  const optLlcOut = join(binOut, "llc.wasm");
  const optLldOut = join(binOut, "wasm-ld.wasm");
  const optOptOut = join(binOut, "opt.wasm");

  const [binDriver, binDriverSlim, binLlc, binWasmLd, binOpt] = await Promise.all([
    optimizeWasmAsync(ozBuilt.driverWasm, optDriverOut, opts.wasmOptBin),
    optimizeWasmAsync(ozSlimDriver, optDriverSlimOut, opts.wasmOptBin),
    optimizeWasmAsync(ozBuilt.llcWasm, optLlcOut, opts.wasmOptBin),
    optimizeWasmAsync(ozBuilt.lldWasm, optLldOut, opts.wasmOptBin),
    existsSync(ozBuilt.optWasm)
      ? optimizeWasmAsync(ozBuilt.optWasm, optOptOut, opts.wasmOptBin)
      : Promise.resolve(null),
  ]);
  results.ablations["oz-gc-strip-binaryen"] = {
    driver: binDriver,
    driverSlim: binDriverSlim,
    llc: binLlc,
    wasmLd: binWasmLd,
    opt: binOpt,
  };

  // 2. `-O2` unstripped baseline ablation (measuring what `-Oz` + sections + strip saves).
  if (!opts.skipO2) {
    const o2Dir = join(opts.workRoot, "o2-unstripped");
    const o2Built = buildLlvmVariant({
      workSrcDir,
      buildDir: o2Dir,
      optLevel: "O2",
      lto: false,
      sections: false,
      gcSections: false,
      stripAll: false,
      slimDriver: false,
      llvmTablegen: opts.llvmTablegen,
      cmakeBin: opts.cmakeBin,
      ninjaBin: opts.ninjaBin,
      wasiEnv,
      jobs: opts.jobs,
    });
    const [o2Driver, o2Llc, o2WasmLd, o2Opt] = await Promise.all([
      measureFileAsync(o2Built.driverWasm),
      measureFileAsync(o2Built.llcWasm),
      measureFileAsync(o2Built.lldWasm),
      existsSync(o2Built.optWasm) ? measureFileAsync(o2Built.optWasm) : Promise.resolve(null),
    ]);
    results.ablations["o2-unstripped"] = { driver: o2Driver, llc: o2Llc, wasmLd: o2WasmLd, opt: o2Opt };
  }

  // 3. `-Oz` + ThinLTO + `--gc-sections --strip-all` (+ Binaryen `wasm-opt -Oz`) ablation.
  if (!opts.skipLto) {
    const ltoDir = join(opts.workRoot, "oz-thinlto");
    const ltoBuilt = buildLlvmVariant({
      workSrcDir,
      buildDir: ltoDir,
      optLevel: "Oz",
      lto: true,
      sections: true,
      gcSections: true,
      stripAll: true,
      slimDriver: false,
      llvmTablegen: opts.llvmTablegen,
      cmakeBin: opts.cmakeBin,
      ninjaBin: opts.ninjaBin,
      wasiEnv,
      jobs: opts.jobs,
    });
    const ltoOptDriver = join(ltoDir, "llvm-wasm-driver.opt.wasm");
    const ltoOptLlc = join(ltoDir, "llc.opt.wasm");
    const ltoOptLld = join(ltoDir, "wasm-ld.opt.wasm");
    const [ltoDriver, ltoLlc, ltoWasmLd, ltoBinDriver, ltoBinLlc, ltoBinLld] = await Promise.all([
      measureFileAsync(ltoBuilt.driverWasm),
      measureFileAsync(ltoBuilt.llcWasm),
      measureFileAsync(ltoBuilt.lldWasm),
      optimizeWasmAsync(ltoBuilt.driverWasm, ltoOptDriver, opts.wasmOptBin),
      optimizeWasmAsync(ltoBuilt.llcWasm, ltoOptLlc, opts.wasmOptBin),
      optimizeWasmAsync(ltoBuilt.lldWasm, ltoOptLld, opts.wasmOptBin),
    ]);
    results.ablations["oz-thinlto-gc-strip"] = { driver: ltoDriver, llc: ltoLlc, wasmLd: ltoWasmLd };
    results.ablations["oz-thinlto-gc-strip-binaryen"] = {
      driver: ltoBinDriver,
      llc: ltoBinLlc,
      wasmLd: ltoBinLld,
    };
    // Install the smallest single-module driver into distDir if ThinLTO beat non-LTO.
    if (ltoBinDriver.gzipBytes < results.ablations["oz-gc-strip-binaryen"].driver.gzipBytes) {
      copyFileSync(ltoOptDriver, optDriverOut);
      copyFileSync(ltoOptLlc, optLlcOut);
      copyFileSync(ltoOptLld, optLldOut);
    }
  }

  // 4. Freestanding runtime static archives + final dist manifest.json.
  const rtRes = buildRuntimeArchives({ outDir: join(opts.distDir, "runtime"), optLevel: "-Oz" });
  results.runtimeArchives = rtRes.manifest;
  const manifest = await buildManifestAsync({ distDir: opts.distDir, llvmVersion: opts.llvmVersion });
  writeFileSync(join(opts.distDir, "manifest.json"), `${JSON.stringify(manifest, null, 2)}\n`);
  writeFileSync(opts.outJson, `${JSON.stringify(results, null, 2)}\n`);
  console.log(`wrote ${opts.outJson} and ${join(opts.distDir, "manifest.json")}`);
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  await main();
}
