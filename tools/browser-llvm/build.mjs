#!/usr/bin/env node
// Reproducible WebAssembly-only browser LLVM + LLD builder & size ablation runner (#2536).
//
// Builds WebAssembly-only LLVM + LLD (`LLVM_TARGETS_TO_BUILD=WebAssembly`,
// excluding Clang, unrelated targets, host C++ headers, and WASI sysroot) to
// WASI Preview 1 `.wasm`, builds precompiled freestanding `wasm32-unknown-unknown`
// runtime static archives (`build-rt-archives.mjs`), and emits `manifest.json`.
import { spawnSync } from "node:child_process";
import { chmodSync, copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { REPO_ROOT, buildRuntimeArchives, measureBufferSizes } from "./build-rt-archives.mjs";
import { buildManifest } from "./emit-manifest.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const TOOLCHAIN_CMAKE = join(here, "cmake/wasm32-wasip1-toolchain.cmake");
const DRIVER_SRC_DIR = join(here, "driver");
const WASI_COMPAT_DIR = join(here, "wasi-compat");

const BINARYEN_FLAGS = [
  "-Oz",
  "--enable-bulk-memory",
  "--enable-sign-ext",
  "--enable-mutable-globals",
  "--enable-nontrapping-float-to-int",
];

const LLVM_CORE_NINJA_TARGETS = [
  "llc",
  "opt",
  "lldWasm",
  "lldCommon",
  "LLVMCore",
  "LLVMIRReader",
  "LLVMAsmParser",
  "LLVMBitReader",
  "LLVMPasses",
  "LLVMSupport",
  "LLVMTarget",
  "LLVMTargetParser",
  "LLVMMC",
  "LLVMAsmPrinter",
  "LLVMCodeGen",
  "LLVMSelectionDAG",
  "LLVMWebAssemblyCodeGen",
  "LLVMWebAssemblyAsmParser",
  "LLVMWebAssemblyDesc",
  "LLVMWebAssemblyInfo",
];

const run = (cmd, args, opts = {}) => {
  const res = spawnSync(cmd, args, {
    stdio: opts.capture ? ["ignore", "pipe", "pipe"] : "inherit",
    encoding: "utf8",
    env: opts.env ?? process.env,
    cwd: opts.cwd,
  });
  if (res.error) throw new Error(`failed to spawn ${cmd}: ${res.error.message}`);
  if (res.status !== 0) {
    const detail = opts.capture ? `\n${res.stdout}\n${res.stderr}` : "";
    throw new Error(`${cmd} ${args.join(" ")} failed (exit ${res.status})${detail}`);
  }
  return res;
};

const ensureSymlink = (target, linkPath) => {
  rmSync(linkPath, { force: true, recursive: true });
  symlinkSync(resolve(target), linkPath);
};

const ensureShallowSymlinkDir = (realDir, dstDir) => {
  rmSync(dstDir, { force: true, recursive: true });
  mkdirSync(dstDir, { recursive: true });
  const abs = resolve(realDir);
  for (const entry of readdirSync(abs)) {
    symlinkSync(join(abs, entry), join(dstDir, entry));
  }
};

export const assembleSourceView = ({ llvmSrc, lldSrc, workSrcDir }) => {
  mkdirSync(workSrcDir, { recursive: true });
  const pick = (base, sub) => (existsSync(join(base, sub)) ? join(base, sub) : base);
  // Real directory with symlinked children so `llvm/../lld` resolves inside `workSrcDir`.
  ensureShallowSymlinkDir(pick(llvmSrc, "llvm"), join(workSrcDir, "llvm"));
  if (existsSync(join(llvmSrc, "cmake"))) ensureSymlink(join(llvmSrc, "cmake"), join(workSrcDir, "cmake"));
  else if (existsSync(join(lldSrc, "cmake"))) ensureSymlink(join(lldSrc, "cmake"), join(workSrcDir, "cmake"));
  if (existsSync(join(llvmSrc, "third-party"))) ensureSymlink(join(llvmSrc, "third-party"), join(workSrcDir, "third-party"));
  ensureShallowSymlinkDir(pick(lldSrc, "lld"), join(workSrcDir, "lld"));
  if (existsSync(join(lldSrc, "libunwind"))) ensureSymlink(join(lldSrc, "libunwind"), join(workSrcDir, "libunwind"));
};

export const createWasiWrapperScripts = (binDir, cfg) => {
  mkdirSync(binDir, { recursive: true });
  const writeWrap = (name, compiler, extra) => {
    const p = join(binDir, name);
    const lines = [
      "#!/usr/bin/env bash",
      "set -euo pipefail",
      `exec "${compiler}" \\`,
      `  --target=wasm32-unknown-wasip1 \\`,
      `  -Wno-unused-command-line-argument \\`,
      `  -fuse-ld="${cfg.wasmLd}" \\`,
      `  --sysroot="${cfg.wasilibc}" \\`,
      ...extra.map((x) => `  ${x} \\`),
      `  -isystem "${cfg.clangBuiltinInc}" \\`,
      `  -isystem "${cfg.wasilibcDev}/include/wasm32-wasip1" \\`,
      `  -L"${cfg.libcxx}/lib" \\`,
      `  -L"${cfg.compilerRt}/lib/wasip1" \\`,
      `  -L"${cfg.wasilibc}/lib/wasm32-wasip1" \\`,
      `  "$@"`,
    ];
    writeFileSync(p, `${lines.join("\n")}\n`);
    chmodSync(p, 0o755);
    return p;
  };
  const cc = writeWrap("wasm32-wasip1-clang", cfg.clang, []);
  const cxx = writeWrap("wasm32-wasip1-clang++", cfg.clangxx, [
    `-isystem "${cfg.libcxxDev}/include/c++/v1"`,
  ]);
  return { cc, cxx };
};

export const buildLlvmVariant = (opts) => {
  const {
    workSrcDir,
    buildDir,
    optLevel = "Oz",
    lto = false,
    sections = true,
    gcSections = true,
    stripAll = true,
    slimDriver = false,
    llvmTablegen,
    cmakeBin = "cmake",
    ninjaBin = "ninja",
    wasiEnv,
    jobs = Math.max(1, cpus().length),
  } = opts;

  const llvmBuildDir = join(buildDir, "llvm");
  const driverBuildDir = join(buildDir, slimDriver ? "driver-slim" : "driver");

  const cFlags = [
    `-${optLevel}`,
    `-I${WASI_COMPAT_DIR}`,
    "-D_WASI_EMULATED_SIGNAL",
    "-D_WASI_EMULATED_PROCESS_CLOCKS",
    "-D_WASI_EMULATED_GETPID",
    ...(sections ? ["-ffunction-sections", "-fdata-sections"] : []),
    ...(lto ? ["-flto=thin"] : []),
  ].join(" ");
  const cxxFlags = `${cFlags} -fno-exceptions -fno-rtti`;
  const ldFlags = [
    "-nodefaultlibs",
    "-lc++",
    "-lc++abi",
    "-lc",
    "-lwasi-emulated-signal",
    "-lwasi-emulated-process-clocks",
    "-lwasi-emulated-getpid",
    "-lclang_rt.builtins-wasm32",
    "-Wl,--stack-first",
    "-Wl,-z,stack-size=8388608",
    ...(gcSections ? ["-Wl,--gc-sections"] : []),
    ...(stripAll ? ["-Wl,--strip-all"] : []),
    ...(lto ? ["-flto=thin"] : []),
  ].join(" ");

  const env = { ...process.env, NIX_HARDENING_ENABLE: "", ...wasiEnv };

  if (!existsSync(join(llvmBuildDir, "build.ninja"))) {
    run(
      cmakeBin,
      [
        "-G", "Ninja",
        `-DCMAKE_MAKE_PROGRAM=${ninjaBin}`,
        "-S", join(workSrcDir, "llvm"),
        "-B", llvmBuildDir,
        `-DCMAKE_TOOLCHAIN_FILE=${TOOLCHAIN_CMAKE}`,
        "-DCMAKE_BUILD_TYPE=MinSizeRel",
        `-DCMAKE_C_FLAGS_MINSIZEREL=-${optLevel} -DNDEBUG`,
        `-DCMAKE_CXX_FLAGS_MINSIZEREL=-${optLevel} -DNDEBUG`,
        `-DCMAKE_C_FLAGS=${cFlags}`,
        `-DCMAKE_CXX_FLAGS=${cxxFlags}`,
        `-DCMAKE_EXE_LINKER_FLAGS=${ldFlags}`,
        `-DLLVM_TABLEGEN=${llvmTablegen}`,
        "-DLLVM_TARGET_ARCH=wasm32",
        "-DLLVM_DEFAULT_TARGET_TRIPLE=wasm32-unknown-unknown",
        "-DLLVM_HOST_TRIPLE=wasm32-unknown-wasip1",
        "-DLLVM_TARGETS_TO_BUILD=WebAssembly",
        "-DLLVM_ENABLE_PROJECTS=lld",
        `-DLLVM_EXTERNAL_LLD_SOURCE_DIR=${join(workSrcDir, "lld")}`,
        "-DLLVM_ENABLE_THREADS=OFF",
        "-DLLVM_ENABLE_EH=OFF",
        "-DLLVM_ENABLE_RTTI=OFF",
        "-DLLVM_ENABLE_ASSERTIONS=OFF",
        "-DLLVM_ENABLE_ZLIB=OFF",
        "-DLLVM_ENABLE_ZSTD=OFF",
        "-DLLVM_ENABLE_LIBXML2=OFF",
        "-DLLVM_ENABLE_TERMINFO=OFF",
        "-DLLVM_ENABLE_CURSES=OFF",
        "-DLLVM_ENABLE_LIBEDIT=OFF",
        "-DLLVM_ENABLE_FFI=OFF",
        "-DLLVM_ENABLE_PLUGINS=OFF",
        "-DLLVM_ENABLE_BACKTRACES=OFF",
        "-DLLVM_ENABLE_CRASH_OVERRIDES=OFF",
        "-DLLVM_ENABLE_UNWIND_TABLES=OFF",
        "-DLLVM_ENABLE_DUMP=OFF",
        "-DLLVM_BUILD_TOOLS=ON",
        "-DLLVM_BUILD_UTILS=OFF",
        "-DLLVM_INCLUDE_TESTS=OFF",
        "-DLLVM_INCLUDE_EXAMPLES=OFF",
        "-DLLVM_INCLUDE_BENCHMARKS=OFF",
        "-DLLVM_INCLUDE_DOCS=OFF",
        "-DLLVM_INCLUDE_UTILS=OFF",
        "-DLLD_BUILD_TOOLS=ON",
        "-DUNIX=1",
        "-DHAVE_CXX_ATOMICS_WITHOUT_LIB=1",
        "-DHAVE_CXX_ATOMICS64_WITHOUT_LIB=1",
      ],
      { env },
    );
  }

  run(ninjaBin, ["-C", llvmBuildDir, `-j${jobs}`, ...LLVM_CORE_NINJA_TARGETS], { env });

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
      `-DCMAKE_CXX_FLAGS_MINSIZEREL=-${optLevel} -DNDEBUG`,
      `-DCMAKE_CXX_FLAGS=${cxxFlags}`,
      `-DCMAKE_EXE_LINKER_FLAGS=${ldFlags}`,
      `-DFLICK_DRIVER_SLIM=${slimDriver ? "ON" : "OFF"}`,
      `-DLLVM_BUILD_DIR=${llvmBuildDir}`,
      `-DLLVM_SOURCE_DIR=${join(workSrcDir, "llvm")}`,
      `-DLLD_SOURCE_DIR=${join(workSrcDir, "lld")}`,
    ],
    { env },
  );
  run(ninjaBin, ["-C", driverBuildDir, `-j${jobs}`, "llvm-wasm-driver", "wasm-ld"], { env });

  const pickExe = (base) => (existsSync(`${base}.wasm`) ? `${base}.wasm` : base);
  return {
    driverWasm: join(driverBuildDir, "llvm-wasm-driver.wasm"),
    llcWasm: pickExe(join(llvmBuildDir, "bin/llc")),
    lldWasm: join(driverBuildDir, "wasm-ld.wasm"),
    optWasm: pickExe(join(llvmBuildDir, "bin/opt")),
  };
};

export const optimizeWasmBinary = (inputPath, outputPath, wasmOptBin = "wasm-opt") => {
  run(wasmOptBin, [...BINARYEN_FLAGS, inputPath, "-o", outputPath]);
  return measureBufferSizes(readFileSync(outputPath));
};

const parseArgs = (argv) => {
  const opts = {
    llvmSrc: process.env.FLICK_BROWSER_LLVM_SRC,
    lldSrc: process.env.FLICK_BROWSER_LLD_SRC,
    outDir: join(REPO_ROOT, "target/browser-llvm/dist"),
    buildDir: join(REPO_ROOT, "target/browser-llvm/build"),
    optLevel: "Oz",
    lto: false,
    binaryen: true,
    llvmVersion: "21.1.8",
    llvmTablegen: process.env.LLVM_TABLEGEN ?? "llvm-tblgen",
    cmakeBin: process.env.CMAKE ?? "cmake",
    ninjaBin: process.env.NINJA ?? "ninja",
    wasmOptBin: process.env.WASM_OPT ?? "wasm-opt",
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--llvm-src" && argv[i + 1]) opts.llvmSrc = argv[++i];
    else if (a === "--lld-src" && argv[i + 1]) opts.lldSrc = argv[++i];
    else if (a === "--out-dir" && argv[i + 1]) opts.outDir = argv[++i];
    else if (a === "--build-dir" && argv[i + 1]) opts.buildDir = argv[++i];
    else if (a === "--opt" && argv[i + 1]) opts.optLevel = argv[++i];
    else if (a === "--lto") opts.lto = true;
    else if (a === "--no-binaryen") opts.binaryen = false;
    else if (a === "--llvm-version" && argv[i + 1]) opts.llvmVersion = argv[++i];
    else if (a === "--tblgen" && argv[i + 1]) opts.llvmTablegen = argv[++i];
    else if (a === "--cmake" && argv[i + 1]) opts.cmakeBin = argv[++i];
    else if (a === "--ninja" && argv[i + 1]) opts.ninjaBin = argv[++i];
    else if (a === "--wasm-opt" && argv[i + 1]) opts.wasmOptBin = argv[++i];
    else throw new Error(`unknown argument: ${a}`);
  }
  return opts;
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  if (!opts.llvmSrc || !opts.lldSrc) {
    throw new Error("--llvm-src and --lld-src (or FLICK_BROWSER_LLVM_SRC / FLICK_BROWSER_LLD_SRC) are required");
  }
  const workSrcDir = join(opts.buildDir, "src-view");
  assembleSourceView({ llvmSrc: opts.llvmSrc, lldSrc: opts.lldSrc, workSrcDir });

  const built = buildLlvmVariant({
    ...opts,
    workSrcDir,
    wasiEnv: {
      WASI_CC: process.env.WASI_CC,
      WASI_CXX: process.env.WASI_CXX,
      WASI_AR: process.env.WASI_AR,
      WASI_RANLIB: process.env.WASI_RANLIB,
    },
  });

  const binOut = join(opts.outDir, "bin");
  mkdirSync(binOut, { recursive: true });
  const pairs = [
    [built.driverWasm, join(binOut, "llvm-wasm-driver.wasm")],
    [built.llcWasm, join(binOut, "llc.wasm")],
    [built.lldWasm, join(binOut, "wasm-ld.wasm")],
    [built.optWasm, join(binOut, "opt.wasm")],
  ];
  for (const [src, dst] of pairs) {
    if (!existsSync(src)) continue;
    if (opts.binaryen) optimizeWasmBinary(src, dst, opts.wasmOptBin);
    else copyFileSync(src, dst);
  }

  buildRuntimeArchives({ outDir: join(opts.outDir, "runtime"), optLevel: `-${opts.optLevel}` });
  const manifest = buildManifest({ distDir: opts.outDir, llvmVersion: opts.llvmVersion });
  const manifestPath = join(opts.outDir, "manifest.json");
  writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`);
  console.log(`Built browser LLVM distribution into ${opts.outDir} (${manifestPath})`);
}
