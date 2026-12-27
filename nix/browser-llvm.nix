# Reproducible WebAssembly-only browser LLVM + LLD + freestanding runtime archive
# distribution (#2536).
#
# Built strictly from pinned `nixpkgs` (`llvmPackages_21` sources + `pkgsCross.wasi32`
# WASI Preview 1 toolchain + Binaryen `wasm-opt`). Excludes Clang, non-WebAssembly
# targets, host C++ headers, and WASI sysroots from the output artifacts.
{
  lib,
  stdenv,
  pkgsCross,
  llvmPackages_21,
  cmake,
  ninja,
  python3,
  binaryen,
  nodejs_24,
  optLevel ? "Oz",
  enableLto ? false,
  enableBinaryen ? true,
}:

let
  wasi = pkgsCross.wasi32;
  wasiCc = wasi.stdenv.cc;
  wasiBintools = wasiCc.bintools;
  llvmVersion = llvmPackages_21.llvm.version;
  llvmSrc = llvmPackages_21.llvm.src;
  lldSrc = llvmPackages_21.lld.src;
  tblgen = llvmPackages_21.tblgen;

  baseFlags = lib.concatStringsSep " " (
    [
      "-${optLevel}"
      "-ffunction-sections"
      "-fdata-sections"
      "-D_WASI_EMULATED_SIGNAL"
      "-D_WASI_EMULATED_PROCESS_CLOCKS"
      "-D_WASI_EMULATED_GETPID"
    ]
    ++ lib.optional enableLto "-flto=thin"
  );

  linkerFlags = lib.concatStringsSep " " (
    [
      "-Wl,--stack-first"
      "-Wl,-z,stack-size=8388608"
      "-Wl,--gc-sections"
      "-Wl,--strip-all"
      "-lwasi-emulated-signal"
      "-lwasi-emulated-process-clocks"
      "-lwasi-emulated-getpid"
    ]
    ++ lib.optional enableLto "-flto=thin"
  );

  driverSrc = lib.cleanSource ../tools/browser-llvm;
  cFlags = "${baseFlags} -I${driverSrc}/wasi-compat";
  cxxFlags = "${baseFlags} -fno-exceptions -fno-rtti -I${driverSrc}/wasi-compat";
  runtimeSrc = lib.cleanSource ../backends/native/runtime;
in
stdenv.mkDerivation {
  pname = "flick-browser-llvm";
  version = llvmVersion;

  dontUnpack = true;
  dontConfigure = true;

  nativeBuildInputs = [
    cmake
    ninja
    python3
    binaryen
    nodejs_24
    llvmPackages_21.clang
    llvmPackages_21.llvm
    tblgen
    wasiCc
    wasiBintools
  ];

  # Avoid Nix hardening injecting _FORTIFY_SOURCE into freestanding runtime builds.
  hardeningDisable = [ "all" ];

  buildPhase = ''
    runHook preBuild

    export WORK="$TMPDIR/browser-llvm"
    mkdir -p "$WORK/src" "$WORK/build-llvm" "$WORK/build-driver" "$WORK/dist/bin" "$WORK/dist/runtime"

    # Assemble minimal LLVM + LLD source view with real top-level `llvm/` and `lld/`
    # directories so relative `../lld`, `../cmake`, and `../libunwind` resolve inside `$WORK/src`.
    mkdir -p "$WORK/src/llvm" "$WORK/src/lld"
    ln -s "${llvmSrc}/llvm/"* "$WORK/src/llvm/"
    ln -s "${llvmSrc}/cmake" "$WORK/src/cmake"
    ln -s "${llvmSrc}/third-party" "$WORK/src/third-party"
    ln -s "${lldSrc}/lld/"* "$WORK/src/lld/"
    ln -s "${lldSrc}/libunwind" "$WORK/src/libunwind"

    export WASI_CC="${wasiCc}/bin/wasm32-unknown-wasip1-clang"
    export WASI_CXX="${wasiCc}/bin/wasm32-unknown-wasip1-clang++"
    export WASI_AR="${wasiBintools}/bin/wasm32-unknown-wasip1-ar"
    export WASI_RANLIB="${wasiBintools}/bin/wasm32-unknown-wasip1-ranlib"

    # 1. Cross-compile WebAssembly-only LLVM + LLD libraries & modular tools.
    cmake -G Ninja -S "$WORK/src/llvm" -B "$WORK/build-llvm" \
      -DCMAKE_TOOLCHAIN_FILE="${driverSrc}/cmake/wasm32-wasip1-toolchain.cmake" \
      -DCMAKE_BUILD_TYPE=MinSizeRel \
      -DCMAKE_C_FLAGS_MINSIZEREL="-${optLevel} -DNDEBUG" \
      -DCMAKE_CXX_FLAGS_MINSIZEREL="-${optLevel} -DNDEBUG" \
      -DCMAKE_C_FLAGS="${cFlags}" \
      -DCMAKE_CXX_FLAGS="${cxxFlags}" \
      -DCMAKE_EXE_LINKER_FLAGS="${linkerFlags}" \
      -DLLVM_TABLEGEN="${tblgen}/bin/llvm-tblgen" \
      -DLLVM_TARGET_ARCH=wasm32 \
      -DLLVM_DEFAULT_TARGET_TRIPLE=wasm32-unknown-unknown \
      -DLLVM_HOST_TRIPLE=wasm32-unknown-wasip1 \
      -DLLVM_TARGETS_TO_BUILD=WebAssembly \
      -DLLVM_ENABLE_PROJECTS=lld \
      -DLLVM_EXTERNAL_LLD_SOURCE_DIR="$WORK/src/lld" \
      -DLLVM_ENABLE_THREADS=OFF \
      -DLLVM_ENABLE_EH=OFF \
      -DLLVM_ENABLE_RTTI=OFF \
      -DLLVM_ENABLE_ASSERTIONS=OFF \
      -DLLVM_ENABLE_ZLIB=OFF \
      -DLLVM_ENABLE_ZSTD=OFF \
      -DLLVM_ENABLE_LIBXML2=OFF \
      -DLLVM_ENABLE_TERMINFO=OFF \
      -DLLVM_ENABLE_CURSES=OFF \
      -DLLVM_ENABLE_LIBEDIT=OFF \
      -DLLVM_ENABLE_FFI=OFF \
      -DLLVM_ENABLE_PLUGINS=OFF \
      -DLLVM_ENABLE_BACKTRACES=OFF \
      -DLLVM_ENABLE_CRASH_OVERRIDES=OFF \
      -DLLVM_ENABLE_UNWIND_TABLES=OFF \
      -DLLVM_ENABLE_DUMP=OFF \
      -DLLVM_BUILD_TOOLS=ON \
      -DLLVM_BUILD_UTILS=OFF \
      -DLLVM_INCLUDE_TESTS=OFF \
      -DLLVM_INCLUDE_EXAMPLES=OFF \
      -DLLVM_INCLUDE_BENCHMARKS=OFF \
      -DLLVM_INCLUDE_DOCS=OFF \
      -DLLVM_INCLUDE_UTILS=OFF \
      -DLLD_BUILD_TOOLS=ON \
      -DUNIX=1 \
      -DHAVE_CXX_ATOMICS_WITHOUT_LIB=1 \
      -DHAVE_CXX_ATOMICS64_WITHOUT_LIB=1

    ninja -C "$WORK/build-llvm" -j "$NIX_BUILD_CORES" llc lldWasm lldCommon \
      LLVMCore LLVMIRReader LLVMAsmParser LLVMBitReader LLVMPasses LLVMSupport \
      LLVMTarget LLVMTargetParser LLVMMC LLVMAsmPrinter LLVMCodeGen LLVMSelectionDAG \
      LLVMWebAssemblyCodeGen LLVMWebAssemblyAsmParser LLVMWebAssemblyDesc LLVMWebAssemblyInfo

    # 2. Build the single-entry compile+link WASI driver and WebAssembly-only wasm-ld.
    cmake -G Ninja -S "${driverSrc}/driver" -B "$WORK/build-driver" \
      -DCMAKE_TOOLCHAIN_FILE="${driverSrc}/cmake/wasm32-wasip1-toolchain.cmake" \
      -DCMAKE_BUILD_TYPE=MinSizeRel \
      -DCMAKE_CXX_FLAGS_MINSIZEREL="-${optLevel} -DNDEBUG" \
      -DCMAKE_CXX_FLAGS="${cxxFlags}" \
      -DCMAKE_EXE_LINKER_FLAGS="${linkerFlags}" \
      -DLLVM_BUILD_DIR="$WORK/build-llvm" \
      -DLLVM_SOURCE_DIR="$WORK/src/llvm" \
      -DLLD_SOURCE_DIR="$WORK/src/lld"

    ninja -C "$WORK/build-driver" -j "$NIX_BUILD_CORES" llvm-wasm-driver wasm-ld

    cp "$WORK/build-driver/llvm-wasm-driver.wasm" "$WORK/dist/bin/llvm-wasm-driver.wasm"
    cp "$WORK/build-driver/wasm-ld.wasm" "$WORK/dist/bin/wasm-ld.wasm"
    if [ -f "$WORK/build-llvm/bin/llc.wasm" ]; then
      cp "$WORK/build-llvm/bin/llc.wasm" "$WORK/dist/bin/llc.wasm"
    else
      cp "$WORK/build-llvm/bin/llc" "$WORK/dist/bin/llc.wasm"
    fi

    ${lib.optionalString enableBinaryen ''
      for f in "$WORK/dist/bin"/*.wasm; do
        wasm-opt -Oz \
          --enable-bulk-memory \
          --enable-sign-ext \
          --enable-mutable-globals \
          --enable-nontrapping-float-to-int \
          "$f" -o "$f.opt"
        mv "$f.opt" "$f"
      done
    ''}

    # 3. Build deterministic freestanding wasm32-unknown-unknown C99 runtime archives.
    mkdir -p "$WORK/repo/backends/native" "$WORK/repo/tools"
    ln -s "${runtimeSrc}" "$WORK/repo/backends/native/runtime"
    ln -s "${driverSrc}" "$WORK/repo/tools/browser-llvm"
    node "$WORK/repo/tools/browser-llvm/build-rt-archives.mjs" \
      --out-dir "$WORK/dist/runtime" \
      --opt -Oz \
      --clang "${llvmPackages_21.clang}/bin/clang" \
      --ar "${llvmPackages_21.llvm}/bin/llvm-ar" \
      --nm "${llvmPackages_21.llvm}/bin/llvm-nm"

    # 4. Generate pinned SHA-256 manifest + size report.
    node "${driverSrc}/emit-manifest.mjs" \
      --dist-dir "$WORK/dist" \
      --llvm-version "${llvmVersion}" \
      --out "$WORK/dist/manifest.json"

    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out/bin" "$out/runtime" "$out/licenses"
    cp "$WORK/dist/bin/"*.wasm "$out/bin/"
    cp "$WORK/dist/runtime/"*.a "$WORK/dist/runtime/runtime-manifest.json" "$out/runtime/"
    cp "$WORK/dist/manifest.json" "$out/manifest.json"
    cp "${llvmSrc}/llvm/LICENSE.TXT" "$out/licenses/LLVM-LICENSE.TXT"
    cp "${lldSrc}/lld/LICENSE.TXT" "$out/licenses/LLD-LICENSE.TXT"
    runHook postInstall
  '';

  meta = {
    description = "WebAssembly-only browser LLVM + LLD WASI distribution and freestanding wasm32 runtime archives for Flick";
    homepage = "https://github.com/bondiano/flick-lang";
    license = with lib.licenses; [
      (lib.licenses.asl20 // { spdxId = "Apache-2.0 WITH LLVM-exception"; })
      mit
    ];
    platforms = [
      "x86_64-linux"
      "aarch64-linux"
      "aarch64-darwin"
    ];
  };
}
