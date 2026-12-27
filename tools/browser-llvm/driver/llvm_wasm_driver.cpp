// Single-entry WebAssembly-only LLVM + LLD WASI Preview 1 driver (#2536).
//
// Combines LLVM IR parsing/verification, optional optimization, WebAssembly
// object emission, and `lld::wasm::link` inside a single WASI Preview 1 module
// so browser builds share LLVMCore/LLVMSupport/WebAssemblyCodeGen once instead
// of duplicating them across separate `opt`, `llc`, and `wasm-ld` binaries.
//
// Builds cleanly with `-fno-exceptions -fno-rtti` and `LLVM_ENABLE_THREADS=OFF`.

#include "lld/Common/Driver.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Support/CodeGen.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Format.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Triple.h"

#ifndef FLICK_DRIVER_SLIM
#include "llvm/Analysis/CGSCCPassManager.h"
#include "llvm/Analysis/LoopAnalysisManager.h"
#include "llvm/Passes/OptimizationLevel.h"
#include "llvm/Passes/PassBuilder.h"
#endif

#include <chrono>
#include <cstdio>
#include <memory>
#include <optional>
#include <string>
#include <vector>

LLD_HAS_DRIVER(wasm)

namespace {

enum class BuildProfile {
  Debug,
  Release,
  Size,
};

struct CompileOptions {
  std::string inputPath;
  std::string outputPath;
  std::string objOutputPath;
  BuildProfile profile = BuildProfile::Debug;
  std::vector<std::string> exports;
  std::vector<std::string> archives;
  bool allowUndefined = false;
  bool exportDynamic = false;
  bool stripAll = true;
  bool gcSections = true;
  std::string initialMemory;
  std::string maxMemory;
};

void initWebAssemblyTargetOnly() {
  static bool initialized = false;
  if (initialized) return;
  LLVMInitializeWebAssemblyTargetInfo();
  LLVMInitializeWebAssemblyTarget();
  LLVMInitializeWebAssemblyTargetMC();
  LLVMInitializeWebAssemblyAsmPrinter();
  initialized = true;
}

bool parseProfile(llvm::StringRef raw, BuildProfile &out) {
  if (raw == "debug" || raw == "O0") {
    out = BuildProfile::Debug;
    return true;
  }
  if (raw == "release" || raw == "O2") {
    out = BuildProfile::Release;
    return true;
  }
  if (raw == "size" || raw == "Oz") {
    out = BuildProfile::Size;
    return true;
  }
  return false;
}

std::unique_ptr<llvm::Module> parseAndVerifyIr(const std::string &inputPath,
                                               llvm::LLVMContext &ctx) {
  llvm::SMDiagnostic diag;
  std::unique_ptr<llvm::Module> mod = llvm::parseIRFile(inputPath, diag, ctx);
  if (!mod) {
    diag.print("llvm-wasm-driver", llvm::errs());
    return nullptr;
  }
  if (llvm::verifyModule(*mod, &llvm::errs())) {
    llvm::errs() << "llvm-wasm-driver: LLVM IR verification failed for "
                 << inputPath << "\n";
    return nullptr;
  }
  return mod;
}

bool compileIrToObject(const std::string &inputPath,
                       const std::string &objPath,
                       BuildProfile profile) {
  initWebAssemblyTargetOnly();

  llvm::LLVMContext ctx;
  std::unique_ptr<llvm::Module> mod = parseAndVerifyIr(inputPath, ctx);
  if (!mod) return false;

  const llvm::Triple targetTriple("wasm32-unknown-unknown");
  mod->setTargetTriple(targetTriple);

  std::string targetError;
  const llvm::Target *target =
      llvm::TargetRegistry::lookupTarget(targetTriple, targetError);
  if (!target) {
    llvm::errs() << "llvm-wasm-driver: WebAssembly target unavailable: "
                 << targetError << "\n";
    return false;
  }

  llvm::TargetOptions targetOpts;
  targetOpts.FunctionSections = true;
  targetOpts.DataSections = true;

  const llvm::CodeGenOptLevel cgOpt = (profile == BuildProfile::Debug)
                                          ? llvm::CodeGenOptLevel::None
                                          : llvm::CodeGenOptLevel::Default;

  std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
      targetTriple, "generic", "", targetOpts, llvm::Reloc::Static,
      std::nullopt, cgOpt));
  if (!tm) {
    llvm::errs() << "llvm-wasm-driver: failed to create wasm32 TargetMachine\n";
    return false;
  }

  if (mod->getDataLayout().isDefault()) {
    mod->setDataLayout(tm->createDataLayout());
  }

#ifndef FLICK_DRIVER_SLIM
  if (profile != BuildProfile::Debug) {
    llvm::LoopAnalysisManager lam;
    llvm::FunctionAnalysisManager fam;
    llvm::CGSCCAnalysisManager cgam;
    llvm::ModuleAnalysisManager mam;

    llvm::PassBuilder pb(tm.get());
    pb.registerModuleAnalyses(mam);
    pb.registerCGSCCAnalyses(cgam);
    pb.registerFunctionAnalyses(fam);
    pb.registerLoopAnalyses(lam);
    pb.crossRegisterProxies(lam, fam, cgam, mam);

    const llvm::OptimizationLevel optLevel =
        (profile == BuildProfile::Size) ? llvm::OptimizationLevel::Oz
                                        : llvm::OptimizationLevel::O2;
    llvm::ModulePassManager mpm = pb.buildPerModuleDefaultPipeline(optLevel);
    mpm.run(*mod, mam);

    if (llvm::verifyModule(*mod, &llvm::errs())) {
      llvm::errs() << "llvm-wasm-driver: post-opt IR verification failed\n";
      return false;
    }
  }
#endif

  std::error_code ec;
  llvm::raw_fd_ostream dest(objPath, ec, llvm::sys::fs::OF_None);
  if (ec) {
    llvm::errs() << "llvm-wasm-driver: cannot open object output '" << objPath
                 << "': " << ec.message() << "\n";
    return false;
  }

  llvm::legacy::PassManager codegenPm;
  if (tm->addPassesToEmitFile(codegenPm, dest, nullptr,
                              llvm::CodeGenFileType::ObjectFile)) {
    llvm::errs()
        << "llvm-wasm-driver: wasm32 TargetMachine cannot emit object file\n";
    return false;
  }
  codegenPm.run(*mod);
  dest.flush();
  if (dest.has_error()) {
    llvm::errs() << "llvm-wasm-driver: write error emitting '" << objPath
                 << "': " << dest.error().message() << "\n";
    dest.clear_error();
    return false;
  }
  return true;
}

bool linkWasmObjects(const CompileOptions &opts, const std::string &objPath) {
  std::vector<std::string> storage;
  storage.push_back("wasm-ld");
  storage.push_back("--no-entry");
  if (opts.gcSections) storage.push_back("--gc-sections");
  if (opts.stripAll) storage.push_back("--strip-all");
  if (opts.allowUndefined) storage.push_back("--allow-undefined");
  if (opts.exportDynamic) storage.push_back("--export-dynamic");
  if (!opts.initialMemory.empty()) {
    storage.push_back("--initial-memory=" + opts.initialMemory);
  }
  if (!opts.maxMemory.empty()) {
    storage.push_back("--max-memory=" + opts.maxMemory);
  }
  for (const std::string &sym : opts.exports) {
    storage.push_back("--export=" + sym);
  }
  storage.push_back(objPath);
  for (const std::string &archive : opts.archives) {
    storage.push_back(archive);
  }
  storage.push_back("-o");
  storage.push_back(opts.outputPath);

  std::vector<const char *> ldArgs;
  ldArgs.reserve(storage.size());
  for (const std::string &arg : storage) {
    ldArgs.push_back(arg.c_str());
  }

  return lld::wasm::link(ldArgs, llvm::outs(), llvm::errs(),
                         /*exitEarly=*/false, /*disableOutput=*/false);
}

bool takeFlagValue(int argc, char **argv, int &idx, llvm::StringRef flag,
                   std::string &out) {
  llvm::StringRef cur(argv[idx]);
  if (cur == flag) {
    if (idx + 1 >= argc) {
      llvm::errs() << "llvm-wasm-driver: missing value for " << flag << "\n";
      return false;
    }
    out = argv[++idx];
    return true;
  }
  if (cur.starts_with(flag) && cur.size() > flag.size() &&
      cur[flag.size()] == '=') {
    out = cur.substr(flag.size() + 1).str();
    return true;
  }
  return false;
}

bool parseCompileOptions(int argc, char **argv, int startIdx,
                         CompileOptions &opts) {
  for (int i = startIdx; i < argc; ++i) {
    llvm::StringRef arg(argv[i]);
    std::string val;
    if (arg == "--input" || arg.starts_with("--input=")) {
      if (!takeFlagValue(argc, argv, i, "--input", opts.inputPath)) return false;
    } else if (arg == "--output" || arg.starts_with("--output=")) {
      if (!takeFlagValue(argc, argv, i, "--output", opts.outputPath)) return false;
    } else if (arg == "--obj-output" || arg.starts_with("--obj-output=")) {
      if (!takeFlagValue(argc, argv, i, "--obj-output", opts.objOutputPath)) return false;
    } else if (arg == "--profile" || arg.starts_with("--profile=")) {
      if (!takeFlagValue(argc, argv, i, "--profile", val)) return false;
      if (!parseProfile(val, opts.profile)) {
        llvm::errs() << "llvm-wasm-driver: invalid --profile '" << val
                     << "' (expected debug|release|size)\n";
        return false;
      }
    } else if (arg == "--export" || arg.starts_with("--export=")) {
      if (!takeFlagValue(argc, argv, i, "--export", val)) return false;
      opts.exports.push_back(std::move(val));
    } else if (arg == "--archive" || arg.starts_with("--archive=")) {
      if (!takeFlagValue(argc, argv, i, "--archive", val)) return false;
      opts.archives.push_back(std::move(val));
    } else if (arg == "--initial-memory" ||
               arg.starts_with("--initial-memory=")) {
      if (!takeFlagValue(argc, argv, i, "--initial-memory", opts.initialMemory)) return false;
    } else if (arg == "--max-memory" || arg.starts_with("--max-memory=")) {
      if (!takeFlagValue(argc, argv, i, "--max-memory", opts.maxMemory)) return false;
    } else if (arg == "--allow-undefined") {
      opts.allowUndefined = true;
    } else if (arg == "--export-dynamic") {
      opts.exportDynamic = true;
    } else if (arg == "--no-strip") {
      opts.stripAll = false;
    } else if (arg == "--no-gc-sections") {
      opts.gcSections = false;
    } else {
      llvm::errs() << "llvm-wasm-driver: unknown option '" << arg << "'\n";
      return false;
    }
  }
  return true;
}

void printUsage() {
  llvm::errs()
      << "Usage:\n"
      << "  llvm-wasm-driver compile-link --input <file.ll> --output <file.wasm> [options]\n"
      << "  llvm-wasm-driver compile --input <file.ll> --output <file.o> [--profile debug|release|size]\n"
      << "  llvm-wasm-driver verify --input <file.ll>\n"
      << "  llvm-wasm-driver link [wasm-ld args...]\n";
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 2) {
    printUsage();
    return 2;
  }

  const llvm::StringRef cmd(argv[1]);
  if (cmd == "--version") {
    llvm::outs() << "flick-llvm-wasm-driver (LLVM " << LLVM_VERSION_STRING
#ifdef FLICK_DRIVER_SLIM
                 << ", slim"
#else
                 << ", full"
#endif
                 << ", target=WebAssembly)\n";
    return 0;
  }

  if (cmd == "verify") {
    CompileOptions opts;
    if (!parseCompileOptions(argc, argv, 2, opts) || opts.inputPath.empty()) {
      llvm::errs() << "llvm-wasm-driver verify requires --input <file.ll>\n";
      return 2;
    }
    llvm::LLVMContext ctx;
    return parseAndVerifyIr(opts.inputPath, ctx) ? 0 : 1;
  }

  if (cmd == "compile") {
    CompileOptions opts;
    if (!parseCompileOptions(argc, argv, 2, opts) || opts.inputPath.empty() ||
        opts.outputPath.empty()) {
      llvm::errs()
          << "llvm-wasm-driver compile requires --input <file.ll> --output <file.o>\n";
      return 2;
    }
    return compileIrToObject(opts.inputPath, opts.outputPath, opts.profile) ? 0 : 1;
  }

  if (cmd == "link") {
    std::vector<const char *> ldArgs;
    ldArgs.reserve(static_cast<size_t>(argc));
    ldArgs.push_back("wasm-ld");
    for (int i = 2; i < argc; ++i) {
      ldArgs.push_back(argv[i]);
    }
    return lld::wasm::link(ldArgs, llvm::outs(), llvm::errs(),
                           /*exitEarly=*/false, /*disableOutput=*/false)
               ? 0
               : 1;
  }

  if (cmd == "compile-link") {
    CompileOptions opts;
    if (!parseCompileOptions(argc, argv, 2, opts) || opts.inputPath.empty() ||
        opts.outputPath.empty()) {
      llvm::errs() << "llvm-wasm-driver compile-link requires --input <file.ll> --output <file.wasm>\n";
      return 2;
    }

    const bool keepObj = !opts.objOutputPath.empty();
    const std::string objPath = keepObj ? opts.objOutputPath : (opts.outputPath + ".o");

    const auto t0 = std::chrono::steady_clock::now();
    if (!compileIrToObject(opts.inputPath, objPath, opts.profile)) {
      return 1;
    }
    const auto t1 = std::chrono::steady_clock::now();

    const bool linked = linkWasmObjects(opts, objPath);
    const auto t2 = std::chrono::steady_clock::now();

    if (!keepObj) {
      std::remove(objPath.c_str());
    }
    if (!linked) {
      return 1;
    }

    const double codegenMs =
        std::chrono::duration<double, std::milli>(t1 - t0).count();
    const double linkMs =
        std::chrono::duration<double, std::milli>(t2 - t1).count();
    llvm::outs() << "[driver-timing] codegen_ms=" << llvm::format("%.3f", codegenMs)
                 << " link_ms=" << llvm::format("%.3f", linkMs) << "\n";
    return 0;
  }

  llvm::errs() << "llvm-wasm-driver: unknown command '" << cmd << "'\n";
  printUsage();
  return 2;
}
