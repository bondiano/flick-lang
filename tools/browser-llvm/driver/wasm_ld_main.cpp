// WebAssembly-only standalone `wasm-ld` WASI Preview 1 driver (#2536).
// Links only `lldWasm` + `lldCommon` (excluding ELF, COFF, Mach-O, and MinGW
// linkers) for a fair modular-vs-monolithic size comparison against
// `llvm-wasm-driver.wasm`.

#include "lld/Common/Driver.h"
#include "llvm/Support/raw_ostream.h"

#include <vector>

LLD_HAS_DRIVER(wasm)

int main(int argc, char **argv) {
  std::vector<const char *> args;
  args.reserve(static_cast<size_t>(argc));
  args.push_back("wasm-ld");
  for (int i = 1; i < argc; ++i) {
    args.push_back(argv[i]);
  }
  return lld::wasm::link(args, llvm::outs(), llvm::errs(),
                         /*exitEarly=*/false, /*disableOutput=*/false)
             ? 0
             : 1;
}
