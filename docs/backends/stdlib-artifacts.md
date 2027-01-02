# Verified Standard-Library Artifacts, Lazy IR, and Prebuilt Runtime Archives (`#2551`)

This document specifies the indexed standard-library distribution format (`FLKBIR02`), demand-driven IR decoding/lowering, unreached builtin pruning for `flick/native`, and verified target-specific C99 runtime static archives (`libflick_rt.a`).

## 1. Indexed Random-Access Stdlib IR Format (`FLKBIR02`)

Implemented in [`flick/src/builtins/bundle_index.rs`](../../flick/src/builtins/bundle_index.rs) and [`flick/src/builtins/bundle.rs`](../../flick/src/builtins/bundle.rs).

### Binary Layout

```text
[8 B  ] Magic: "FLKBIR02"
[4 B  ] Header length: u32 LE
[N B  ] CBOR IndexedHeader {
          format_version: 2,
          ir_version, compiler, std_hash, stages_by_class,
          count, names,
          edges: Vec<Vec<usize>>,              // precomputed module dependency graph
          sections: Vec<ModuleSectionMeta>,    // per-module (ir_offset/len/sha256, decl_offset/len/sha256)
          opt_summaries: Vec<ModuleOptSummary>,// per-module function arities & exported value names
          lang: Vec<LangItem>,
        }
[32 B ] Header SHA-256 = sha256("flick-builtin-ir-index-v2" || filename || header_cbor)
[...  ] Concatenated standalone per-module CBOR sections (spans normalized to FileId(0))
```

### Lazy Loading & Integrity Contract

- **Header-only open:** Opening the archive reads and verifies only the compact header (~160 KiB) and its SHA-256 without reading or decoding the multi-megabyte payload.
- **Demand-driven section decoding:** `flick-core`'s `BuiltinStore::load_one` seeks directly to `sections[idx]` via `File::seek` + `read_exact`, verifies both `ir_sha256` and `decl_sha256`, checks that every span falls within `source_text` on `FileId(0)`, and decodes only that module.
- **No accidental whole-bundle fallback:**
  - `flick/src/backends/component.rs::prefetch` warms only the index header (`builtins::warm_index`) instead of forcing `builtin_bundle_of`.
  - `flick/src/backends/request/program.rs` uses precomputed `edges` from the header and loads only reachable stdlib modules via `builtin_module_at`.
  - `flick-core/src/build/mod.rs` (`optimized`, `generic_of`, `arity_of`, `CompiledInstanceLookup`) and `flick-core/src/opt/perceus/source/list_fuse.rs` query individual modules via `builtin_module_of` rather than `builtin_modules_of`.
- **Unreached item pruning on `flick/native`:** `flick/src/backends/request/reached.rs` enables `emits_only_reached` for both `flick/js` and `flick/native` so unused stdlib definitions are pruned before CBOR serialization into the backend component.
- **Safe refusal & fallback:** Swapping `ir_version`, `compiler`, `std_hash` (std source/override/trust hash), or `stages_by_class` rejects the bundle cleanly; flipping a byte in one module's payload rejects only that section (logged in `--timings` under `rejected`) and falls back to lowering that single module from source with full source diagnostics preserved.

## 2. Target-Specific Minimal C99 Runtime Archives (`libflick_rt.a`)

Implemented in [`flick/src/builtins/runtime_archive.rs`](../../flick/src/builtins/runtime_archive.rs), [`flick/src/backends/request/resources.rs`](../../flick/src/backends/request/resources.rs), and [`backends/native/src/{runtime_assets.rs,component/{mod,steps,wasm_steps}.rs}`](../../backends/native/src/runtime_assets.rs).

- `flick prepare-builtins --seed <seed>/builtins` compiles each modular C99 runtime unit (`rc.c`, `string_utf16.c`, `array.c`, `bytes.c`, `cps_frame.c`, `effects.c`, `arena.c`, `numeric.c`, `boundary.c`, `host_posix.c` for native; freestanding zero-import units including `wasm_cabi.c` for `wasm32`) into separate `.o` members and packs them deterministically (`llvm-ar rcsD`) into `<seed>/runtime/rt-<triple>-<digest>.a`.
- Each archive is sealed via `verified::write` (`native-runtime-archive-v1`) binding `compiler`, `clang --version`, `triple`, `clang_opt`, `lto`, `debug_info`, `is_wasm`, and the SHA-256 of every embedded runtime header and `.c` source.
- When `flick/native` builds for a matching target/profile, the host attaches the verified archive as `InputKind::Resource` (`runtime-archive/<guest_key>/libflick_rt.a`). The guest recomputes `<guest_key>` from its own embedded runtime sources and checks `!<arch>\n` magic before linking `libflick_rt.a` directly (skipping all `native-rt-cc-*` / `wasm-rt-cc-*` compile steps).
- Because each runtime slice is an independent `.o` archive member, the linker pulls only referenced slices — pure scalar programs skip the archive entirely, and minimal `IO` binaries contain zero `flick_bytes_*`, `flick_array_*`, or `flick_cps_frame_*` symbols.
- Any target swap, ABI/source edit, or 1-byte corruption causes verification to refuse the archive and fall back cleanly to compiling the embedded C99 sources.

## 3. Preselected Concrete Specializations vs Demand-Driven `#1412` Templates

We evaluated whether shipping pre-compiled concrete stdlib specializations (e.g., `List.map`/`List.fold_left` on `Int`) inside the release seed pays for its distribution size vs demand-driven `#1412` `.flick-templates` pages:

- All 4 target C99 runtime archives (`x86_64` debug/release + `wasm32` debug/release) add only **537 KiB** total while cutting minimal native external tool steps by **2.9×** (`476.5 ms -> 162.9 ms`) and eliminating C99 compilation on cold seeded installs.
- By contrast, monomorphized stdlib IR specializations depend combinatorially on `(type_args, class_dictionaries, target_layout, opt_profile)` and are already cached: for Go in the project's units, for native per package in content-addressed template pages (`.flick-templates/*.cbor`). Pre-shipping concrete specializations in the global seed would grow install size across all targets for shapes most projects never reach; keeping specializations demand-driven via `#1412` while shipping the indexed stdlib IR (`FLKBIR02`) and minimal runtime archives gives the best size-to-speedup ratio.

## 4. Measured Results (2026-12-27, `linux/x64`, `target/release/flick`)

### Seed Installation Size (`flick prepare-builtins --seed <dir>/builtins`)

| Artifact | Size |
| --- | ---: |
| `builtins/*-v59-*.ir.v2.cbor` (default + by-class) | 20,818,512 B + 20,818,981 B |
| `builtins/*-v59-*.jsonl` (interfaces, default + by-class) | 3,719,508 B + 3,720,054 B |
| `builtins/*-v59-*.preflight.cbor` (default + by-class) | 807,200 B + 807,200 B |
| `runtime/rt-x86_64-unknown-linux-gnu-*.a` (`-O0` / `-O2`) | 243,442 B + 146,338 B |
| `runtime/rt-wasm32-unknown-unknown-*.a` (`-O0` / `-O2`) | 82,724 B + 64,736 B |
| `runtime/manifest.json` | 1,094 B |
| **Total seed (both checking modes + 4 runtime archives)** | **51,229,789 B (48.86 MiB)** |

### Cold Empty-Cache vs Seeded Offline Runs (3 runs each, median, `--profile release`)

| Scenario | Wall Time | Peak RSS | Decoded Stdlib IR | Output Size | Eliminated Phases |
| --- | ---: | ---: | ---: | ---: | --- |
| Minimal VM (cold empty cache) | 852.3 ms | 296,256 KiB | full check+lower | 36,746 B (`ok`) | — |
| Minimal VM (seeded `--offline`) | **87.9 ms (9.7×)** | **81,960 KiB (-72%)** | **4.49 MB / 20.82 MB (21.6%, 59 mods)** | 36,746 B (`ok`) | 935 ms check + 358 ms lower |
| Std-heavy VM (cold empty cache) | 879.6 ms | 293,472 KiB | full check+lower | 39,011 B (`70`) | — |
| Std-heavy VM (seeded `--offline`) | **265.1 ms (3.3×)** | **127,980 KiB (-56%)** | **13.27 MB / 20.82 MB (63.8%, 104 mods)** | 39,011 B (`70`) | 1085 ms check + 551 ms lower |
| Minimal Native (cold empty cache) | 3,694.8 ms | 1,201,992 KiB | full check+lower | 38,728 B (`ok`) | — |
| Minimal Native (seeded `--offline`) | **2,195.5 ms (-41%)** | **1,039,516 KiB (-14%)** | **12.06 MB / 20.82 MB (57.9%, 93 mods)** | **18,920 B (-51%)** | check + lower + 3× `native-rt-cc` (`476.5 -> 162.9 ms` tool steps) |

### Verification Drills

- **Byte-for-byte output parity:** Cold and seeded offline VM images match identically (`36,746 B` minimal, `39,011 B` std-heavy); native outputs match identically (`ok`) with 0 unused `flick_bytes_*` / `flick_array_*` / `flick_cps_frame_*` symbols linked.
- **Corruption & mismatch recovery:** Flipping 1 byte in `ir.v2.cbor` section `#76 (Fln.Fast)` and 1 byte in `rt-x86_64-*.a` logged both rejections explicitly in `--timings` (`rejected`), recovered safely from source offline, and produced an identical working binary (`stdout='ok'`).
- **Contract impact:** `flick-model` and Lean proofs are unaffected; the indexed bundle and runtime archives are pure caching/packaging layers whose outputs match clean source builds identically.
