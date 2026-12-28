# Dense Collection Loops with Proven Bounds and SIMD (`#2562`)

Flick lowers proved contiguous collection loops over `Bytes`, flat unboxed
`List`, `OwnedArray`/`Slice`, and `Local.Array` into hoisted pointer/length
loops with runtime overlap guards, LLVM loop-vectorization metadata, and
portable 128-bit SIMD byte-scan kernels on LLVM targets (`backends/native`).
Every optimization is gated by explicit proof premises (`DenseLoopProof`);
whenever any premise fails, lowering stays on the checked scalar path and
records a structured `DenseLoopSkipReason`.

## Architecture

Dense loop specialization spans two layers:

1. **Symbolic proof analyzer (`flick-backend-support/src/specialize/dense_loop.rs` and `dense_loop/{header,scan,walk,access}.rs`)**
   - Extends `#2535` (`loop_range.rs`) from scalar remainder recurrences to
     contiguous collection `while` / `ControlLoop` and `Each` loops.
   - Keys every proved buffer access and induction step by stable structural
     `ExprPath` (`Vec<PathStep>`) rather than raw AST pointers.
   - Consumes `TypedMemoryProgram::ownership_evidence` and per-operation
     `MemoryEvidence` (`StorageOp`) when present (`collect_ownership_evidence`).
   - Classifies admitted loops into `DenseLoopKind`:
     - `ByteScan(ByteScanPlan)`: early-exit byte search (`EqConst`/`EqLocal`),
       UTF-8 ASCII prefix scan (`GeConst(128)`), or JSON structural delimiter
       scan (`Or([EqConst('\"'), EqConst('\\'), LtConst(32), ...])`, up to
       `MAX_SCAN_PREDICATES = 8`).
     - `Transform`: two-buffer or in-place elementwise write loops
       (`Local.Array`, `OwnedArray`/`Slice`).
     - `IntReduction`: wrapping integer accumulations over contiguous storage.
     - `DenseIndexed`: read-only contiguous traversals.
   - Enforces a body-size cap (`MAX_DENSE_LOOP_NODES = 96`) to bound IR growth.

2. **LLVM dense-loop and SIMD codegen (`backends/native/src/codegen/dense_simd*.rs`, `collections.rs`, `storage.rs`, `expr_foreign.rs`, `target.rs`)**
   - Hoists `flick_bytes_data`/`flick_bytes_len`,
     `flick_array_data`/`flick_array_len`, and
     `flick_owned_data_ptr`/`flick_owned_len` outside the loop.
   - Eliminates per-iteration bounds checks only when `bounds_proven` holds
     (index initialized to `0`, monotonic stride `1`, bound `<= len` for every
     buffer, or verified by a single pre-loop `0 <= start <= bound <= len`
     entry guard).
   - Emits a runtime byte-range disjointness guard
     (`dst_end <= src_start || src_end <= dst_start`) before any multi-buffer
     write loop whose `AliasingProof` is `RequiresRuntimeGuard`, attaching
     LLVM `!alias.scope` / `!noalias` metadata only inside the guarded fast
     loop and branching to a reachable checked scalar fallback on overlap.
   - Emits `!llvm.loop.vectorize.enable` (`i1 true`) and
     `!llvm.loop.interleave.count` (`i32 2`) on the fast loop when vector
     codegen is enabled, letting LLVM's loop vectorizer generate SSE2/AVX2/
     NEON/SIMD128 vector loops and scalar tails without over-reading past the
     slice view.
   - Lowers proved `ByteScan` loops to portable `<16 x i8>` chunk compares +
     `bitcast <16 x i1> to i16` + `llvm.cttz.i16` (`i1 true`) followed by a
     checked scalar tail for the final `0..15` bytes. Dynamic byte needles
     (`EqLocal`) check `icmp ult i32 %needle, 256` before truncating so
     out-of-range `Int32` values (such as `-1` or `256 + b`) never false-match.
   - Stores and loads `Bool` elements as clean `i8` bytes (`0`/`1`, C99 `bool`
     layout) rather than `i1`, unlocking `<16 x i8>` / `<32 x i8>` vectorization
     without bit-packing read-modify-write hazards.
   - Adds an 8-byte SWAR ASCII prefix fast path in
     `backends/native/runtime/src/bytes.c` (`flick_bytes_decode_utf8`) before
     falling back to the byte-exact UTF-8 validator so first-error positions on
     malformed inputs remain identical.

## Proof Premises and Refusal Reasons

`DenseLoopProof` records every premise required by codegen:

| Field | Contract |
| --- | --- |
| `index_var`, `stride` | Induction `var` incremented by constant `+1` once at top-level tail of the body (`nuw nsw` only inside proved `0 <= i < bound`). |
| `base_var`, `len_expr`, `buffers` | Invariant collection handles and upper bound (`BufferLen` or `LocalVar`). |
| `elem_kind` | Unboxed contiguous element kind (`Byte`, `Bool`, `Int16`, `Int32`, `Int64`, `Float32`, `Float64`). |
| `non_aliasing` | `ReadOnly`, `StaticallyDisjoint` (from `OwnershipEvidence` / fresh disjoint local buffers), or `RequiresRuntimeGuard { pairs }`. |
| `alignment_known` | `Guaranteed { bytes }` (from `MemoryEvidence`) or `ElementOnly(elem_align)`. |
| `bounds_proven` | `true` only when `index_var` is known `0` on entry and `len_expr` matches every accessed buffer's length; otherwise requires a pre-loop entry guard. |

Whenever any premise cannot be proved, the analyzer returns an explicit
`DenseLoopSkipReason` and codegen emits the ordinary checked scalar loop:

| `DenseLoopSkipReason` | Trigger |
| --- | --- |
| `NonCanonicalCondition` | Condition is not `i < bound` (or `(i < bound) && stop_cond`). |
| `NonUnitStride` | Missing or non-`+1` step (e.g. `i = i + 2`). |
| `MutatedIndexInBody` | Index read after step or mutated inside a branch / twice. |
| `MutatedBoundOrBuffer` | Bound local or collection handle mutated inside the loop. |
| `NoDenseAccess` | Loop body accesses no contiguous `Bytes`/`List`/`OwnedArray`/`Local.Array`. |
| `BoxedOrUnsupportedElement` | Element type is boxed (`Ptr`) or non-scalar. |
| `UnprovenBounds` | Access uses a non-induction index expression or non-local base. |
| `FloatingPointReductionOrder` | Floating-point accumulator update (`acc = acc + x`) whose reassociation would violate IEEE 754 order (`docs/backends/numeric-policy.md`). |
| `TrappingOrSideEffectingOp` | Division, remainder, exponentiation, `BigInt`, allocation, or impure foreign call inside the loop body. |
| `EffectfulOrSuspending` | `Perform`, `Handle`, `Await`, `Task`, `Yield`, `Within`, or user function/closure call inside the loop body. |
| `UnsupportedEarlyExit` | Non-scan `LoopExit` or mismatched scan predicate/return shape. |
| `BodyTooLarge` | AST node count exceeds `MAX_DENSE_LOOP_NODES` (`96`). |

## Target Features and Fallback Controls

Vector target features are explicit (`TargetProfile::simd` / `SimdFeature` in
`backends/native/src/codegen/target.rs`, exposed via `--target-features` and
`--dense-simd` in `backends/native/src/component/mod.rs`):

| Target Profile | `--target-features` | Vector Width | LLVM `-mattr` (to `opt` & `llc`) | Behavior |
| --- | --- | ---: | --- | --- |
| `linux-x86_64` | `baseline` (default) / `+sse2` | 16 B | *(none)* | SSE2 loop vectorization + `<16 x i8>` byte scans |
| `linux-x86_64` | `+avx2` | 32 B | `+avx2` | AVX2 loop vectorization (`vpaddd`/`vaddpd`/`vpcmpeqb`) |
| `linux-x86_64` | `scalar` | 1 B | *(none)* | Hoisted scalar loops (`llvm.loop.vectorize.enable = false`, 0 SIMD ops) |
| `linux-aarch64` | `baseline` (default) | 16 B | *(none)* | NEON baseline loop vectorization |
| `wasm32` / `wasm32-*` | `baseline` (default) | 1 B | *(none)* | Portable MVP Wasm; **zero** SIMD128 opcodes assumed or emitted |
| `wasm32` / `wasm32-*` | `+simd128` | 16 B | `+simd128` (and `-msimd128` on runtime C) | Opt-in Wasm SIMD128 (`v128.load`/`i32x4.add`/`i8x16.eq`/`i8x16.bitmask`/`f64x2.add`) |

Unsupported target/feature combinations (such as `+simd128` on `x86_64` or
`+avx2` on `wasm32`) are rejected explicitly before IR emission. Passing
`--dense-simd=false` (`DenseSimdMode::Disabled`) disables dense loop hoisting
and SIMD lowering completely.

## Semantic and Layout Guarantees Preserved

- **Numeric policy (`docs/backends/numeric-policy.md`):** Signed `Int32`
  wrapping (`i32::MIN`, `i32::MAX`) is preserved verbatim; `add`/`sub`/`mul` on
  user values never emit `nsw`/`nuw` (only the proved `0 <= i < bound` loop
  counter increment `i + 1` carries `nuw nsw`). Division, remainder,
  exponentiation, and floating-point reductions are refused by `DenseLoopProof`,
  preserving `min / -1 = min`, divide-by-zero returning `0`, and strict
  left-to-right IEEE 754 evaluation (`((0.0 + 1e16) + 1.0) + (-1e16) == 0.0`).
- **First-error positions and checked tails:** Vector byte scans process only
  full aligned-length 16-byte chunks strictly within `bound` and hand the final
  `0..15` bytes to the checked scalar tail; malformed UTF-8 sequences report the
  exact first failing byte offset across empty, short, chunk-boundary, and
  unaligned inputs.
- **Interruptibility and effects:** Loops containing effect operations,
  handlers, async suspension, or user calls are refused (`EffectfulOrSuspending`)
  and remain on the standard lowering path.
- **Shared layout engine & ABI boundaries:** Option niches, enum tags, and small
  record layouts remain owned exclusively by `flick-backend-support/src/layout/`
  (`tests_unboxed`), and dense loop hoisting operates strictly on internal
  contiguous storage pointers (`flick_bytes_t`, `flick_array_t`,
  `flick_owned_array_t`). No private representation leaks across C FFI or WIT
  component boundaries (`tests_wasm_abi`).
- **Perceus RC balance:** Native execution tests assert
  `flick_alloc_stats().live_allocations == 0` after all runs.

## Remarks and Disassembled Opcode Evidence

Verified automatically in `backends/native/src/codegen/tests_simd.rs`
(`simd_remarks_and_native_x86_and_wasm32_opcodes_verified`) and
`backends/native/src/codegen/tests_simd_wasm.rs`
(`wasm32_simd128_and_portable_baseline_decode_and_execute_identically_in_v8`)
against LLVM 21.1.8 (`opt -passes=verify,default<O2> -pass-remarks=loop-vectorize`):

| Target & Feature | `opt` Vectorized Loops (8-kernel suite) | Disassembled / Decoded Vector Opcodes Verified |
| --- | ---: | --- |
| `x86_64` SSE2 (`baseline`) | `5` (+ 3 explicit `<16 x i8>` byte scans) | `paddd`, `pcmpeqb`, `pmovmskb`, `addpd` (`llvm-objdump -d`) |
| `x86_64` AVX2 (`+avx2`) | `5` (+ 3 explicit `<16 x i8>` byte scans) | `vpaddd`, `vpcmpeqb`, `vpmovmskb`, `vaddpd` (`llvm-objdump -d`) |
| `x86_64` Scalar (`scalar`) | `0` | `0` vectorized loops; `llvm.loop.vectorize.enable = false` |
| `wasm32` (`+simd128`) | `5` (+ 3 explicit `<16 x i8>` byte scans) | `v128.load`, `i32x4.add`, `i8x16.eq`, `i8x16.bitmask`, `f64x2.add` (`llvm-objdump -d` and `wasmparser` decode) |
| `wasm32` (`baseline`) | `0` | `0` SIMD128 opcodes in `wasmparser` decode and `llvm-objdump -d` |

Both `wasm32 +simd128` and portable `wasm32` baseline binaries are executed in
Node V8 (`wasm32_simd128_and_portable_baseline_decode_and_execute_identically_in_v8`)
and verified to produce identical results across boundary lengths (`0..=35`,
`63..=65`, `127..=129`), unaligned sub-slices, overlapping slices (scalar
fallback), non-ASCII bytes, and `Int32` wrapping limits.

## Measurements

Recorded on `2026-12-27` (`x86_64-unknown-linux-gnu`, Linux, AMD Ryzen 9
9950X3D / `znver5`, LLVM/Clang `21.1.8`) via the opt-in measurement harness
`measure_dense_simd_benchmarks` in `backends/native/src/codegen/tests_simd_bench.rs`.

### Compile Time and IR Size (8-Kernel Suite)

| Mode | Emitted LLVM IR | Emit Time | `opt -O2` Time | `llc -O2` Time | `opt` Vectorized Loops |
| --- | ---: | ---: | ---: | ---: | ---: |
| `baseline_off` (`--dense-simd=false`) | 19,214 B | 4.56 ms | 43.37 ms | 26.21 ms | 1 (`Each` flat list) |
| `hoisted_scalar` (`--target-features=scalar`) | 32,185 B | 2.68 ms | 42.74 ms | 29.91 ms | 0 |
| `dense_sse2` (`baseline`) | 36,311 B | 2.84 ms | 54.73 ms | 38.67 ms | 5 (+ 3 `<16 x i8>` scans) |
| `dense_avx2` (`+avx2`) | 36,311 B | 2.61 ms | 53.40 ms | 40.57 ms | 5 (+ 3 `<16 x i8>` scans) |

Emitting the guarded fast path plus checked scalar fallback adds `+17.1 KiB` of
IR across the 8-kernel suite (`+11.4 ms` `opt`, `+12.5 ms` `llc`).

### Input Thresholds and Throughput

#### Byte Search (`byte_find`, worst-case match at `n - 1`)

| Length `n` | Baseline (`off`) | Hoisted Scalar | Dense SSE2 | Dense AVX2 | SSE2 Speedup | AVX2 Speedup | Peak Throughput |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 B | 19.5 ns | 7.4 ns | 4.7 ns | 4.9 ns | 4.16× | 3.96× | 3.4 GB/s |
| 32 B | 46.8 ns | 10.5 ns | 5.0 ns | 4.7 ns | 9.43× | 10.00× | 6.8 GB/s |
| 64 B | 116.6 ns | 21.6 ns | 5.9 ns | 5.5 ns | 19.76× | 21.38× | 11.6 GB/s |
| 256 B | 444.5 ns | 95.8 ns | 12.9 ns | 15.8 ns | 34.54× | 28.05× | 19.8 GB/s |
| 4,096 B | 6,881.6 ns | 996.8 ns | 155.5 ns | 161.9 ns | 44.26× | 42.51× | 26.3 GB/s |
| 65,536 B | 108,726.2 ns | 15,032.8 ns | 1,856.5 ns | 1,739.8 ns | **58.57×** | **62.49×** | **37.7 GB/s** |

- **Threshold:** Inputs `< 16 B` skip the `<16 x i8>` vector loop in a single
  branch and execute the hoisted checked scalar tail directly; at `n >= 16 B`,
  SSE2/AVX2 already outperform both baseline (`4.16×`) and hoisted scalar
  (`1.57×`).

#### UTF-8 ASCII Prefix & JSON Delimiter Scans (`n = 65,536 B`)

| Kernel | Baseline (`off`) | Dense SSE2 | Dense AVX2 | SSE2 Speedup | AVX2 Speedup | Peak Throughput |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `utf8_first_non_ascii` | 108,590.2 ns | 1,202.2 ns | 1,141.9 ns | 90.33× | **95.10×** | **57.4 GB/s** |
| `json_next_delim` | 111,222.5 ns | 2,101.1 ns | 1,817.8 ns | 52.94× | **61.19×** | **36.1 GB/s** |

#### Flat `Int32` Transform (`transform_i32`: `dst[i] = src[i] * 3 + 7`) and `Float64` Transform (`transform_f64`)

| Kernel & `n` | Baseline (`off`) | Hoisted Scalar | Dense SSE2 | Dense AVX2 | SSE2 Speedup | AVX2 Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `transform_i32` (`n = 8`) | 30.0 ns | 7.8 ns | 6.9 ns | 6.4 ns | 4.36× | 4.69× |
| `transform_i32` (`n = 16`) | 61.4 ns | 9.8 ns | 7.6 ns | 6.9 ns | 8.12× | 8.91× |
| `transform_i32` (`n = 32`) | 120.2 ns | 17.9 ns | 7.3 ns | 6.6 ns | 16.48× | 18.11× |
| `transform_i32` (`n = 64`) | 229.4 ns | 23.5 ns | 8.1 ns | 8.8 ns | 28.30× | 25.93× |
| `transform_i32` (`n = 256`) | 893.6 ns | 89.7 ns | 18.5 ns | 13.2 ns | 48.39× | 67.89× |
| `transform_i32` (`n = 4,096`) | 14,267.9 ns | 986.6 ns | 232.9 ns | 137.2 ns | 61.26× | **103.99×** |
| `transform_i32` (`n = 65,536`) | 217,135.0 ns | 16,747.5 ns | 3,664.9 ns | 2,309.8 ns | 59.25× | **94.01×** |
| `transform_f64` (`n = 4,096`) | 14,701.0 ns | — | 470.6 ns | 324.4 ns | 31.24× | **45.32×** |

- **Threshold:** Even at `n = 8`, hoisting + runtime overlap guard beats
  baseline by `4.4×–4.7×`. From `n >= 32` upward, SSE2 and AVX2 widen the gap
  sharply over hoisted scalar (`2.5×–7.2×` over hoisted scalar, `16×–104×` over
  baseline).

### Flat Unboxed vs Generic Boxed Payload (`Int32`, `n = 4,096`)

| Representation | Runtime (`dst[i] = src[i] * 3 + 7`) | Live Heap Memory (`src + dst`) | Ratio |
| --- | ---: | ---: | --- |
| Flat unboxed `i32` (`FLICK_ELEM_SCALAR`, AVX2) | **142.3 ns** | **32,880 B** (2 headers + 32 KiB) | **241.8× faster** |
| Boxed `Ptr` (`FLICK_ELEM_PTR`, per-element RC boxes) | 34,394.9 ns | 327,792 B (2 arrays + 8,192 RC boxes) | **10.0× less memory** |

### Byte-per-Bool vs Packed-Bit Boolean Layout (`n = 65,536`)

| Metric | Byte-per-Bool (`i8`, shipped default) | Packed-Bit (`u64` words) | Tradeoff |
| --- | ---: | ---: | --- |
| Payload memory (`65,536` bools) | 65,536 B | **8,192 B** | Packed-bit uses `8×` less RAM |
| Bulk bitwise invert (`65,536` bools) | 928.2 ns (SSE2) / 686.8 ns (AVX2) | **59.2 ns** (64-bit word XOR) | Packed-bit is `11.6×` faster for dense bulk bit ops |
| 1,000,000 indexed random reads | **0.4 ms** | 1.1 ms | Byte-per-bool is **`2.75×` faster** on indexed access |
| Element addressability / RMW | Direct `i8` load/store, zero RMW hazard, C99 `bool` ABI | Bit-shift + mask; read-modify-write hazard on write | Byte-per-bool is safe for general `Array Bool` / `List Bool` |

**Decision:** Keep byte-per-bool (`i8` with `0`/`1` values) as the default
representation for general `Array Bool` and `List Bool` so indexed access stays
fast, writes avoid bit-level read-modify-write hazards, and C99 `bool` layout
requires no marshaling. Reserve packed-bit storage for an explicit `BitSet`
structure when bulk bit-vector throughput or `8×` density is required.

## Reproduction Commands

```bash
# Symbolic dense-loop proof & negative mutation unit tests
cargo test -p flick-backend-support dense

# LLVM remarks, x86_64 SSE2/AVX2 & wasm32+simd128 opcode inspection,
# boundary/unaligned/overlapping/UTF-8/i32-limit execution, negative mutations,
# and V8 wasm32 parity
cargo test -p flick-backend-native

# Reproducible benchmark table (compile times, thresholds, flat vs boxed, bool layouts)
cargo test -p flick-backend-native measure_dense_simd_benchmarks -- --ignored --nocapture

# Component rebuild & native / LLVM-wasm conformance suites
just update-component native && just check-component native
just conformance-native
just conformance-llvm-wasm
```
