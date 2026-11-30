# Large ADT compilation

Large constructor matches have two independent compilation costs: source
usefulness/exhaustiveness checking and backend decision-graph construction.
`deriving Show` generates a constructor match directly in IR, so it exercises
the latter without checking that generated match as source.

The motivating [Rust Debug article](https://yoyo-code.com/derive-debug-compile-time-improvements/)
has an [upstream reproducer](https://github.com/rust-lang/rust/issues/133945)
for large fieldless enums. Rust's [concatenated-name implementation](https://github.com/rust-lang/rust/pull/155452)
also demonstrates that reducing generated matching and formatting work is a
separate optimization from changing a match-checking algorithm.
The article page was unavailable during this investigation; the Rust mechanism
was checked against those upstream sources and local compiler output.

## Measurement

Measurements on 2026-11-30 used an Apple M4 Max, macOS arm64, Rust 1.100.1
(`20ddd0171`, LLVM 23.1.5), and the repository's `e2e` profile. The baseline
source revision was `9c6802de7`.

The [scaling harness](../../flick-core/tests/scaling.rs) generates the same
tagged ADT with one `Int` field per constructor in three forms: declaration
only, an explicit exhaustive match,
and `deriving Show`. Both dispatching forms render the constructor name and
payload. A one-constructor input measures fixed stage work. Checking uses a
pure module; project compilation and emission additionally include a reachable
`main`. Each reported stage takes the minimum process CPU time of five
interleaved rounds. Builtin initialization is warmed; Cargo build time is
excluded. Native JS and Go emission are measured separately from checking.

Run the measurements without concurrent builds or tests:

```sh
cargo test --profile e2e -p flick-core --test scaling adt::measure_large_adts -- --ignored --exact --nocapture
cargo test --profile e2e -p flick-backend-support --lib decision::tests::measure_large_tagged_matches -- --ignored --exact --nocapture
```

The second command measures decision-graph construction alone, using minimum
wall time over five interleaved rounds. It covers both nullary constructors
and constructors with a bound field, through 4096 alternatives.

### Before and after

Times are milliseconds; these are measurements, not performance budgets.

| Operation | 256 constructors, before → after | 1024 constructors, before → after |
| --- | ---: | ---: |
| Declaration: check | 1.524 → 1.513 | 7.234 → 6.932 |
| Explicit match: check | 13.657 → 8.679 | 116.431 → 38.341 |
| Explicit match: check and lower | 16.132 → 10.609 | 124.092 → 47.284 |
| Explicit match: Go emission | 3.002 → 2.324 | 21.357 → 6.408 |
| Derived Show: check | 2.727 → 2.564 | 11.594 → 10.624 |
| Derived Show: JS emission | 5.369 → 4.953 | 13.316 → 13.076 |
| Derived Show: Go emission | 3.675 → 3.026 | 23.563 → 9.234 |

At 1024 constructors, explicit matching checks 3.0 times faster and derived
`Show` emits Go 2.6 times faster. The declaration-only and JS controls show
that this is not a uniform speed change across all stages.

The isolated decision builder makes the source of the Go improvement clearer:

| Constructors | Nullary, before → after | Bound field, before → after |
| --- | ---: | ---: |
| 1024 | 14.067 → 0.493 ms | 15.791 → 0.511 ms |
| 4096 | 218.073 → 1.763 ms | 233.661 → 1.630 ms |

The source-checking regression test also failed before the optimization:
512 to 2048 constructors took 37.017 to 379.362 ms, a 10.2-fold increase for
four times the input. Warm CLI sampling attributed about 57% of its samples
to usefulness/exhaustiveness, including repeated matrix cloning and scans.
Cold builtin initialization was measured separately and is not part of that
percentage.

## Implementation and guarantees

The checker ([exhaust.rs](../../flick-core/src/types/exhaust.rs) and
[matrix.rs](../../flick-core/src/types/exhaust/matrix.rs)) indexes named
constructor rows using borrowed constructor keys.
It selects only matching rows and wildcard rows before a source arm, retaining
their original order. Wildcard specialization uses the same index. Matrices
without head or-patterns are borrowed instead of expanded and cloned. Other
pattern kinds retain the general usefulness algorithm.

The shared [decision graph](../../flick-backend-support/src/decision.rs)
groups disjoint tagged-constructor rows in
first-occurrence order. Field places are interned by parent place and full
constructor identity; empty-binding leaves are merged by arm identity.
Mixed tests and wildcard columns retain the general algorithm. The JS
emitter's existing 16-arm cutoff is unchanged.

The JS, Go and Lua `backends/*/package/` components and their content pins are
rebuilt so the CLI uses the same algorithm as the native compiler tests.

These changes preserve first-match priority, guard evaluation, pattern
bindings, GADT refinements, missing-pattern order and safe fixes. They do not
change language semantics or the reference-model/Lean contract. The checker
index uses sorting and binary search; it removes quadratic scans for the
measured case without promising linear complexity for arbitrary patterns.

## Rust Debug

The same toolchain was tested with `Debug` actually called through a public
function. Each comparison used a fresh `rustc --crate-type=lib --emit=obj
-Copt-level=0 -Cdebuginfo=line-tables-only` process, one warmup and three
interleaved measured rounds; the table reports median wall time. A temporary
implementation used concatenated names and offsets with a non-generic
formatting helper.

| Enum | Standard derive | Packed names |
| --- | ---: | ---: |
| Actual `SyntaxKind`, 276 variants | 60.893 ms | 58.596 ms |
| Synthetic, 1024 variants | 72.932 ms | 51.518 ms |
| Synthetic, 4096 variants | 230.856 ms | 69.799 ms |

The upstream class of cost remains observable on large synthetic Rust enums.
The roughly 2 ms difference for `SyntaxKind` does not justify maintaining a
custom formatter in Flick. Its standard derive is retained. These measurements
do not establish the cost of every field-bearing Rust enum.

## Verification

- `just check` passed, including formatting, workspace Clippy, isolated
  capability checks, Rust tests and feature tests.
- Exhaustiveness: 10 focused tests passed, including guards, partial payloads,
  or-patterns, missing fixes and GADT correlations. All 120 backend-support
  unit tests passed, including the sequential matching oracle.
- The new 2048-constructor checking and 4096-constructor Go-emission growth
  tests passed. The Go test uses raw times at larger inputs to avoid magnifying
  fixed-cost noise by subtraction.
- `cargo test -p flick-model -- --include-ignored` passed.
- `just language` passed 674 cases on each of JS, Go and Flick's runtime.
- The `run_cases` e2e harness passed `codegen/match_graph`, `gadt_derive`,
  `derive_default` and `error_match` on JS, TypeScript and Go in both profiles.
- An additional 12 CLI build/run checks passed for 1024-constructor matches,
  payload-bearing derived `Show`, and nullary derived `Show`: JS/Go,
  debug/release, with independent expected output for the first, middle and
  last constructors.
- `pnpm -C docs test` passed all 244 tests after refreshing the generated
  playground bindings. Both rebuilt backend component pins verified.
- `just wasm` passed: compiler 5,003,771 bytes against 5,055,000; VM gzip
  1,840,214 bytes against 2,000,000. `just bundle-size` and `just ratchet` passed
  without changing budgets.

The formal contract is unchanged, so no Lean theorem or reference-model
implementation was changed and the Lean build was not rerun.

## Validation limits

`long_operator_chains_check_on_a_test_stack` and
`long_operator_chains_in_functions_check_on_a_test_stack` overflow their
explicit 2 MiB stacks on both the saved baseline and the modified `e2e` test
binaries. These operator-chain tests are independent of the ADT probes.
Their stack limits and source remain unchanged. Other tests can be assessed
with `--skip long_operator_chains`; that does not turn the complete scaling
suite into a passing check.

The existing `record_of_200_fields_checks_in_linear_time` also fails in these
`e2e` binaries: four times the fields costs 10.7 times as much on the baseline
and 10.9 times as much with the ADT changes. Its threshold is unchanged. The
regular debug-profile package test run passes this test.
