# Implicit local regions: study corpus (#1296)

Could a program leave out an explicit `mut { … }` block in a bounded
class of programs? This corpus compares candidate insertion rules with the
explicit form, which stays the semantic reference. Today a local-state
operation outside a block or a `->{mut s}` arrow is `FLICK-E001` ("enclose
it in its `mut` block or declare `->{mut _}`").

## Files

| File | What it pins |
| - | - |
| [`inferred.fl`](inferred.fl) | The inferred forms, without blocks. Each is rejected today: `FLICK-E001` at every local operation, plus `FLICK-T004`/`FLICK-T013` for a top-level function without a signature. |
| [`elaborated.fl`](elaborated.fl) | The elaborations that a rule produces and the compiler rejects, with each block where the rule puts it. |
| [`codegen/implicit_regions.fl`](../../../../run/codegen/implicit_regions.fl) | The accepted elaborations, run on JS, Go, Flick's runtime and the model. |
| [`implicit_regions.rs`](../../../../../flick-model/tests/run/implicit_regions.rs) | The rule prototypes in the reference model. |

The model test takes each function of `implicit_regions.fl` and erases its
blocks. It checks that the model rejects the result, then inserts blocks
again under each rule. Each elaboration must check against the function's
unchanged signature or be rejected, as the table says. An accepted one must
print the program's whole `.stdout`. For six pairs it also checks that a
rule rebuilds the explicit form term for term. The prototypes read only
terms and the schemes of globals: a `let` whose right side uses local state
counts as a use, a parameter never does. That is enough for this corpus,
not for a compiler.

## Reproduce

```sh
cargo test -p flick-core --test check check_fixtures
FLICK_STD_PATH=$PWD/packages/std cargo test -p flick-model --test run implicit_regions
FLICK_STD_PATH=$PWD/packages/std target/debug/flick check tests/check/fail/regions/implicit/inferred.fl
just model
just e2e-prepare
FLICK_E2E_ONLY=implicit_regions cargo test --profile e2e -p flick --test e2e -- --ignored --exact run_cases rt::rt_cases
```

## Candidate rules

None of the rules applies to a `->{mut s}` arrow, whose region belongs to
its caller. Its allocations already join that region today. Each rule
inserts exactly the block a programmer could write, so the checker's escape
checks, discharge and error rules apply unchanged.

**R1, pure signature.** A function whose declared signature ends in a
pure arrow `->` and whose body needs local state gets one block around its
whole body.
- Region: the function body, fresh for each call.
- Signatures: unchanged; the rule needs one. A runtime arrow `->{…}`
  keeps `FLICK-E001`.
- Generalization: unchanged. A top-level function needs a signature
  (`FLICK-T004`), and an unannotated local helper stays a local arrow of
  the inserted region.
- Escapes: checked at the end of the body, as for a written block.
- Diagnostics: E001 becomes the block's own diagnostic (`FLICK-G002`,
  `FLICK-E002`, or E001 inside a callback) at a block the source does not
  show.

**R2, masking.** Each function, top-level, local or lambda, whose body uses
local state that reaches neither its parameters nor a captured `let` gets a
block around its body. This is the `letregion` of Tofte–Talpin and the
effect masking of Lucassen–Gifford.
- Region: every function boundary, innermost first, so a callback gets a
  region for each call.
- Signatures: runtime arrows are covered too, and their other services stay
  visible (`record_into`). Declared signatures are unchanged.
- Generalization: changes. An unannotated local helper that today has the
  type `Unit ->{mut s} Int` becomes `Unit -> Int`. The side condition is
  type-directed: the region must be absent from the function's type and
  from its environment.
- Escapes: as R1, at each boundary.
- Diagnostics: they land at lambda boundaries that the source does not
  mark.

**R3, smallest block.** One block around the smallest expression that
holds every use of local state in the function. A call stays whole, and a
`let` that binds a cell keeps the uses of that name in its body.
- Region: anywhere from a callback body to the whole function body,
  depending on all uses together.
- Signatures: as R2. Generalization: as R1.
- Escapes and diagnostics: as R1, at a position that moves when a use is
  added or removed elsewhere in the function.

## Comparison

✓ means the model checks the elaboration against the unchanged signature,
and the program prints the same output as the explicit forms. JS, Go and
Flick's runtime print that output for the explicit forms.

| Case | Inferred today | R1 | R2 | R3 | Explicit form |
| - | - | - | - | - | - |
| `answer`: one counter | E001 | ✓ body | ✓ body | ✓ body | `answer` |
| `bumped`: a counter in a `List.map` callback | E001 | ✗ E001 in the callback | ✓ callback | ✓ callback | `bumped`; R1: `elaborated.fl` |
| `offsets`: an outer counter and callback counters | E001 | ✗ E001 in the callback | ✓ body and callback | ✗ E001 in the callback | `offsets`; R1, R3: `elaborated.fl` |
| `record_into`: `->{}` arrow with `Ref.set` | E001 | — declines, E001 stays | ✓ body, `Ref.set` stays a step | ✓ body | `record_into` |
| `local_total`: an unannotated local helper | E001 at its calls | ✓ body, helper `->{mut s}`; built only since #2191 | ✓ helper body, helper pure | ✓ body; built only since #2191 | `local_total_masked`; the whole-body form is `local_helper_region.fl` |
| `nested`: a cell in an inner `let` block | E001 | ✓ one region | ✓ one region | ✓ one region | `nested`; `nested_explicit` (two regions) prints the same |
| `merged`: an array holds a cell | E001 | ✓ one region | ✓ one region | ✓ one region | `merged`; written-out nesting is T003 (`split`) |
| `capped`: a handled local error | E001 | ✓ | ✓ | ✓ | `capped` |
| `snapshot_reader`: a closure over a copy | E001 | ✓ | ✓ | ✓ | `snapshot_reader` |
| `make_reader`: a closure over the cell | E001 | ✗ G002, E001 | ✗ G002, E001 | ✗ G002, E001 | `elaborated.fl` |
| `capped_uncaught`: an unhandled local error | E001, E002 | ✗ E002 | ✗ E002 | ✗ E002 | `elaborated.fl` |
| `peek`: `Ref.get` in a pure function | E001 | ✗ E001 at `Ref.get` | ✗ the same | ✗ the same | `elaborated.fl` |
| `fresh_top`: top level, no signature | T004, T013 | — | — | — | needs a signature |

### Public types, results and captures

- Public types: no rule changes a declared signature, and every top-level
  function has one. Every ✓ checks against the declared signature. Only R2
  changes a type, that of a local helper, which is not visible outside.
- Observable results: a block does nothing at run time. The model's step
  for `Storage::Block` applies the thunk
  (`flick-model/src/eval/continuations.rs`), and every cell is allocated
  by its own call. A rule's placement therefore changes which programs are
  accepted and which diagnostics they get, never what an accepted program
  prints. Every ✓ prints the same twelve lines, and `nested` prints the
  same as `nested_explicit`.
- Escaping captures: the inserted block gets the same escape check as a
  written one. A closure over the cell is G002 under every rule, and a
  closure over a copy passes.

### Counterexamples

- Nested regions: no rule infers nesting. Connected uses share one region,
  which accepts `merged`, while the nesting written out (`split`) is T003.
  Only R2 gives a callback a region of its own, and only at a lambda. A
  second region anywhere else needs `mut name { … }`.
- Returned closures: `make_reader` is rejected under every rule. The
  diagnostic changes from E001 to G002 at the closure, and an E001 remains
  inside it, whose pure arrow reads the cell.
- Runtime `Ref`: no rule makes a `Ref` local. `peek` keeps E001 at
  `Ref.get`. In a runtime arrow (`record_into`), R2 and R3 discharge only
  `mut s`, and `Ref.set` stays a step of `->{}`.
- Ambiguous cases, with an explicit outcome for each: a `->{mut s}` arrow
  never gets a block (its caller's region). A runtime arrow gets one under
  R2 and R3, never under R1. An unannotated local helper is a local arrow
  under R1 and R3 and pure under R2. A top-level function without a
  signature stays T004.
- Impure cases: an unhandled local error in a pure function is E002 under
  every rule (`capped_uncaught`). Today's message for the inferred form
  already says "which its `mut` block needs", although no block is written.

## Findings

1. R1 is conservative: it only accepts programs that are rejected today,
   with unchanged types and output. It covers the plain cases but not a
   callback of a pure function (`bumped`, `offsets`). There an explicit
   block in the lambda stays necessary, so the language would accept some
   blocks implicitly and require others.
2. R2 accepts the most, but it is not conservative: it changes the
   inferred type of local helpers that are accepted today. Its side
   condition needs the types of parameters and captures, and the regions it
   adds at lambdas are invisible.
3. R3 moves its region with its uses. In `offsets`, adding one use of an
   outer counter moves the region from the callback to the body and turns
   an accepted callback into E001.
4. Under every rule, a rejected program is reported against a block that
   the source does not contain.
5. A bug that predated this study (#2191), since fixed: an unannotated
   local helper inferred as a local arrow inside a block passed
   `flick check` but reached the IR as `RegionParam { region: "_" }`, which
   every backend (`FLICK-P013`) and the model rejected. The helper now
   binds the region its scheme quantifies, and each call supplies the
   caller's. The whole-body form of `local_total` is
   [`local_helper_region.fl`](../../../../run/codegen/local_helper_region.fl),
   and its neighbours are in
   [`local_helpers.fl`](../../../../run/codegen/local_helpers.fl); both build
   and run on the model. The model prototype checks R1 and R3 on
   `local_total_masked`, whose erased term has no such parameter.

## Recommendation

**Defer** automatic insertion: the explicit `mut` block stays the only form.
Do not pursue R2 or R3. R1 is the only candidate worth revisiting, because
the evidence shows it preserves types and results and only accepts
programs that are rejected today. It saves one `mut { … }` per function,
does not cover callbacks, and moves diagnostics to an unwritten block. A
safe fix on `FLICK-E001` that inserts R1's block would give the same
convenience without changing the language. Revisit R1 only if that fix
proves insufficient. Its form for local helpers builds since #2191.

## Decision

**Deferred.** The explicit `mut` block stays the only form, and R2 and R3
are dropped. R1 returns only together with a safe fix on `FLICK-E001` that
writes its block into the source (#2197). The decision is recorded in
[implementation decisions](../../../../../docs/src/content/docs/contributing/implementation-decisions.md).
