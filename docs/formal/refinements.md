# Invariants: proof-required construction and facts of paths

Status: **contract** (RFC #595, #594), implemented for §1–§9; §10 is **proposed** (`#2758`). §1–§6 and §8–§9 hold in the checker, and the logic of §4–§5, §8 and §9 is proved in Lean (`Formal/Refine.lean`, `Formal/Refine/Numbers.lean`, `Formal/Refine/Bounds.lean`, `Formal/Refine/Order.lean`). This page fixes what the checker accepts for `T.prove`, what a plugin's invariant must be, and what the guarantee does not cover. Each rule lists where it is checked.

References as in [`core.md`](core.md). Checker paths are relative to `flick-core/src/types/`.

## 0. Scope

| Form | Meaning | Section |
| - | - | - |
| `@invariant$of check value prove` | a block's `unboxed` type whose values its check holds for | §1 |
| `T.prove e` | `e` as a `T`, where the facts of its path prove `T.check e` | §2 |
| a fact | a Boolean expression the path ran, with the result it gave | §3 |
| the logic | what facts establish of the check | §4, §5 |
| `get i xs` | the element at `i`, where the facts of its path prove `i` is within `xs` | §8 |
| loop-bound reads | `get` inside structured loops over signed 32-bit `Int` and immutable lists (**proposed**, `#2758`) | §10 |

Out of scope for v1 (§1–§9):
- facts across a join (extended in §10, proposed);
- facts of loop and `match` conditions (structured loops extended in §10, proposed);
- arithmetic, string order and `BigInt` facts (overflow-safe signed 32-bit `Int` relations extended in §10, proposed);
- first-class proof-carrying functions;
- invariants of parameterized types or of non-scalar bases.

## 1. Invariants

A plugin declares the invariant of a type of its own block with `Decl::Invariant { check, value, prove, decl }`. It renders as `@invariant$of check value prove` before the type. Only generated code spells `$`, so no source writes the attribute. `refined type` gives every type it declares one.

**What the compiler checks, rejecting a broken contract.**

| Requirement | Error | Checked by |
| - | - | - |
| the attribute, the type and the `let`s of `T$check` and `T$value` are the code of one block | `FLICK-P036` | `plugin/expansion/private.rs` (`foreign_invariants`) |
| the type is `unboxed`, of one constructor whose name has `$`, with one field `Base` | `FLICK-P049` | `proofs/contract.rs` |
| `let T$value (C v) = v` exactly | `FLICK-P049` | `proofs/contract.rs` |
| no value `T$prove` exists | `FLICK-P049` | `proofs/contract.rs` |
| `T$check : Base -> Bool`, a pure arrow | `FLICK-P049` | `proofs/contract.rs` |

A broken contract gives nothing: there is no `T.prove`, and the constructor is as it was.

**Active contracts.** A contract is **active** when `T` has no parameters and `Base` is `Int`, `Float`, `String` or `Bool`. Only an active contract binds its constructor and gives `T.prove`. For an inactive one, `T.prove` is `FLICK-T077`.

**(C-Intro) the constructor discipline.** Every use of the constructor `C` of an active contract in an expression is the head of an application `C e`. Each such application is an obligation: the facts of its path prove that `T$check e` gives `true` (§4).

- A use that is not an application is `FLICK-T079`. This covers naming it alone, passing it, keeping it in a value, or applying it through a pipe.
- An obligation that is not proved is `FLICK-T077`. One whose opposite is proved is `FLICK-T078`.
- The discipline holds for the owning plugin's code too. `T.parse value = if T.check value then Ok (C value) else …` meets it through the fact `T$check value`.
- Patterns are not restricted.

Checked by: `proofs/mod.rs` (`note_construction`, `discharge_proofs`), `project/load/plugins_tests/invariants.rs`, `flick/tests/wasm/invariant.rs`.

**Invariant.** Within the trust boundary of §7, every value of `T` was made by an application of `C` whose obligation was proved. So `T$check (T$value t)` gives `true` for every `t : T`.

## 2. `T.prove`

```text
(T-Prove)  Γ; Φ ⊢ e : Base    Φ ⊩ T$check ⟦e⟧ = true
           ──────────────────────────────────────────
           Γ; Φ ⊢ T.prove e : T     ⇝  C e
```

`Φ` is the facts of the path (§3), and `⟦e⟧` is the value of `e` (§3).

- `T.prove` resolves through the companion lookup of `qualified.rs`: it is a member of a type with an active contract. A module named `T` still wins, as for any companion, and an ordinary `prove` is ordinary.
- The name records the constructor `C` in `Typing.names`. There is no `let T$prove` and no rewrite of the source.
- Lowering emits the existing `Con` of `C`, which is `Rep::Unboxed`: the identity on JS and Go.
- `e` runs once. The check does not run, and no `Result` is built.
- `T.prove` is subject to (C-Intro): applied to its argument, or `FLICK-T079`.

Checked by: `tests/check/pass/schema/prove.fl`, `tests/check/fail/schema/prove.fl`, the model's `accepted.rs` (it sees `C e`).

## 3. Values and facts

**Values.** A fact is about one of these:
- an immutable local, by the place its binder is written. A shadowing binder is another value; a `let mut` variable is no value.
- `S.value e` of a type `S` with an active contract. `e` is a value, or the one evaluation of `e` where it is no value.
- `let y = x` binds `y` to the value of `x`.
- `length xs` of a collection of §8, where `xs` is a value. `let n = length xs` binds `n` to it.

**Facts.** A fact `(φ, b)` says the Boolean expression `φ` ran to `b`. Facts come from:

| Where | Fact |
| - | - |
| the `then` branch of `if c` | `(c, true)` |
| the `else` branch of `if c` | `(c, false)` |
| the right operand of `a && b` | `(a, true)` |
| the right operand of `a \|\| b` | `(a, false)` |
| any place, for each `S.value v` it names | `(S$check (S.value v), true)`, from the invariant |

- A fact lasts as long as its branch. After the join, v1 keeps none.
- The body of a `fun`, a function `let`, a `task`, a lazy sequence or a handler arm starts with no facts (`mutation.rs`, `enter_apart`).
- Obligations are decided once the module is solved (`run_in`, `discharge_proofs`). A comparison is then known to be primitive, and a call is known to take no dictionary.

## 4. The logic

**Formulas.** A formula is `true | false | atom | not φ | φ && ψ | φ || ψ`, in the order the program runs it; anything else is **opaque**.

**Atoms.**
- `f v`, where `f` is a pure top-level function (`a -> b`, not `a ->{…} b`), keyed by its module and name, and the call takes no dictionary.
- `v`, a `Bool` value.
- `v op c` with `op` one of `<`, `<=`, `>`, `>=` and `c` a finite literal, where the comparison settled to the primitive one of `Int` or `Float` (§5). A literal on the left is flipped: `0 < n` is `n > 0`.
- `v < v'` of two values, where the comparison settled to the primitive one of `Int`. The other three comparisons are this atom, turned round or negated.
- `v == c` with a literal `c`, an exact atom (`!=` is its negation).
- An atom of constants alone, `8080 > 0`, gives its result by itself, as the program compares.

**Knowledge.** `K = Φ*` is what the facts establish (`proofs/logic.rs`, `Knowledge::of`):
- `(φ && ψ, true)` gives both, true. `(φ || ψ, false)` gives both, false.
- `(φ && ψ, false)` gives `(ψ, false)` once `φ` is known true. It gives `(φ, false)` once `ψ` is known true, since a pure atom gives one result wherever it runs.
- `(φ || ψ, true)` is the dual.
- An atom that is a call of an active contract's check unfolds to the check's summary, with the same result. The summary is the body of a `fun n -> φ`, or `g v` for a check that names a function `g`.
- Learning is bounded by a fixed number of steps. Past it nothing more is learned, so a proof that needed more is unknown.

**Results.** `holds_K(φ)`, from `Knowledge::holds`:

```text
holds(c)      = c
holds(a)      = K(a)                                   -- unknown when K has none
holds(not φ)  = ¬ holds(φ)
holds(φ && ψ) = false if holds(φ) = false;  holds(ψ) if holds(φ) = true;  unknown otherwise
holds(φ || ψ) = true  if holds(φ) = true;   holds(ψ) if holds(φ) = false; unknown otherwise
```

**Definedness.** An atom may be a call that never returns, so `holds` decides a part only after the parts before it, which run first.
- `true || f x` is proved.
- `f x || true` and `f x || not (f x)` are not, for an `f x` nothing observed.
- An invariant `p x || q x` does not prove `q x || p x`.

**Outcomes.** An obligation `T$check v` is:

| Outcome | When | Diagnostic |
| - | - | - |
| **Proven** | `holds(T$check v) = true`, or `holds(summary(v)) = true` | accepted |
| **Refuted** | one of them is `false` | `FLICK-T078` |
| **Unknown** | otherwise | `FLICK-T077`, naming the first part that is not proved, in the order it runs |

Unknown is no claim that the value is invalid. Both diagnostics point to `T.parse`, which checks the value when the program runs.

Checked by: `proofs/logic.rs` unit tests, `proofs/props.rs` (random formulas, facts and worlds against an evaluator of its own), `tests/check/{pass,fail}/schema/prove.fl`.

Lean: `Formal/Refine.lean`. `eval` is the three-valued evaluation, `holds` and `assume` are generic in a `Theory` of atoms, and `learn` runs rounds of facts with any budget. `sound`: in a world where every fact ran to its result, a formula `holds` decides gives that result. `unobserved_or_true` and `or_true_decides_neither` pin definedness. No `sorry`, no new axioms (`Formal/Axioms.lean`).

## 5. Numeric atoms

Comparisons `<`, `<=`, `>`, `>=` of a value with a finite literal, on primitive `Int` or `Float` (`proofs/interval.rs`):

- **Float.** The domain of a value is `{NaN?} ∪ [lo, hi]`, each end strict or not, and ±0 compare equal.
  - `x > c` true removes NaN and raises `lo`.
  - `x > c` false lowers `hi` only, so `not (x <= 0)` does not prove `x > 0`.
- **Int.** The domain is an i32 interval.
- **No arithmetic.** `x + 1` is opaque, so wrapping cannot make a proof.
- **Equality.** `==` and `!=` with a literal are exact atoms, never a substitution.
- **Not primitive.** A comparison that settled to `Ord` (`typing.generic_ordered`) is opaque. `settle.rs` notes each primitive one (`note_compared`).
- **Unbounded.** A value nothing compared has the full interval of its type: an `Int` is within i32 and never NaN.

Checked by: `proofs/interval.rs` unit tests, `proofs/props.rs` (NaN, infinities, signed zeros, the bounds of i32), `tests/check/{pass,fail}/schema/prove_numbers.fl`, `plugins_tests/refined.rs` (the lowered `as_port` applies `Port$Make` and never names `Port$check`), `tests/run/schema/prove.fl` on the model, JS, Go and Flick's runtime.

Lean (`Formal/Refine/Numbers.lean`): `Num` is a total preorder with a point NaN that every ordered comparison finds false, the model of binary64 comparisons and of `Int`'s. `Num.learn_sound` and `Num.decide_sound` are the laws of the interval. `numbers_sound`: atoms with their results together with the intervals are a sound `Theory`, so `sound` holds of the checker's knowledge. `intNum` and `Interval.int_side`: an `Int`'s open end moved to the closed one next to it holds of the same integers.

## 6. Modules

An exported type with an active contract publishes it in `.iface`:
- the type;
- the constructor;
- the companions;
- the base;
- the summary, with atoms as canonical entities.

It also passes on the contracts it learned, as instances travel, so a re-export carries them (`Interface.invariants`, since `iface-version` 28; the companions a re-export needs since 29). The fingerprint covers the contract, so a changed check invalidates its dependents.

An importer (`proofs/exported.rs`) validates each contract against the exports it sees: the type is opaque, the constructor has `$`, `check : Base -> Bool` and `value : T -> Base` with a scalar base. One that does not match gives nothing. An interface that lost declarations (`incomplete`) gives none, and a module with errors publishes none of its own. `T.prove` of an imported type records the hidden unboxed constructor; a module alias or a re-export names the same canonical entity.

Checked by: `plugins_tests/invariants.rs` (imports, aliases, a re-export alone and two deep, a second check from the kept interfaces, an edit of the check alone that breaks exactly the proofs that needed it, a module with an unrelated error, whose types give their importers no `prove`, and a re-exporter with one, which still passes on what it learned), `proofs/exported.rs` (a check reads back as written, a malformed one is opaque), `tests/run/schema/prove_imported.fl` on JS, Go, the model and Flick's runtime.

## 7. Trust boundary

The invariant of §1 holds for values made by `C`'s applications, which are `T.parse`, `T.prove` and any other the discipline checked.
- A `foreign` function returning `T` is trusted, as `foreign` contracts are, and so are the `unsafe` APIs such as `Schema.unsafe_unboxed`; either can break the invariant.
- Wire codecs and `deriving Schema` go through `T.parse` (`Schema.unsafe_refined`).
- A pure atom is assumed deterministic. A `foreign pure` function that is not deterministic breaks the assumption, as it breaks purity.
- Lean proves the logic of §4–§5; it does not prove the Rust checker or the runtimes' IEEE arithmetic, and the model sees `T.prove e` as `C e`.

## 8. Reads that are proven

```text
(Read)  Γ; Φ ⊢ i : Int    Γ; Φ ⊢ xs : C a    Φ ⊩ ⟦i⟧ >= 0 = true    Φ ⊩ ⟦i⟧ < length ⟦xs⟧ = true
        ──────────────────────────────────────────────────────────────────────────────────────
        Γ; Φ ⊢ get i xs : a
```

```text
(Key)   Γ; Φ ⊢ k : κ    Γ; Φ ⊢ m : HashMap Canonical κ a    Φ ⊩ has ⟦k⟧ ⟦m⟧ = true
        ──────────────────────────────────────────────────────────────────────────
        Γ; Φ ⊢ HashMap.get k m : a
```

| Operation | Length |
| - | - |
| `List.get` | `List.length` |
| `Bytes.get` | `Bytes.length` |
| `Chunk.get` | `Chunk.size` |
| `Buffer.get` | `Buffer.length`, the visible part; a capacity is no length |

- The operations and the lengths are lang items (`proofs/bounds.rs`, `OPERATIONS`). A module that names no `get` and has no active contract gathers no facts.
- `HashMap.has k m` is an atom of a key and a map, each a value or, for the key, a literal. It is about that map: an update makes another value, and the facts of the first stay with it.
- The witness of the map must be `EqHash.Canonical` once the module is solved. `has` and `get` (`lookup`) ask the same pure functions about the same key and map, so any witness that returns would do; the rule is narrower because `EqHash.with` takes functions nothing checks to agree or to return. Admitting one needs evidence that its two functions are total. An instance of `Hash` whose values collide is no problem: `Eq` tells the keys apart in both operations.
- Every use is the head of an application to both arguments, or `FLICK-T142`. Naming the operation, passing it, piping into it, a hole and an application to the index alone are not.
- An obligation that is not proved is `FLICK-T142`. It names each inequality that is missing. There is no separate outcome for one that is refuted.
- The length of a list is that of the list it was made from by the operations of §9.
- `length xs >= 0` holds of every collection a fact or an obligation names. `is_empty xs` of the module that counts unfolds to `length xs < 1`.
- `a < b` is decided by the result it gave, or by the intervals of `a` and `b` where they are apart. It is not transitive: `i < j` and `j < n` do not prove `i < n`.
- No arithmetic is read (§5). `i + 1` is no value, so it is `FLICK-T142` however `i` is bounded. `let j = i + 1` makes the wrapped sum a value, and a comparison of `j` is about what is read.
- The facts end where §3 says they do. The length bound to a name outside a closure stays the length of that collection inside it; a guard outside the closure tells nothing there.
- A budget that ran out proves nothing: a condition of more than 64 parts is opaque past them, and learning stops at its number of steps.

**Proof-adaptive tight indexing (`xs[i]`, `m[k]`).** When tight indexing targets one of the five concrete proof-capable built-in collections (`List`, `Bytes`, `Chunk`, `Buffer`, `HashMap`) via its built-in `Index` instance (`proofs/adaptive.rs`, `proofs/adaptive_context.rs`), the read's result type adapts at the end of its enclosing scope:
- If the surrounding context demands `Option v` (for example `xs[i] orelse d`, `match xs[i] with | Some …`, `xs[i]?`, `xs[i].?field`, or an `Option`-typed return/branch), the read resolves to `Option v` via `Index` (`at`/`lookup`) even when a proof holds.
- Otherwise, if the path or enclosing loop invariant proves the read, it resolves to `v` and lowers directly to the proven `get` operation (`IndexWorker::Proven`). For `List` with an immutable local container, this exposes `List.Core.get i xs` directly to `opt/bounds.rs`.
- If no proof holds and the context accepts `Option v`, it falls back cleanly to `Option v`. If the context requires `v` directly (for example `xs[i] + 1`, `users[i].name`, `matrix[i][j]`, or `let value = values[middle]` compared with `Int`) without a proof, it reports `FLICK-T142`.
- Polymorphic indexing (`Index c k r v => c -> k ->{r} Option v`) and other collections always return `Option v`.

**When the program runs.** The key is looked up twice, by `has` and by `get`; the keys are evaluated as written. `get i xs` is `at i xs` with its `None` branch never reached. The check of the bounds stays; a run that a broken proof let through does not return, so it gives no wrong element.

Checked by: `tests/check/{pass,fail}/types/{index,map}_proven*.fl`, `proofs/props.rs` (random `x < y` of two integers beside the other atoms), `tests/run/stdlib/{index,map}_proven.fl` on the model, JS, Go, the VM and Flick's runtime, and `HashRing`, whose lookup reads through it.

Lean (`Formal/Refine/Bounds.lean`): `Num.before_sound` is the law of two intervals, `ordered_sound` makes atoms, intervals and orders a sound `Theory`, and `proven_read` concludes that a list has an element at an index both atoms hold of. `proven_member` is the same of a key.

The model types and runs `get` as the function it is; it does not decide the obligation.

**In a release build.** The guard and the read check the same bounds. The optimizer (`opt/bounds.rs`) makes one checked read of them:

```
if i >= 0 && i < length xs then A[get i xs] else B
  ⇒ match at i xs with | Some x -> A[x] | _ -> B
```

It does so where `i` and `xs` are immutable locals and the guard is these two comparisons alone; the length may have a name. No unchecked read is made, so a wrong rewrite could give a wrong branch, not a read outside the list.

A build with optimizer telemetry reports each function changed, before and after. `flick_model::opt_evidence` replays the change from these two alone, also in another process. It needs all of this:

| Condition | Why |
| - | - |
| the guard proves `0 <= i < length xs`, by a certificate that `logic::omega::check` accepts | `A` runs only where `Some` is given |
| `0 <= i < length xs` proves the guard, the same way | `B` runs only where it ran before |
| both are of the `i` and `xs` that are read, each bound once in the function; a named length is looked up there | a guard says nothing of another value |
| no arithmetic in the guard | an `Int` wraps, an integer of the proof does not |
| `get` in the library is the match on `at` | the element is the one that was read |
| `x` is no name of the function, `A` with its reads replaced is the first arm, `B` the second | nothing else changed |

The verdict is `Unchanged`, `Verified`, `Rejected` with the reason, or `Unsupported` for a change of another kind. A test verifies what the optimizer reports and breaks one condition at a time.

What is covered: `proven_read` in Lean is the first row for the list of the core. The other direction and the rewrite itself have no theorem: they rest on this check and on `tests/run/codegen/guarded_read.fl`, which runs on the model, JS, Go, the VM and Flick's runtime. The check trusts that the function before is well scoped, and says nothing of the passes after it or of a backend.

Evidence for other rewrites would need more than this one has:

- several folds of one list in one loop: that they read the same list, and that running their functions in turn shows nothing, so each is pure and none fails or diverges before another one would;
- reuse of a cell in place: that no other reference is alive at the write, so the owners of the cell and every use after the write;
- a rewrite of a `lazy`: which fiber makes it, that it does not escape, and what its first `await` ran or failed with;
- a specialization: the types and dictionaries it was made for, and that each call site gives exactly these;
- a chain of rewrites: the function between each two of them, since a verdict is of one step.

## 9. Facts of lists that operations keep

What each operation of `List` keeps of the list it is given. A dash is a fact the operation ends; "≤" is a bound that holds and that nothing reads.

| Operation | Length | Non-empty | Order | Distinct elements |
| - | - | - | - | - |
| `map f` | kept | kept | — | — |
| `filter p` | ≤ | — | kept | kept |
| `take n` | ≤ | — | kept | kept |
| `reverse` | kept | kept | the other direction | kept |
| `sort`, by a dictionary `d` | kept | kept | in the order of `d` | kept |
| `dedupe`, by a dictionary `d` | ≤ | kept | kept | made, under the equality of `d` |
| any other function | — | — | — | — |

Two consumers read the table. Each reads less than it says, and none reads the last column.

**Length, in the checker** (`proofs/lengths.rs`). `let ys = e`, `length e` and `get i e` take the length of `e` for that of `xs` where `e` is `map`, `reverse` and `sort` of the built-in `List` applied to `xs`, in any number, by application or by `|>`. The operations are resolved bindings: a function of the program ends the relation whatever its body is, so an edit of the body never makes a checked read unproven, and never proves one.

**Order, in the optimizer** (`flick-backend-support/src/opt/resort.rs`). `sort e` is `e` where both that sort and the one `e` ends in are of the built-in `Ord Int`, and only `filter` and `take` are between them. Of an `if` or a `match`, every branch must be in order. The rule runs once, before fusion, on the expression as written:

- It keeps the inner sort, the calls of `p`, their order, and their divergence: `e` is evaluated exactly as before. The dropped sort compares integers, which cannot fail or diverge.
- Equal elements are the same value, so no order of ties is lost. A sort by a key, by `sort_by`, by another dictionary or by a dictionary the caller gives stays: two rows may tie and differ, and a comparator of the program may be no order.
- `Ord Float` is left alone: its order is total too, with NaN last, but `0.0` and `-0.0` tie and differ.
- A `map` ends the order, also a growing one: `x + 1` wraps (`wrapping_reorders`).

Checked by: `tests/check/{pass,fail}/types/length_{kept,lost_fail}.fl`, `flick-core/src/opt/resort_tests.rs` (how many sorts a release build keeps), `tests/run/stdlib/sort_once.fl` on every target, with rows of one key against their order written by hand.

Lean (`Formal/Refine/Order.lean`): `repeated_sort` is the rule of the optimizer, for `Int` as unbounded integers in one order; `kept_length` and `Sorts.length` are the column the checker reads; `filter_shortens`, `wrapping_reorders` and `map_repeats` are examples of what is not kept. That `List.sort` sorts, and that the emitted code is what the rule says, are not proved.

## 10. Proven reads in loops (`#2758–#2763`)

Status: **implemented** (`#2758–#2763`; tests and docs follow-ups in `#2764–#2765`).

### Baseline and target

In `docs/src/playground/examples/binary-search.fl`, the baseline handled `None` in two places: an empty interval (`if low >= high then break None`, an ordinary search miss) and the `None` arm of `match List.at middle values` (which would only run if the search interval invariant broke). Writing `values[middle]?` instead propagates a miss and can mask a broken invariant. Adding an explicit guard `if middle >= 0 && middle < List.length values` around `List.get middle values` also passes (`tests/check/pass/types/loop_bounds_baseline.fl`).

With automatic loop-invariant inference (`proofs/loops.rs`), the inner `match` collapses to a single proven read with no repeated bounds check (`tests/check/pass/types/loop_bounds.fl`):

```flick
binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = List.get middle values
    if value == target then break (Some middle)
    if value < target then low = middle + 1 else high = middle
  }
```

At baseline, `List.get middle values` failed with `FLICK-T142`; it is now proved in `tests/check/pass/types/loop_bounds.fl` (`binary_search_target`).

### Proof obligations

Status by step: fallthrough past `break`/`continue` (`#2759`), SSA-versioned mutable local tracking (`#2760`), relational signed 32-bit `Int` arithmetic (`#2761`), Lean/reference-model formalization (`#2762`), and bounded inductive loop-invariant inference (`#2763`) are **implemented** (`proofs/{flow,formula,arith,rel,loops}.rs`, `LocalControl.lean`, `Formal/Refine/{Store,Arith,LoopBounds}.lean`, `flick-model/tests/model/loop_bounds.rs`). Lean model theorems prove the abstract loop and fixed-width arithmetic contract (under `(xs.length : Int) <= 2147483647`, `#2622`), not the Rust compiler or backends.

**Loop-invariant inference (`#2763`, implemented).** Only structured `loop` and `while` frames enclosing at least one `get` read run inference (`proofs/loops.rs`). Modified primitive `Int` locals are seeded with bounded candidate bounds (`MAX_MODIFIED_VARS = 8`, `MAX_ANCHORS = 8`, `MAX_CANDIDATES = 64`), filtered at loop entry, and narrowed to a Houdini fixed point (`MAX_HOUDINI_ROUNDS = 16`) across all recorded back-edges (normal end-of-body fallthrough and every reachable `continue` targeting that loop, with up to `MAX_LOOP_PATHS = 16` distinct branch paths and `MAX_BACK_EDGES = 64` back-edges per loop). Any budget exhaustion or unsupported loop form (such as `for … do`) fails closed with no inferred invariant. Validated invariants are attached to each enclosed read site at discharge; deferred bodies (`fun`, `task`, lazy `for`, handler arms, `defer`) never inherit enclosing loop invariants.

**Fallthrough past `break` and `continue` (`#2759`, implemented).** Within a structured block, if one branch of an `if` (or all but one arm of a `match`) unconditionally exits via a resolved `break` or `continue`, the remaining branch's condition and path facts carry to the following statements in that block (for example, `if low >= high then break None` establishes `!(low >= high)`, i.e. `low < high`, while `if low > high then break None` establishes only `low <= high`). A conditional exit that can fall through on any path, or an inner `loop` whose `break` targets only that inner loop, does not suppress fallthrough. Leaving a loop drops all loop-local facts so they never escape into later iterations or after the loop; closures, tasks, lazy sequences, handler arms and `defer` clear facts as in §3.

For a structured `loop` or `while` over signed 32-bit `Int` locals and immutable collections, a candidate header invariant `I` justifies a `get i xs` read inside the loop only when all three obligations hold:

1. **Loop entry.** Every fact in `I` is proved from the path facts and initializers before the loop header.
2. **Every back edge to the header.** Assuming `I` holds for the header versions of modified `let mut` locals, `I` is proved again for the updated versions on every reachable path that returns to the header: normal end-of-body fallthrough and every reachable `continue` targeting that header. Paths that exit the loop (`break` targeting this or an enclosing loop, or raised errors) contribute no back edge.
3. **Read site.** Assuming `I` and the path facts reaching the read (including conditions carried past exiting `break`/`continue` branches), both `i >= 0` and `i < length xs` hold for the exact immutable collection `xs` and the exact index value `i` at the read.

### Value identity, arithmetic representability and length bridge

- **Collection identity.** The upper bound must refer to `length xs` (or a length-preserving chain of §9) of the exact resolved immutable collection binding `xs`. Shadowing `xs` or reading from another list of the same type invalidates the proof.
- **Mutable `Int` snapshots (`#2760`, implemented).** Each `let mut` local is tracked by `(binder_offset, version)` with a monotonic version counter (`Value::Mut`). Every read records the exact version evaluated at that occurrence (`mut_reads`). Assigning `x = rhs` evaluates `rhs` in the pre-write state and allocates a fresh version for `x` only on paths that complete `rhs`, invalidating stale facts about prior versions while leaving unrelated locals and immutable snapshots (`let previous = low`, `let idx = i`) intact. At multi-path joins, differing versions receive a fresh opaque join version; at loop headers and `try`/`catch`, any outer `let mut` local potentially assigned inside receives a fresh opaque version so pre-loop facts never leak across iterations without a validated invariant. Repeated effectful observations receive distinct versions. Direct reads of a `let mut` index or collection (`List.get mut_i xs` without an immutable `let` snapshot) remain unsupported (`FLICK-T142`), preserving `tests/check/fail/types/index_proven_fail.fl` and the immutability preconditions of `opt/bounds.rs` and `flick-model::opt_evidence` (§8).
- **Signed 32-bit `Int` arithmetic (`#2761`, implemented).** Every intermediate `+`, `-` and `/` used to derive bounds (`high - low`, `(high - low) / 2`, `low + (high - low) / 2`, `middle + 1`, and compound `+=`/`-=`/`/=`) is captured in `proofs/arith.rs` and admitted into the bounded difference-logic solver (`proofs/rel.rs`, `MAX_VARS = 64`, `MAX_ROUNDS = 8`, `DEFAULT_BUDGET = 10_000`) only when type settling confirms primitive `Int` (never overloaded `Numeric` or `Ord`) and every intermediate operation is proved representable in `[-2147483648, 2147483647]` without wrapping (with constant positive integer divisors `k >= 1`). An expression that can wrap — such as `(low + high) / 2`, which evaluates to `-1` at `low = 2147483646, high = 2147483647` — or an exhausted budget yields no proof (`Formal/Refine/Arith.lean`: `safeMidpoint_bounds`, `wrapping_midpoint_counterexample`, `safe_midpoint_at_int_max`).
- **Length assumption (`#2622`).** The rule assumes `0 <= List.length xs <= 2147483647` and that the observed 32-bit `Int` length equals the mathematical length of `xs`. Formal alignment of this bridge with the kernel observation semantics belongs to `#2622`.

### Preserved contracts and non-goals

- `List.at`, `Bytes.at`, `Chunk.at`, `Buffer.at`, and `HashMap.lookup` always return `Option a`. Tight indexing `xs[i]` / `m[k]` adapts to `a` when proved and falls back to `Option a` when unproven or demanded by an `Option` context (§8).
- `List.get` keeps its runtime bounds check (`Proven.out_of_reach ()`) in debug and release builds; physical check elimination remains separate (`#2479`) and its preconditions are unchanged.
- Unsupported control flow, unknown or escaped writes, overloaded operators or an exhausted analysis budget leave the obligation open and report `FLICK-T142`.
- Sortedness of `values`, finding the right target, loop termination and new surface syntax are out of scope.

### Independent expected results and permanent counterexamples

For the playground inputs (`docs/src/playground/examples/binary-search.stdout`):

| Target | Values | Expected result |
| - | - | - |
| `9` | `[-1, 0, 3, 5, 9, 12]` | `Some 4` |
| `2` | `[-1, 0, 3, 5, 9, 12]` | `None` |
| `1` | `[]` | `None` |

Permanent failing counterexamples pinned in `tests/check/fail/types/loop_bounds_fail.fl` (must keep `FLICK-T142` even after `#2763` lands):
- changing `low >= high` to `low > high`, which allows an empty interval (`low = high = 0`) on `[]` to reach `List.get 0 []`;
- replacing `low + (high - low) / 2` with `(low + high) / 2`, which wraps on valid large intervals such as `[2147483646, 2147483647)`;
- bounding against `List.length values` while reading from a different list `other`;
- assigning `low = -1` before a reachable `continue`, breaking the lower bound on a later iteration.

Checked by: `tests/check/pass/types/loop_bounds.fl`, `tests/check/pass/types/loop_bounds_baseline.fl`, `tests/check/fail/types/loop_bounds_fail.fl`, `flick-model/tests/model/loop_bounds.rs`, `flick-wasm/src/ide_loop_bounds_tests.rs`.
