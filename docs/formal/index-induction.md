# Explicit induction over a static index: an experiment

Conversion computes `Add 0 m` and `Add (Succ k) m`, but no amount of fuel
exposes the first constructor of an unknown `n` in `Add n 0`
([type-level.md](type-level.md)). This page specifies a rule that proves
`Add n 0 = n` once, by induction, and lets a proof cite it (#2632, part of
#2627). It records what an internal prototype of the rule showed.

Nothing here is a feature of Flick. There is no syntax for it, the checker
never reads such a proof, and inference, conversion and erasure are
unchanged: `Vec (Add n 0) a -> Vec n a` is still refused with `FLICK-T101`
where the function returns its argument. The prototype is compiled for the
tests of `flick-core` only, so no released compiler and no browser build
contains it.

| Part | Where |
| - | - |
| Rule, prover and exported evidence | `flick-core/src/logic/conversion/induction.rs` and `induction/` (`#[cfg(test)]`) |
| Definitions and evidence as data | `tests/index_induction/{Defs.fl,proved.json,refused.json}` |
| The model's own rule and reducer | `flick-model/src/type_let/induction.rs`, `flick-model/tests/model/index_induction.rs` |
| Lean rule and its soundness | `formal/Formal/TypeIndex/Induction/{Rule,Scoped,SubstStep,Sound}.lean` |
| The evidence replayed in Lean, and what it says | `formal/FormalCert/Gen/Induction.lean`, `formal/FormalCert/Induction.lean` |

## 1. The fragment

**Terms.** A number, a parameter, or a name applied to terms: a `type let` of
the module, `Succ`, `Nil`, `Cons`, or a type constructor such as `Vec`.
`Succ` of a number is the next number. There is no binder in a term, so a
`fun` appears only inside a definition.

**Parameters.** A lemma quantifies each of its parameters over a domain:

| Domain | Its values | Induction |
| - | - | - |
| `Nat` | `0`, `Succ n` with `n` a value | yes |
| `List` | `Nil`, `Cons x xs` with `xs` a value and `x` any term | yes |
| `Any` | any term | no |

The two domains with an induction rule are the built-in kinds. Both are
strictly positive with one recursive field, which is the last one. A `kind`
of a program, mutual kinds and a quantified function are outside.

**Statements.** A lemma `∀ x̄. l = r` says that `l` and `r` convert at every
instance that gives each parameter a value of its domain. It says nothing
about a term that has no value: `Pred 0` is no natural, and `Down (Pred 0)`
is not `0`.

**Definitions.** The equations a proof reduces are those of checked `type
let`s, so recursion already descends structurally on one parameter
([type-level.md](type-level.md#recursion)). The evidence names each with the
digest of its checked body.

## 2. The rules

The goal is `l = r` under a list of domains `Γ` and at most one hypothesis.

| Rule | Proves | When |
| - | - | - |
| `conv t u` | `l = r` | both sides reduce by exactly the steps `t` and `u` to the same normal form: the check of `same_type` by `refl` |
| `symm p` | `l = r` | `p` proves `r = l` |
| `trans m p q` | `l = r` | `p` proves `l = m` and `q` proves `m = r` |
| `cong c a b p` | `c[a] = c[b]` | `p` proves `a = b` |
| `hyp x` | the hypothesis | the goal is the hypothesis itself and `x` is the recursive field |
| `use i ā` | lemma `i` at `ā` | lemma `i` comes before this one, and each argument reduces to a value of its parameter's domain |
| `ind x p̄` | `l = r` | `x` is a parameter with an induction rule, and `p̄` has one proof for each constructor, in their order |

**The motive** of `ind x` is the goal as a function of `x`; the other
parameters stay fixed. It is not written, because the goal determines it.

**A branch** gives `x` a constructor applied to its fields. The recursive
field takes the place of `x` and the head of a list becomes a new parameter
of domain `Any`. So under `Succ` the goal is `(l = r)[x := Succ x]` and the
hypothesis is `l = r`: the statement at the immediate predecessor, and at
nothing else. A base case has no hypothesis, and an `ind` inside a branch
replaces the hypothesis of the outer one.

**The elimination site is explicit.** A lemma is used where a proof says
`use`, at the arguments it writes, and under the context a `cong` writes.
Nothing searches for a place to rewrite, and no rule goes from `F a = F b`
to `a = b`.

**A value** is a normal form built of the constructors of the domain and of
parameters of that domain. An argument whose reduction leaves the domain of
an operation makes the proof *outside the domain*, as `Pred 0` does. One that
waits, as `Pred n` does, leaves it *unproved*: for some `n` it has no value.

**The budget** is the one of conversion, for each side of a `conv` and each
argument of a `use`. A reduction that runs out proves nothing.

The answers are those of a conversion certificate: proved, disproved,
unproved, outside the domain, exhausted, and malformed for data that is no
proof of the goal.

## 3. Evidence and replay

A prover exports the definitions with their digests and the lemmas in order,
each with its statement and its proof:

```json
{"definitions": {"Add": "333e1ad8122aad92"},
 "lemmas": [{"statement": {"params": ["Nat"], "left": ["Add", "x0", 0], "right": "x0"},
   "proof": {"ind": [0, [
     ["Zero", {"conv": [["Add", 0], []]}],
     ["Succ", {"trans": [["Succ", ["Add", "x0", 0]],
       {"conv": [["Add", 1, "Add", "Add"], ["Add"]]},
       {"cong": {"context": ["Succ", "_"], "left": ["Add", "x0", 0], "right": "x0",
                 "proof": {"hyp": "x0"}}}]}]]]}}]}
```

`"x0"` is a parameter by its place and `"_"` the hole of a context. A trace
lists the calls and the arms a reduction takes.

A reader states the goal itself, checks the definitions from their source
again, and replays every lemma. It takes no success from the data. The last
lemma has to state the goal, and each digest has to be the one of the
reader's own definition. A trace may name calls and arms only, so a
conversion that runs an arithmetic operation or a core-library primitive has
no evidence in this fragment.

Three checkers read the same examples: the compiler's kernel
(`logic/conversion/reduce.rs`), the model with a reducer and a rule of its
own, and Lean. The compiler and the model read the JSON. Lean gets each
example as a term that `just formal-proofs` writes, where a repeated visit of
a call that waits is left out: Lean's reducer keeps what it computed, and the
kernel visits such a call once for each constructor above it. All three give
the same answer for each example that Lean can state. Data of the wrong
shape and a run past the budget stay with the first two;
`FormalCert/Induction.lean` has its own run that exhausts its fuel.

## 4. What it proves

| Lemma | Proof |
| - | - |
| `Add 0 m = m`, `Add (Succ k) m = Succ (Add k m)` | `conv` alone: the controls |
| `Add n 0 = n` | induction on `n`; at `Succ` a conversion, then `cong (Succ _)` on the hypothesis |
| `Vec (Add n 0) a = Vec n a` | `cong (Vec _ a)` on the lemma before it |
| `Down n = 0` | induction; at `Succ` a conversion, then the hypothesis |
| `Map Id xs = xs` | induction on `xs`; at `Cons` a conversion, then `cong (Cons x _)` on the hypothesis |
| `Add n m = Add m n` | induction on `n` with two earlier lemmas, one of them `Add n (Succ m) = Succ (Add n m)` |

The third row is the length change of a vector: a `Vec` of length `Add n 0` is
one of length `n` by a lemma a reader can check, while to the checker of
programs the two stay different types.

## 5. What it refuses

Every row is an example of `refused.json`, or a test beside it.

| Attempt | Answer | Example |
| - | - | - |
| A missing or repeated branch, or a branch of another kind | malformed | `missing_branch`, `repeated_branch`, `branch_of_another_domain` |
| A lemma that uses itself or a later one | malformed | `circular_lemma`, `lemma_after_its_use` |
| The hypothesis at the original or a larger argument | malformed | `hypothesis_at_the_original_argument`, `hypothesis_at_a_larger_argument`, `hypothesis_for_the_whole_goal` |
| A hypothesis in a base case or outside an induction | malformed | `hypothesis_in_the_base`, `hypothesis_without_an_induction` |
| A false equation for the successor | unproved | `false_successor_equation` |
| `1 = 0` | disproved | `false_closed_equation` |
| `Pred 0` as a natural | outside the domain | `pred_of_zero_as_a_natural`, `down_of_pred_of_zero`, `pred_of_zero_equals_itself` |
| `Pred n`, or any term, as a natural | unproved | `pred_of_a_parameter_as_a_natural`, `any_term_as_a_natural` |
| Induction on a parameter that ranges over any term | malformed | `induction_on_any_term` |
| `Add n 0 = n` by conversion | unproved | `plain_conversion` |
| `Vec (Add n 0) a = Vec n a` by conversion, with the lemma at hand | unproved | `no_global_rewrite` |
| `n = m` from `Down n = Down m` | malformed | `no_injectivity` |
| A reduction past the budget | exhausted | `exhausted_budget` |
| A rule the format does not name, such as a trusted step | malformed | `unknown_rule` |
| A goal other than the evidence's | malformed | `altered_goal`, `altered_statement`, `no_lemma` |
| Another digest, a definition left out or unknown | malformed | `altered_digest`, `definition_left_out`, `unknown_definition` |
| A changed, dropped or added step | malformed | `altered_step`, `dropped_step`, `added_step` |
| A name nothing binds | malformed | `unbound_variable` |
| Evidence over a definition that changed since | malformed; with the new digest written into it, disproved | `evidence_of_a_changed_definition_is_refused`, `the_model_refuses_evidence_of_a_changed_definition`, `stale_definition` |

## 6. Soundness

`replay_sound` (`Formal/TypeIndex/Induction/Sound.lean`): when the bodies of
the definitions bind every name they use and a replay answers `.proved`, the
goal holds at every instance of its parameters by values, as declarative
conversion `Conv` of the two instances. It rests on the standard Lean axioms
the rest of `Formal/TypeIndex` rests on.

- The leaves are `checkConv_conv`, the soundness of `refl` over certificates.
- `Conv.subst` carries a conversion of open terms to every instance, and
  `Conv.subst_conv` lets convertible arguments replace each other under a
  context.
- `ind` is induction on the value of the parameter. The hypothesis is about
  the recursive field, which is a smaller value.
- An argument of `use` converts to a value (`argValues`), so the lemma speaks
  about it.

`FormalCert/Induction.lean` reads the generated replays as laws: for every
natural `n` and every list of terms `xs`, `Add n 0`, `Vec (Add n 0) a`,
`Down n` and `Map Id xs` convert to what the lemmas say. It also checks that
the exported bodies are the ones `Formal/TypeIndex` proves well-kinded, and
that `kind Nat` and `kind List` pass `checkKindDecls`, the check of strict
positivity.

What stays trusted is what conversion certificates already trust
([proofs.md §11](proofs.md#11-trust-boundary)): the Rust and model readers,
and the translation of definitions into Lean. The theorem is about the Lean
rule. That the three rules agree is tested on the examples, not proved.

## 7. Cost

`cargo test --profile e2e -p flick-core --lib induction::tests::costs --
--ignored --nocapture` on an AMD Ryzen 9 9950X3D, best of 200 replays. A rule
is a node of the proof, a step an entry of a trace, and the evidence is
compact JSON. The time covers the digests and every reduction, not the
reading of the JSON or the check of the source.

| Goal | Rules | Steps | Evidence, bytes | Replay, µs |
| - | -: | -: | -: | -: |
| `Add 0 m = m` | 1 | 2 | 153 | 1.8 |
| `Add (Succ k) m = Succ (Add k m)` | 1 | 5 | 210 | 4.7 |
| `Add n 0 = n` | 6 | 7 | 352 | 6.9 |
| `Vec (Add n 0) a = Vec n a`, with its lemma | 8 | 7 | 560 | 7.3 |
| `Down n = 0` | 5 | 6 | 260 | 4.9 |
| `Map Id xs = xs` | 6 | 8 | 406 | 10.1 |
| `Add n m = Add m n`, with its two lemmas | 26 | 28 | 1290 | 30.9 |

At a known number the lemma is one step more than its own proof, while
conversion computes the sum:

| Goal | By conversion: steps, bytes, µs | By the lemma: steps, bytes, µs |
| - | - | - |
| `Add 10 0 = 10` | 22, 224, 11.9 | 7, 436, 7.2 |
| `Add 100 0 = 100` | 202, 946, 95.2 | 7, 439, 7.4 |
| `Add 300 0 = 300` | 602, 2546, 283.8 | 7, 439, 7.3 |
| `Add 500 0 = 500` | exhausted | 7, 439, 7.3 |

The limit that stops `Add 500 0` is the depth of 500 frames, as the checker's
own report says for the same call in a program (`FLICK-T100`, "nests deeper
than 500 frames"). The time and memory of a browser build and of an editor
were not measured, because neither contains the rule.

## 8. Comparison

**With conversion.** A lemma never becomes a rule of reduction. Two sides of a
proved lemma keep different normal forms (`add_zero_right_open` in Lean,
`no_global_rewrite` in the data), so conversion stays decidable by one
normalization of each side and independent of which lemmas are in scope.

**With induction over values** (#2437). λPT has every rule of §2, over the
terms of a program instead of indices:

| Here | λPT ([proofs.md §4](proofs.md#4-rules)) |
| - | - |
| `conv`, `symm`, `trans`, `cong` | `refl`, `symm`, `trans`, `cong` |
| `use i ā` | a lemma of the module before this proof, at `ā` |
| `ind x p̄` without the hypothesis | a case split of the variable `x` |
| `hyp x` | the proof itself at `args`, where one argument is the rest of its list |
| arguments of `use` are checked to be values | not needed: every term of λPT terminates with a value |
| definitions by digest | definitions by their checked bodies, admitted again |

The hypothesis differs in one way. Here `hyp x` is the goal itself at the
recursive field, so the other parameters stay as they are. In λPT it is the
whole statement at a shorter list, and the other parameters are free: a law of
a function that gathers its result in an argument needs the hypothesis at
another value of that argument. An index has no such function in the pilot, and
the narrow rule is the wide one at the same arguments.

So one rule can serve both: a use of the statement at a recursive field, over a
leaf that is either λPT's normal forms or the conversion of indices. The split,
coverage and the order of lemmas are the same check. Two things belong to
indices alone: a leaf that
retraces `Conversion`, and the check that an argument is a value, because
`Nat` subtraction and the budget make index terms partial.

**With paths** (#2420, #2421, #2422, #2617). `ind` eliminates a natural or a
list. Path induction `J` eliminates an equality proof, and its computation
rule is about `refl`. Neither gives the other. What a proof here gives is
conversion of closed instances, a proposition with no computational content:
nothing transports a value along it, and it never becomes definitional. A
transport of `Vec` along a lemma would need a cast that erasure must justify,
which is the question #2422 asks and this page does not answer. The trusted
parts #2421 lists for a cubical kernel (an interval, composition, univalence)
do not occur.

**With a dependent eliminator** (#2614, #2620). The eliminator of `Nat` takes
a motive of any type and gives a term of it. `ind` is that eliminator at one
kind of motive, an equality of two index terms, with the motive read from the
goal. It needs no universe, no dependent function and no erasure rule.

**With replay across modules** (#2623). The evidence already binds the claim,
the digest of each definition and the order of the lemmas. It does not bind
module identities, the versions of the calculus or dependencies in other
modules, because the experiment has one module.

**With `List.map`** (#2624). `Map Id xs = xs` is a law of a static function
over static lists. It is a control for the shape of the proof and says
nothing about the library's `List.map`, whose length contract is about a
program that runs.

## 9. Recommendation

**Reuse the induction over values; add no isolated rule for indices.**

- *No isolated rule.* The rule is small and sound, but every part of it
  exists in λPT already. A second copy in production would be a second trusted
  implementation of coverage, lemma order and substitution.
- *Reuse.* λPT has the hypothesis now ([proofs.md §4](proofs.md#4-rules)). Let
  its split range over a parameter of a static kind too, keep `Conversion` as the leaf
  of a `same_type` goal, and carry over the check that an argument of a lemma
  is a value. The examples of `tests/index_induction` are then its acceptance
  tests for indices.
- *No dependent kernel for this.* None of the laws needs a motive other than
  an equality of indices.
- *Open before any production use.* A place to apply a lemma to the type of a
  value (a cast, and its erasure), evidence across modules, kinds a program
  declares, and a surface form. Each is a decision of its own, and this
  experiment proposes none of them.
