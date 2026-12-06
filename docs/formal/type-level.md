# Type-level computation and conversion

This page states the rules the checker uses for `type let` (RFC #1348,
epic #1350): how an application of a type-level function reduces, when two
types that contain one are equal, and what unification, GADT refinement and
class search may conclude from such an equality. The checker
(`flick-core/src/types/type_let/`) and the reference model (`flick-model`)
implement these rules independently. No Lean theorem covers reduction or
the termination of recursion yet: higher-order index reduction and the checked conversion boundary are #1374,
and the Lean fragment of [core.md](core.md) has neither kinds nor type-level
lambdas, so its existing theorems are unaffected.

## Values and calls

An index is data of a kind: a number of `Nat` or `Int`, a `Char`, a
`Symbol`, a list, a tuple, a member of a `kind` declaration applied to its
fields, or a type of kind `Type`. A type-level function is a `type let`, a
`fun`, a constructor used as a function, or an operation of the core library
on records and symbols (`Row.Labels`, `Row.MapTypes`, `Symbol.Append` and the
others). `F a₁ … aₙ` with fewer arguments than `F` takes is a value. With as
many it is a call, which either reduces or waits.

The interface of a module carries the checked body of each of its `type
let`s, so a call of one from another module reduces as it does at home.

Arguments are passed unevaluated: a call's argument is computed only when
the body uses it, so `If Yes 3 (Count 1000000)` is `3` without counting.
Binders are de Bruijn indices, so substitution never captures and terms equal
up to the names of their binders are equal.

## Recursion

A `type let rec` may call itself. The checker keeps its body only when the
recursion is structural on one parameter
(`flick-core/src/types/type_let/termination.rs`):

- each mention of the function in its own body is the head of a call with
  all its parameters, written directly or through a local `let` bound to
  the function. Any other mention, such as an argument of another function,
  a part of a value or a partial application, is `FLICK-T104`;
- one parameter `p`, the same for every call, receives at each call a name
  bound strictly inside `p`. Such a name is bound by a constructor pattern
  of a `match` or a `let` on `p` or on such a part: `Succ m`,
  `[x, ...rest]`, the fields of a member of a kind or of a tuple, or the
  arguments of a rigid type constructor. The rest of `Some (c, rest)` in a
  `match` on the primitive `Symbol.Uncons` applied to `p` or such a part is
  one too; the primitive is recognized by its lang item, so a function of
  the module with the same kind gives no such rest. Without such a
  parameter the body is `FLICK-T103`;
- a cycle through two or more declarations of the module is refused: a
  `type let` on it without `rec` is `FLICK-T096`, one with `rec`
  `FLICK-T104`.

The other parameters may grow, as the accumulator of `FoldLeft` does.
Index data are finite trees and a `Nat` counts its `Succ`s, so the chosen
argument shrinks in the subterm order at each call and reduction ends. The
budget of steps stays a guard of resources, separate from admission: a
recursion that ends but runs long is `FLICK-T100`. A refused body is not
stored, so its calls wait. An admitted function is a value like any other
to its callers, as in `Map (Map Not)`.

An explicit measure, a lexicographic order or mutual recursion would need
evidence, checked on its own, that it decreases. That is where the rule
extends; it is not taken yet.

## Reduction

A `match` tries its arms in source order. For each arm the scrutinee is
reduced only as far as the pattern needs, with three outcomes:

- **match**: the arm is taken;
- **apart**: the scrutinee can never match the pattern, because a
  constructor, number or character differs; the next arm is tried;
- **unknown**: the scrutinee is a variable, an unsolved unknown or a call that
  waits; the whole call waits.

An earlier arm is therefore skipped only when it is provably apart from the
scrutinee. The scrutinee is computed once, by the first arm that takes it
apart, and the later arms see that value: a body whose arms each look at
what a recursive call gives stays linear in the depth of the recursion. The
values a closure or a pending argument keeps are shared, not copied. `ElemOrSelf t` with `t` unknown waits, and after `t := List Int`
it reduces to `Int`; it never takes the `other` arm early. `if` selects on
`Yes` and `No` the same way.

Reduction has a budget of steps and of nesting outside tail position. A call
in tail position runs in place. Four outcomes are kept apart: a value, a
call that waits, a primitive applied outside its domain (`FLICK-T096`), and
an exhausted budget (`FLICK-T100`). None of them is a proof of inequality.
A call that reduces to another value than the one expected is a mismatch
(`FLICK-T003`); an equality that still waits at the end of its definition
is `FLICK-T101`. No reduction is cached, so a reduction that waits, runs
out of budget or is cancelled never stands for a normal form. A
`same_type` proof over computed types carries the checker's reduction as
conversion evidence. The proof kernel retraces that evidence with its own
reducer before it accepts `refl` ([proofs.md](proofs.md#2-statements)).

## Conversion

Two types are equal when, after both sides reduce as far as they can:

1. index data built by constructors are equal component by component;
   constructors are injective, so `3 ~ Succ n` gives `n = 2` and
   `[a, b] ~ [Yes, No]` gives `a = Yes` and `b = No`;
2. ordinary types compare as before; `List a ~ List b` still gives `a ~ b`;
3. a call that waits is equal to a type only if the two are the same call
   with the same arguments. Otherwise the equality is an **obligation**: it
   is kept and decided again once its unknowns are solved, and one still
   undecided at the end of the definition is `FLICK-T101`. A call of an
   operation of the core library on records is the exception: one that
   waits is equal only to itself, and any other equality with it fails at
   once, as `Row.Labels a ~ Row.Labels b` does.

A call is never taken apart. From `F a ~ F b` nothing follows of `a` and
`b`, since a function may return one answer for many arguments: with
`type let Always x = Yes`, `Always Yes ~ Always No` holds by reduction and
says nothing of `Yes ~ No`.

## Consumers

- **Unification** reduces each side at its head before comparing, defers an
  equality with a waiting call as an obligation (including one that would
  bind a numeric unknown or fail the occurs check), and decides obligations
  when classes are solved.
- **GADT refinement** reduces the constructor's index. Index data refines
  by constructors; a waiting call yields *unknown*, never *impossible*, so a
  branch neither learns nor prunes from it.
- **Class search** matches against reduced constraints. A waiting call in a
  constraint makes the match wait, and a call in an instance head is never
  inverted to choose an instance argument.

## The reference model

`flick-model` translates a call of a `type let` into `Stuck(F, args)`, equal
only to the same call, and index data into rigid constructors. It reduces a
call with its own reducer over the checked bodies, with the same ordered,
three-valued matching and the same budget. Unification in the model never
takes a call apart; an equality that still waits when a top-level check
ends is the model error `≡-Call`. The reducer is first-order: it reads
variables, type templates, `if`, `match` on variables, `_` and constructors,
and calls of other `type let`s. A body with any other form has no model
body, so its calls stay stuck in the model, and a closure or thunk that
reaches the model is a translation gap. A waiting call of an operation of
the core library on records is `Stuck` too, with no body: equal only to
itself, as in the checker. A query of a field of an open record answers in
the model from the `Record.Lacks` constraints around it.

The model checks the recursion rule on its own terms
(`flick-model/src/type_let/admit.rs`) and keeps no body it refuses. Its
first-order fragment has no local `let` or `fun` and no computed argument,
so recursion through a local alias is checked by flick-core alone.

## Compiling

Types reach the IR reduced. A value whose own type still waits on a call
takes the call's answer as a hidden type parameter, after the written
ones: `pick : ElemOrSelf t -> t -> ElemOrSelf t` is compiled as
`forall t e. e -> t -> e`, where `e` stands for `ElemOrSelf t` in the
scheme and in the body, and `pick 5 [1, 2]` passes `t := List Int` and
`e := Int`, what the call reduces to at the use. A use where the call still
waits, inside another function over `t`, passes that function's own hidden
parameter. Since a call is never taken apart, a hidden parameter is fixed
by the written ones, and the backends treat it as any other type
parameter.

A declared type does the same. The calls over its parameters that its
fields, or the body of an opaque alias, wait on are its `waits`, published
in its interface over the positions `$0`, `$1`, …: each is one more type
parameter of the type in the IR, after the written ones. `type Holder t =
Holder (ElemOrSelf t)` is compiled as a type of `t` and `ElemOrSelf t`,
every use of `Holder (List Int)` passes `Int`, and a type holding a
`Holder t` waits on `ElemOrSelf t` too. A call over the index of a GADT
constructor or an existential, and a type with such parameters used
without all its arguments, have no parameter to stand for them
(`FLICK-P012`).

No type-level function, closure, `match` or schema traversal reaches the
IR: a record computed by `Patch` lowers as the record written by hand, to
the same typed IR, the same JS, Go and VM artifacts and the same known
field slot (`a_computed_record_lowers_as_the_written_one`,
`flick/tests/cli/computed_types.rs`), and FFI metadata checks the type a
call reduces to (`tests/check/{pass,fail}/ffi/computed.fl`).

## Applicable and matchable arrows

A type constructor's kind `k → l` (`Kind::Arrow`) is matchable: `Option a`
can be taken apart into `Option` and `a`. A type-level function has an
applicable arrow (`Kind::Fun`): it can be applied, not taken apart. Every
arrow of a `type let` signature, parameter and `fun` is applicable. A
matchable arrow may stand where an applicable one is expected, never the
other way, and an arrow's parameter is compared the other way round. So
`Map Option xs` is accepted, while `type let Wrap f = Box f`, where `Box`
matches its parameter in `f Int`, is `FLICK-T102`. A transparent alias of a
constructor keeps the constructor's kind. An operation of the core library is a function: its
arrows are applicable, so `Row.MapTypes` takes `Option` and a `type let`
alike. An arrow into `Constraint` takes a function too, wherever it is
written: a constraint is not the type of a value, and nothing takes a
class's application apart to find the class, so `ForFields Printable`
passes `type let Printable t = Show t`.

## Variance, positivity and regions

A field that is a type-level call has the variance of what it reduces to:
`Neg a` with `type let Neg a = a -> Unit` places `a` negatively, as the
field `a -> Unit` does, and `Elems a = List a` lets `a` move as in `List a`.
A call that waits gives no evidence: every parameter it may hide is
invariant. A recursive kind uses itself only strictly positively, also
through the parameter of another kind (`FLICK-T098`). The reference model reads
the signs of a declared type from its reduced constructor fields, and knows
the built-in list as covariant before it reads any other type.

The type variables an index expression in a type uses are values of its
environment, never names inside its body. A closure such as
`fun _ -> File s` therefore keeps `s` where substitution reaches it and
where the region checks look: a scope's value whose type holds the closure,
inside a call that waits or after it reduces to `File s`, cannot leave the
scope (`FLICK-G002`), while a use inside the scope can. An equality still
waiting when the definition ends is an error (`FLICK-T101`), never a silent
success.

## Comparison with the literature

Kiss, Eisenbach, Field and Peyton Jones, [Higher-order type-level
programming in Haskell](https://simon.peytonjones.org/higher-order-type/)
(ICFP 2019), separate matchable arrows from unmatchable ones so that type
families can be passed unsaturated without unsoundly decomposing
applications. `Kind::Fun` is their unmatchable arrow. Flick orders the two by
subkinding and does not infer matchability polymorphism: an unannotated
parameter of a declared type that is applied in its body is matchable, and
every arrow a `type let` signature writes is applicable.

Eisenberg, Vytiniotis, Peyton Jones and Weirich, [Closed type families with
overlapping equations](https://simon.peytonjones.org/assets/pdfs/closed-type-families.pdf)
(POPL 2014), let a target skip an earlier equation when the two are apart,
or when the equations are compatible. Flick keeps the first condition only,
on finite data: an arm is skipped when its pattern is apart from the
scrutinee by a differing constructor, number or character, and anything
else waits. This is less complete than compatibility, never unsound, and
needs no infinitary unification, since an arm never matches against an
unsolved variable.

## Rows

A `type let` over `ServiceRow` or `ErrorRow` builds a row from its
parameters: `left + right` is a union, `{-S | r}` a mask. Substituting a
known row reduces both as the checker of values does, by nominal name, so
order and repetition do not change the answer, and a mask on a row
variable stays until the variable is known. The reference model substitutes
a row only for a row variable: a call that waits there leaves the whole
template waiting, rather than a row without it. It computes each side of a
union in a template, so `transform body + handler` applies `transform`, and
a partial application of a `type let` waits for its other arguments. A part
of a row the model cannot read is a variable of its own, never one a
program names, so a comparison with a known row fails instead of holding
without it.

`Services.HasName q r` and `Errors.HasName q r` read the one name `q`
holds and answer for `r`: `Yes` when `r` holds the name, by its
declaration and not its arguments; `No` when every unknown part of `r`
masks it, or `r` has none; otherwise the call waits. A `q` of no name or of
several is outside the domain. A `match` arm `Eff r e a` takes apart a
task, never an arrow, and waits on a type that may still be one.

A call that waits keeps its arguments as they are, and they are its
obligations: the checker records only the outermost waiting calls of a
written or instantiated type, and reduces them again once their unknowns
are known. An argument a call never selects is never computed, so an
error in it is never reported; one it selects is reported at the call.

## Numbers and symbols

A number of `Nat` or `Int` is an exact integer of at most 128 bits. `+`,
`-` and `*` give the exact result, and one past 128 bits stops the
reduction at the resource limit (`FLICK-T100`) instead of wrapping. `/` and
`%` are Euclidean: `b * (a / b) + a % b = a` with `0 ≤ a % b < |b|`, and a
zero divisor is outside their domain (`FLICK-T096`). A subtraction whose
result has the kind `Nat` is defined only when it stays at least `0`; the
checker records that kind on the subtraction when the declaration ends, as
a number's kind is only decided there. `Succ` of a number is the next
number, under the same limit.

A `Char` is one Unicode scalar and a `Symbol` a sequence of them, kept as
written: no normalization joins `e` and a combining accent. `Symbol.Uncons`
gives `None` for `""` and `Some (c, rest)` otherwise; `Symbol.Cons c rest`
undoes it. `Symbol.Cons` and `Symbol.Append` stop at the resource limit
past 1 MiB of UTF-8. Each primitive of the core library is named by its lang
item in an interface body, and the declaration of that lang item gives its
kind; an interface naming any other lang item as a primitive is malformed.

The reference model computes the same operations on its own, with exact
`BigInt` arithmetic and its own Euclidean division, and waits where the
checker stops. `Formal/TypeLiterals.lean` proves the laws of the
specification: `Uncons` and `Cons` undo each other, `/` and `%` are
Euclidean, and `Nat` subtraction and a zero divisor are undefined.

## What checks what

| Property | Checked by |
| --- | --- |
| Ordered arms, apartness and waiting | `tests/check/pass/types/type_eval.fl`, `type_conversion.fl`; the model checks `type_eval.fl` (`flick-model/tests/model/type_lets.rs`) |
| Both substitutions into one open call agree with the compiler | `flick-model/tests/model/type_lets.rs` |
| No decomposition of a call in unification, GADT and class search | `tests/check/{pass,fail}/types/type_conversion.fl` |
| Capture-free substitution, lazy arguments, budget and domain errors | `tests/check/{pass,fail}/types/type_eval.fl` (implementation only) |
| Hidden type parameters of a declared type: its `waits`, nested types, opaque bodies, an abstract import; the run on JS, Go, the VM and the model | `flick-core/src/types/type_let/hidden_tests.rs`, `tests/check/pass/types/type_conversion.fl`, `tests/run/codegen/waiting_fields.fl` |
| A computed record against the written one: typed IR, artifacts, VM slot, FFI | `a_computed_record_lowers_as_the_written_one`, `flick/tests/cli/computed_types.rs`, `tests/run/codegen/computed_patch.fl`, `tests/check/{pass,fail}/ffi/computed.fl` |
| Hidden type parameters: the scheme, the answer each use passes, IR validation | `a_call_that_waits_is_a_hidden_type_parameter_of_its_function` (`flick-core/src/types/type_let_tests.rs`), `every_passing_fixture_lowers` on `type_conversion.fl` |
| Bodies through interfaces; row operations on the same evaluator, equal at once | `tests/check/projects/{type_lets,row_functions}`, `a_checked_type_function_reduces_across_an_interface`, `equality_of_unknown_label_lists_does_not_bind_the_records` (`flick-core/src/types/type_let_tests.rs`), `tests/check/pass/types/row_functions.fl` |
| An arrow into `Constraint` takes a `type let` | `tests/check/pass/classes/all_fields.fl` |
| Applicable and matchable arrows | `tests/check/fail/types/type_conversion.fl` (implementation only) |
| Variance and region escape through calls and closures | `tests/check/{pass,fail}/types/type_safety.fl` (implementation only) |
| Exact numbers, the 128-bit limit, Euclidean `/` and `%`, `Nat` subtraction, Unicode scalars of symbols | `tests/check/{pass,fail}/types/type_literals.fl`, `the_model_computes_numbers_and_symbols_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Formal/TypeLiterals.lean`, `tests/run/codegen/type_literals.fl` on JS, Go and the model, `docs/e2e/type-literals.spec.ts` in the browser compiler |
| Service rows computed by `type let`: union, mask on an open row, a call as a whole arrow row, `FLICK-E002`/`E019`/`T002` after reduction | `tests/check/{pass,fail}/types/type_services.fl`, `the_model_computes_service_rows_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Language.TypeServices` (layer build before body, on JS and Go) |
| Expected-error rows: mask, then the handler's errors; guards and payload patterns keep the tag; nominal tags across modules; a partially applied policy | `tests/check/{pass,fail}/types/type_errors.fl`, `tests/check/projects/type_error_rows`, `the_model_applies_a_partially_applied_policy_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Language.TypeErrorRows` (fallback calls on JS and Go) |
| Name queries of rows, `Eff` taken apart and rebuilt, obligations of an unselected branch, the same answers through an interface | `tests/check/{pass,fail}/types/type_row_domains.fl`, `tests/check/projects/type_row_domains` (source and import), `the_model_asks_rows_for_names_and_changes_tasks_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `examples/row-policies` |
| Structural recursion: folds with a growing accumulator, the rest of `Symbol.Uncons`, a ray of moving coordinates; refused loops, local aliases, callbacks, forged rests and cycles | `tests/check/{pass,fail}/types/type_rec.fl`, `flick-core/src/types/type_let/termination_tests.rs`, `type_let::admit` tests and `the_model_admits_the_recursion_flick_core_admits` (`flick-model/tests/model/type_rec.rs`), `examples/type-recursion` |
| Equations an interface carries: binders, constructor arities, parameter kinds, carried names (a member named like its kind among them), operator markers and recursion, refused before evaluation; T105 for an exposed `type let` naming a private kind or type or opening an opaque alias; source and artifact-only consumers agree, a changed private helper changes the consumer's answer and the provider's fingerprint | `flick-core/src/iface/equations_tests.rs`, `an_exposed_type_let_needs_nothing_its_module_hides` (`flick-core/src/types/type_let_tests.rs`), `flick-core/src/project/load/checking_tests_type_lets.rs`, `flick/tests/cli/type_let_packages.rs` (`check`, `build`, `prove`) |
| `Symbol` against `String`: `Upper` and `Lower` read `String.CaseData` as the runtime does, every scalar; UTF-16 positions; a cut surrogate pair is outside the domain; the kernel retraces the primitives; the model reduces each function as flick-core does | `flick-core/src/types/symbol_case_tests.rs` (every scalar), `tests/check/{pass,fail}/types/symbol_library.fl`, `tests/run/codegen/symbol_strings.fl` on JS, Go and Flick's runtime, `a_forged_case_or_a_cut_pair_is_no_proof` (`logic/conversion/tests.rs`), `the_model_computes_symbols_as_flick_core_does` (`flick-model/tests/model/type_symbols.rs`) |
| `same_type` over computed types: the kernel retraces the conversion evidence; forged branches, operations, primitives, row answers and equations are no certificate, a domain stop is outside the domain, the budget proves nothing, open calls are equal only to themselves; service masks, row unions, `HasName` and the record operations convert | `flick-core/src/logic/conversion/tests.rs`, `tests/check/{pass,fail}/proofs/computed.fl`, `flick/tests/cli/type_let_packages.rs` (`prove` before and after a private helper changes), `flick prove` on `examples/type-level-sonar`, on the Sudoku verdicts of `examples/advent-of-typescript-2023` and on the record types of `examples/type-level-records` |
| A primitive's identity in an interface and its declared kind | `only_a_primitive_reads_back_as_a_builtin` (`flick-core/src/types/ty/index_serde.rs`), `each_primitive_is_declared_with_its_arity` (`flick-core/src/types/type_let_tests.rs`) |
