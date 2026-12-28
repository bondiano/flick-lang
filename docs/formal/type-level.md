# Type-level computation and conversion

This page states the rules the checker uses for `type let` (RFC #1348,
epic #1350): how an application of a type-level function reduces, when two
types that contain one are equal, and what unification, GADT refinement and
class search may conclude from such an equality. The checker
(`flick-core/src/types/type_let/`) and the reference model (`flick-model`)
implement these rules independently. `Formal/TypeIndex/` mechanizes the
higher-order index calculus, its NbE reducer and neutral quotation, structural
recursion admission, strict positivity of kinds, and independent replay of
conversion certificates (`checkConv_sound`), while keeping the λFlick core of
[core.md](core.md) (`Formal/TyBase.lean`, `Formal/Rules.lean`) unchanged and
bridging canonical reduced `Nat` indices across the checked conversion boundary
(`Formal/TypeIndex/Replicate.lean`).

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
is `FLICK-T101`. A `same_type` proof over computed types carries the
checker's reduction as conversion evidence. The proof kernel retraces that
evidence with its own reducer before it accepts `refl`
([proofs.md](proofs.md#2-statements)).

Each reduction has its own budget, and what it costs depends on that
reduction alone. Independent declarations may change places, and an editor
may check a module again, without a change of outcome. Within one reduction,
once a call with closed arguments is reduced to a closed normal form, each
later use of the same call takes one step, plus the nodes and the symbol
bytes of that form; fixed bounds on the size of the arguments and on the
number of kept forms decide what is shared. The kept forms are dropped with
the reduction, and one that waits, runs out of budget or is cancelled is
never among them, so it never stands for a normal form. A reduction repeated
to explain an error shares and costs the same; one that records conversion
evidence shares nothing, since the kernel takes every step. The reference
model shares nothing either: it may exhaust its budget on a call that the
checker brings to its value by sharing.

## Conversion

Two types are equal when, after both sides reduce as far as they can:

1. index data built by constructors are equal component by component;
   constructors are injective, so `3 ~ Succ n` gives `n = 2` and
   `[a, b] ~ [Yes, No]` gives `a = Yes` and `b = No`;
2. ordinary types compare as before; `List a ~ List b` still gives `a ~ b`;
3. a call that waits is equal to a type only if the two are the **same
   call**: one function, and arguments that have one normal form each.
   Otherwise the equality is an **obligation**: it is kept with the
   equalities of the GADT branches it arose in, and decided again under
   exactly those once its unknowns are solved. One still undecided at the
   end of the definition is `FLICK-T101`. A call of an operation of the core
   library on records is the exception: one that waits is equal only to the
   same call, and any other equality with it fails at once, as
   `Row.Labels a ~ Row.Labels b` does.

A waiting call keeps its arguments as they were written, so the comparison
reduces them, though the call never asked for them: `Add (Succ k) m` with
`Add (Succ k) m = Add k (Succ m)` is the written `Add k (Succ m)`. An
argument that itself waits is compared the same way. An expression that
waits, such as `n + 1` or a `fun`, is the same as one of the same form whose
parts are the same: a name around it stands for its value, so the place it
was written in does not matter, and a name it binds stands for one new
variable on both sides. No law of arithmetic is used: `n + 1` and `1 + n`
stay apart. An argument outside the domain of an operation has no normal
form and is compared as it stands.

This is congruence, the direction that holds for every function: from
`a ~ b` follows `F a ~ F b`. The comparison has a budget of its own, so its
answer does not depend on what was checked before it; one that runs out of
it is `FLICK-T100`.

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
  by constructors; a waiting call yields nothing against the same call and
  *unknown* against another type, never *impossible*, so a
  branch neither learns nor prunes from it. Inside the branch a rigid
  variable stands for what the branch learned, so a call that waited for it
  reduces: under `n ≡ Succ k`, `Add n m` is `Succ (Add k m)`. Neither a
  sibling branch nor an equality from outside the `match` may use that.
- **Class search** matches against reduced constraints. A waiting call in a
  constraint makes the match wait, and a call in an instance head is never
  inverted to choose an instance argument.

## The reference model

`flick-model` translates a call of a `type let`, a built-in primitive, a
closure or a thunk into `Stuck(fun, args)` (`flick-model/src/type_let.rs`),
walking both the callee environment and the argument list during substitution,
zonking, generalization, variance and region scope checks, and translates index
data into rigid constructors. It reduces a call with its own higher-order
reducer (`flick-model/src/type_let/reduce.rs`) over the checked bodies:
`fun`, local `let`, variables, type templates, `if`, ordered three-valued
`match` (including or-patterns) with single-force scrutinee sharing, lazy
argument suspension (`suspend`), calls of other `type let`s, and the closed
record operations `Row.{Labels,Lookup,HasKey,MapTypes,FilterKeys,RenameKeys,Overlay}`
in canonical UTF-16 label order (`flick-model/src/type_let/prims.rs`), under
distinct stops `Stop::{Stuck,Domain,Budget,Limit}`. Unification in the model
never takes a call apart; domain and budget stops fail before any reflexive
shortcut (`flick-model/src/check/type_calls.rs`), two waiting calls are
compared by the normal forms of their arguments with the model's own reducer
(`flick-model/src/type_let/same.rs`), a waiting call of a record primitive is
equal only to the same call, and an equality that still waits when a
top-level check ends is the model error `≡-Call`. A query of a field of an open
record answers in the model from the `Record.Lacks` constraints around it.

The model checks the recursion rule on its own terms
(`flick-model/src/type_let/admit.rs`), including structural descent on
constructor patterns, `Symbol.Uncons` rests and recursive calls through local
`let` aliases (`Size::Itself`), and keeps no body it refuses. It checks
matchability subkinding (`Arrow <= Fun`, `Fun <= Arrow` only into `Constraint`)
and strict positivity of declared `kind`s (`flick-model/src/type_let/kinds.rs`),
and replays self-contained conversion certificates (`ConvCert`) to
`Verdict::{Proved,Disproved,Unproved,OutsideDomain,BudgetExhausted,InvalidCertificate}`
(`flick-model/src/type_let/conversion.rs`).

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

## Lean mechanization and trust boundary

`formal/Formal/TypeIndex/` (`Formal/TypeIndex.lean`, pinned in
`Formal/Axioms/TypeIndex.lean` under standard Lean axioms only) mechanizes the
higher-order static index calculus and its checked conversion boundary:

- **Syntax, α-equivalence and apartness** (`Formal/TypeIndex/Syntax.lean`).
  De Bruijn `Term`s retain surface binder hints on `lam`, `letIn` and
  `Pat.var`; `eraseNames_alpha_eq` equates `AlphaEquiv` with syntactic equality
  after binder erasure, `Term.subst_comp` proves parallel substitution
  composition, and `apart_subst_stable` proves `matchPat p t = .apart ->
  matchPat p (t.subst σ) = .apart`.
- **Strict positivity, structural recursion and `Symbol.Uncons`**
  (`Formal/TypeIndex/Positivity.lean`). `checkKindDecls_sound` proves that every
  accepted `kind` declaration group uses self and mutually recursive kinds only
  strictly positively (rejecting direct negative `kind Bad = Roll (Bad -> Truth)`
  in `bad_roll_rejected` and indirect negative occurrences through `Contra Bad`
  in `contra_bad_rejected`). `admitsRec_sound` proves that every recursive call
  site admitted by `admitsRec` — direct or through a local `let` alias tagged
  `.itself` — applies full arity with a strictly smaller argument in `termSize`,
  using `symbolUncons_length_lt` (`Flick.TypeLiterals.uncons`) for
  `Symbol.Uncons` rests.
- **Matchability subkinding and kind preservation**
  (`Formal/TypeIndex/Kinding.lean`, `Formal/TypeIndex/Reduce.lean`).
  `arrow_sub_fun`, `not_fun_sub_arrow_type` and `subkind_iff` characterize
  `Subkind` (`Arrow <= Fun`, contravariant in domains and covariant in
  codomains, with `Fun <= Arrow` only into `Constraint`). `HasKind.subst`,
  `AlphaEquiv.preserves_kind` and `Step.preserves_kind` prove substitution,
  α-invariance and small-step kind preservation in any `Env.Valid`.
- **Call-by-need NbE, neutral quotation and determinism**
  (`Formal/TypeIndex/Reduce.lean`). `quoteNeutral_isNeutral`,
  `evalTraced_quote_conv` and `normTraced_conv` bridge fuel-bounded lazy
  evaluation (`evalTraced`, single-force three-valued `match` and neutral
  quotation `quote`) to declarative conversion `Conv`; `normTraced_fuel_det` and
  `normTraced_alpha_det` prove fuel monotonicity/determinism and determinism
  modulo binder names.
- **Checked conversion certificates** (`Formal/TypeIndex/Cert.lean`).
  `checkConv_sound` proves that whenever `E.Valid` and independent replay
  `checkConv E fuel cert = .proved` (verifying equation lookup, additive digest
  `eqDigest`, structural-descent admission, exact trace match and α-equal normal
  forms while keeping `.outsideDomain`, `.budgetExhausted`,
  `.invalidCertificate`, `.disproved` and `.unproved` distinct),
  `Conv E cert.lhs cert.rhs` holds.
- **Examples, laws, counterexamples and `replicate`**
  (`Formal/TypeIndex/Examples.lean`, `Formal/TypeIndex/Replicate.lean`).
  `map_not_yes_no` and `add_one_two_eq_three` prove closed `Map Not [Yes, No] =
  [No, Yes]` and `Add 1 2 = 3` by `rfl` (`map_not_conv` and `add_one_two_conv`
  via `checkConv_sound`); `map_id_blocked` proves `Map Id xs` stays neutral on
  an abstract variable; `map_id_law_conv`, `map_id_law_eval` and
  `add_zero_right_conv` prove `Map Id xs = xs` and `Add n 0 = n` for all lists
  and Peano naturals by induction; `noninjective_app_counterexample`,
  `unselected_record_obligation_lazy`, `domain_stop_not_reflexive`,
  `forged_witness_digest_rejected` and `forged_witness_step_rejected` pin the
  conversion and certificate counterexamples; and `vec_conv_of_cert`,
  `replicateBody_typed`, `replicate_typed`, `replicateRoots_typed` and
  `replicate_three_add_one_two_typed` type `replicate : ∀ n a. SNat n ->P a ->P
  Vec n a` in `Flick.Typ` and convert `Vec 3 String` to `Vec (Add 1 2) String`
  across a proved certificate.

- **Explicit induction, an experiment**
  (`Formal/TypeIndex/Induction/`, [index-induction.md](index-induction.md)).
  `replay_sound` proves that a checked proof by induction over a natural or a
  list holds at every value of its parameters. The checker of programs has no
  such rule: `Add n 0` and `n` stay different to it for an unknown `n`.

**Primitive assumptions and excluded scope.** The mechanized primitives cover
closed structural records (`Row.{Labels,HasKey,Lookup,MapTypes}` in canonical
UTF-16 label order), exact 128-bit `Flick.TypeLiterals` (`natSub`, `divRem`,
`exact`), and `Flick.TypeLiterals.uncons` (`symbolUncons_length_lt`). Ordinary
runtime value binders inside types, dependent function types ($\Pi$), dependent
sums ($\Sigma$), and runtime erasure for dependent features lie outside the
static index calculus and require separate judgments. Open-row `Lacks`
inference, `Services.HasName` / `Errors.HasName`, and hidden waiting-parameter
lowering remain tested in `flick-model` and `flick-core`. These Lean theorems
prove the mechanized index calculus and certificate verifier; they do not prove
the Rust compiler (`flick-core`), the interface loader, or the JS, Go and VM
backends.

## What checks what

| Property | Checked by |
| --- | --- |
| Ordered arms, apartness and waiting; apartness under substitution | `tests/check/pass/types/type_eval.fl`, `type_conversion.fl`, `vec_replicate.fl`; `flick-model/tests/model/type_lets.rs`; `apart_subst_stable`, `map_not_yes_no`, `map_id_blocked`, `map_id_law_conv`, `map_id_law_eval` (`Formal/TypeIndex/{Syntax,Examples}.lean`) |
| Both substitutions into one open call agree with the compiler | `flick-model/tests/model/type_lets.rs` |
| Two waiting calls whose arguments have one normal form; calls that stay apart; the budget of the comparison at its limit and in any order | `tests/check/{pass,fail}/types/type_calls.fl`, `tests/check/{pass,fail}/types/type_budget_calls.fl`, `tests/run/codegen/waiting_calls.fl`, `flick-model/tests/model/type_{lets,calls}.rs`; the congruence rules of `Conv` (`Formal/TypeIndex/Reduce/Step.lean`) |
| No decomposition of a call in unification, GADT and class search | `tests/check/{pass,fail}/types/type_conversion.fl`, `flick-model/tests/model/type_conversion_certs.rs`, `noninjective_app_counterexample` (`Formal/TypeIndex/Examples.lean`) |
| Capture-free substitution, α-equivalence, lazy arguments, budget and domain errors | `tests/check/{pass,fail}/types/type_eval.fl`, `flick-model/tests/model/type_conversion_certs.rs`, `Term.subst_comp`, `eraseNames_alpha_eq`, `normTraced_alpha_det`, `normTraced_fuel_det`, `unselected_record_obligation_lazy`, `domain_stop_not_reflexive` (`Formal/TypeIndex/{Syntax,Reduce,Examples}.lean`) |
| Hidden type parameters of a declared type: its `waits`, nested types, opaque bodies, an abstract import; the run on JS, Go, the VM and the model | `flick-core/src/types/type_let/hidden_tests.rs`, `tests/check/pass/types/type_conversion.fl`, `tests/run/codegen/waiting_fields.fl` |
| A computed record against the written one: typed IR, artifacts, VM slot, FFI | `a_computed_record_lowers_as_the_written_one`, `flick/tests/cli/computed_types.rs`, `tests/run/codegen/computed_patch.fl`, `tests/check/{pass,fail}/ffi/computed.fl` |
| Hidden type parameters: the scheme, the answer each use passes, IR validation | `a_call_that_waits_is_a_hidden_type_parameter_of_its_function` (`flick-core/src/types/type_let_tests.rs`), `every_passing_fixture_lowers` on `type_conversion.fl` |
| Bodies through interfaces; row operations on the same evaluator, equal at once | `tests/check/projects/{type_lets,row_functions}`, `a_checked_type_function_reduces_across_an_interface`, `equality_of_unknown_label_lists_does_not_bind_the_records` (`flick-core/src/types/type_let_tests.rs`), `tests/check/pass/types/row_functions.fl`, `flick-model/src/type_let/prims.rs` |
| An arrow into `Constraint` takes a `type let` | `tests/check/pass/classes/all_fields.fl`, `Subkind.fun_arrow_constraint` (`Formal/TypeIndex/Kinding.lean`) |
| Applicable and matchable arrows, kind preservation, strict positivity of kinds | `tests/check/fail/types/type_conversion.fl`, `flick-model/src/type_let/kinds.rs`, `flick-model/tests/model/type_conversion_certs.rs`, `arrow_sub_fun`, `not_fun_sub_arrow_type`, `subkind_iff`, `Step.preserves_kind`, `checkKindDecls_sound`, `bad_roll_rejected`, `contra_bad_rejected` (`Formal/TypeIndex/{Positivity,Kinding,Reduce,Examples}.lean`) |
| Variance and region escape through calls and closures | `tests/check/{pass,fail}/types/type_safety.fl`, `flick-model/tests/model/type_lets.rs` (`Type::Stuck` callee environment traversal) |
| Exact numbers, the 128-bit limit, Euclidean `/` and `%`, `Nat` subtraction, Unicode scalars of symbols | `tests/check/{pass,fail}/types/type_literals.fl`, `the_model_computes_numbers_and_symbols_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Formal/TypeLiterals.lean`, `tests/run/codegen/type_literals.fl` on JS, Go and the model, `docs/e2e/type-literals.spec.ts` in the browser compiler |
| Service rows computed by `type let`: union, mask on an open row, a call as a whole arrow row, `FLICK-E002`/`E019`/`T002` after reduction | `tests/check/{pass,fail}/types/type_services.fl`, `the_model_computes_service_rows_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Language.TypeServices` (layer build before body, on JS and Go) |
| Expected-error rows: mask, then the handler's errors; guards and payload patterns keep the tag; nominal tags across modules; a partially applied policy | `tests/check/{pass,fail}/types/type_errors.fl`, `tests/check/projects/type_error_rows`, `the_model_applies_a_partially_applied_policy_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `Language.TypeErrorRows` (fallback calls on JS and Go) |
| Name queries of rows, `Eff` taken apart and rebuilt, obligations of an unselected branch, the same answers through an interface | `tests/check/{pass,fail}/types/type_row_domains.fl`, `tests/check/projects/type_row_domains` (source and import), `the_model_asks_rows_for_names_and_changes_tasks_as_flick_core_does` (`flick-model/tests/model/type_lets.rs`), `examples/row-policies` |
| Structural recursion: folds with a growing accumulator, the rest of `Symbol.Uncons`, a ray of moving coordinates; refused loops, local aliases, callbacks, forged rests and cycles | `tests/check/{pass,fail}/types/type_rec.fl`, `flick-core/src/types/type_let/termination_tests.rs`, `type_let::admit` tests and `the_model_admits_the_recursion_flick_core_admits` (`flick-model/tests/model/type_rec.rs`), `admitsRec_sound`, `symbolUncons_length_lt` (`Formal/TypeIndex/Positivity.lean`), `examples/type-recursion` |
| Equations an interface carries: binders, constructor arities, parameter kinds, carried names (a member named like its kind among them), operator markers and recursion, refused before evaluation; T105 for an exposed `type let` naming a private kind or type or opening an opaque alias; source and artifact-only consumers agree, a changed private helper changes the consumer's answer and the provider's fingerprint | `flick-core/src/iface/equations_tests.rs`, `an_exposed_type_let_needs_nothing_its_module_hides` (`flick-core/src/types/type_let_tests.rs`), `flick-core/src/project/load/checking_tests_type_lets.rs`, `flick/tests/cli/type_let_packages.rs` (`check`, `build`, `prove`) |
| `Symbol` against `String`: `Upper` and `Lower` read `String.CaseData` as the runtime does, every scalar; UTF-16 positions; a cut surrogate pair is outside the domain; the kernel retraces the primitives; the model reduces each function as flick-core does | `flick-core/src/types/symbol_case_tests.rs` (every scalar), `tests/check/{pass,fail}/types/symbol_library.fl`, `tests/run/codegen/symbol_strings.fl` on JS, Go and Flick's runtime, `a_forged_case_or_a_cut_pair_is_no_proof` (`logic/conversion/tests.rs`), `the_model_computes_symbols_as_flick_core_does` (`flick-model/tests/model/type_symbols.rs`) |
| `same_type` over computed types and indexed `SNat`/`Vec` `replicate`: independent certificate replay, forged digest/step/branch/operation/primitive/row/equation rejection, domain and budget separation, canonical `Nat` conversion onto `Vec` | `flick-core/src/logic/conversion/tests.rs`, `flick-model/src/type_let/conversion.rs`, `flick-model/tests/model/type_conversion_certs.rs`, `tests/check/{pass,fail}/proofs/computed.fl`, `tests/check/pass/types/vec_replicate.fl`, `checkConv_sound`, `forged_witness_digest_rejected`, `forged_witness_step_rejected`, `vec_conv_of_cert`, `replicate_typed`, `replicate_three_add_one_two_typed` (`Formal/TypeIndex/{Cert,Examples,Replicate}.lean`), `flick/tests/cli/type_let_packages.rs`, `flick prove` on `examples/type-level-sonar`, `examples/advent-of-typescript-2023` and `examples/type-level-records` |
| A primitive's identity in an interface and its declared kind | `only_a_primitive_reads_back_as_a_builtin` (`flick-core/src/types/ty/index_serde.rs`), `each_primitive_is_declared_with_its_arity` (`flick-core/src/types/type_let_tests.rs`) |
