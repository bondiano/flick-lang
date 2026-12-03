# Type-level computation and conversion

This page states the rules the checker uses for `type let` (RFC #1348,
epic #1350): how an application of a type-level function reduces, when two
types that contain one are equal, and what unification, GADT refinement and
class search may conclude from such an equality. The checker
(`flick-core/src/types/type_let/`) and the reference model (`flick-model`)
implement these rules independently. No Lean theorem covers them yet:
higher-order index reduction and the checked conversion boundary are #1374,
and the Lean fragment of [core.md](core.md) has neither kinds nor type-level
lambdas, so its existing theorems are unaffected.

## Values and calls

An index is data of a kind: a number of `Nat` or `Int`, a `Char`, a
`Symbol`, a list, a tuple, a member of a `kind` declaration applied to its
fields, or a type of kind `Type`. A type-level function is a `type let`, a
`fun`, or a constructor used as a function. `F a₁ … aₙ` with fewer arguments
than `F` takes is a value. With as many it is a call, which either reduces
or waits.

Arguments are passed unevaluated: a call's argument is computed only when
the body uses it, so `If Yes 3 (Count 1000000)` is `3` without counting.
Binders are de Bruijn indices, so substitution never captures and terms equal
up to the names of their binders are equal.

## Reduction

A `match` tries its arms in source order. For each arm the scrutinee is
reduced only as far as the pattern needs, with three outcomes:

- **match**: the arm is taken;
- **apart**: the scrutinee can never match the pattern, because a
  constructor, number or character differs; the next arm is tried;
- **unknown**: the scrutinee is a variable, an unsolved unknown or a call that
  waits; the whole call waits.

An earlier arm is therefore skipped only when it is provably apart from the
scrutinee. `ElemOrSelf t` with `t` unknown waits, and after `t := List Int`
it reduces to `Int`; it never takes the `other` arm early. `if` selects on
`Yes` and `No` the same way.

Reduction has a budget of steps and of nesting outside tail position. A call
in tail position runs in place. Four outcomes are kept apart: a value, a
call that waits, a primitive applied outside its domain (`FLICK-T096`), and
an exhausted budget (`FLICK-T100`). None of them is a proof of inequality.

## Conversion

Two types are equal when, after both sides reduce as far as they can:

1. index data built by constructors are equal component by component;
   constructors are injective, so `3 ~ Succ n` gives `n = 2` and
   `[a, b] ~ [Yes, No]` gives `a = Yes` and `b = No`;
2. ordinary types compare as before; `List a ~ List b` still gives `a ~ b`;
3. a call that waits is equal to a type only if the two are the same call
   with the same arguments. Otherwise the equality is an **obligation**: it
   is kept and decided again once its unknowns are solved, and one still
   undecided at the end of the definition is `FLICK-T101`.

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
reaches the model is a translation gap.

## Compiling

Types reach the IR reduced. A value whose own type still waits on a call,
such as `pick : ElemOrSelf t -> t -> ElemOrSelf t`, checks, but is not
compiled yet (`FLICK-P012`): its runtime type depends on the call, and
erasing calls before the IR is #1368.

## Applicable and matchable arrows

A type constructor's kind `k → l` (`Kind::Arrow`) is matchable: `Option a`
can be taken apart into `Option` and `a`. A type-level function has an
applicable arrow (`Kind::Fun`): it can be applied, not taken apart. Every
arrow of a `type let` signature, parameter and `fun` is applicable. A
matchable arrow may stand where an applicable one is expected, never the
other way, and an arrow's parameter is compared the other way round. So
`Map Option xs` is accepted, while `type let Wrap f = Box f`, where `Box`
matches its parameter in `f Int`, is `FLICK-T102`. A transparent alias of a
constructor keeps the constructor's kind.

## Variance, positivity and regions

A field that is a type-level call has the variance of what it reduces to:
`Neg a` with `type let Neg a = a -> Unit` places `a` negatively, as the
field `a -> Unit` does, and `Elems a = List a` lets `a` move as in `List a`.
A call that waits gives no evidence: every parameter it may hide is
invariant. A recursive kind uses itself only strictly positively, also
through the parameter of another kind (`FLICK-T098`).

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

## What checks what

| Property | Checked by |
| --- | --- |
| Ordered arms, apartness and waiting | `tests/check/pass/types/type_eval.fl`, `type_conversion.fl`; the model checks `type_eval.fl` (`flick-model/tests/model/type_lets.rs`) |
| Both substitutions into one open call agree with the compiler | `flick-model/tests/model/type_lets.rs` |
| No decomposition of a call in unification, GADT and class search | `tests/check/{pass,fail}/types/type_conversion.fl` |
| Capture-free substitution, lazy arguments, budget and domain errors | `tests/check/{pass,fail}/types/type_eval.fl` (implementation only) |
| Applicable and matchable arrows | `tests/check/fail/types/type_conversion.fl` (implementation only) |
| Variance and region escape through calls and closures | `tests/check/{pass,fail}/types/type_safety.fl` (implementation only) |
