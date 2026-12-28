# RFC — Opt-in dependent types and computational paths in Flick

| Status | Class | Source baseline |
| --- | --- | --- |
| Proposed · [#2614](https://github.com/bondiano/flick-lang/issues/2614) | Language and kernel architecture | [`dceb37618`](https://github.com/bondiano/flick-lang/tree/dceb3761875369850db1cf385c511904a4c06b80) |

[Kernel contract](#kernel-contract) · [Path induction](#transport-composition-and-j) ·
[Univalence](#computational-univalence) · [List.map](#proving-that-map-preserves-length) ·
[Implementation plan](#implementation-plan) · [Acceptance criteria](#acceptance-criteria)

## Problem

Extracting `List.map (* 2)` into a helper can make a checked read fail.
The [direct call](../../tests/check/pass/types/length_kept.fl) keeps a
length fact. The [helper](../../tests/check/fail/types/length_lost_fail.fl#L17)
loses it because [`preserving`](../../flick-core/src/types/proofs/lengths.rs#L26)
recognizes three library operations by name. A library author has no way to
supply the missing fact for their own function.

There is a second problem with making equality a type. Two paths from
`Bool` to `Bool` in a universe can act differently on `true`. A kernel that
identifies every such path, or a compiler that erases the choice of path,
cannot implement that distinction later without breaking existing programs.

## Proposal

Keep ordinary inference and add a small, separately checked total calculus.
Let libraries export **checked postconditions** from this calculus. A caller
can use one without changing the result type, supplying proof arguments or
running a theorem prover.

**Choose the meaning of paths before shipping the first dependent API.**
Use a primitive dependent path `PathP`, derive homogeneous `Path` and path
induction `J`, and give `J` a computation law witnessed by a path. Run
Boolean negation through real universe transport in the *same kernel*
before freezing its term language or accepting evidence in `flick check`.
The compatibility test is that adding univalence keeps existing terms,
their conversion rules and their erasure classifications valid.

This is a candidate design for the small-kernel option in
[research RFC #2420](https://github.com/bondiano/flick-lang/issues/2420).
Its [foundations](https://github.com/bondiano/flick-lang/issues/2421),
[Bool and Vec experiments](https://github.com/bondiano/flick-lang/issues/2422)
and [adoption decision](https://github.com/bondiano/flick-lang/issues/2433)
remain independent evidence. The prototype can stop at an external comparison.
Production adoption requires a positive decision for that scope and review
of this proposal. Nothing here changes the current language or proof contract.

### What a caller sees

The following is target syntax. All code blocks in this RFC are design
examples or kernel notation. `certify` and `by` are contextual in a new
clause, subject to the [syntax freeze](https://github.com/bondiano/flick-lang/issues/944).

```text
doubled : List Int -> List Int
let doubled xs
where
  certify (fun ys -> Path Int (List.length ys) (List.length xs)) by auto
=
  List.map (* 2) xs

pick : Int -> List Int -> Int
let pick i xs =
  let ys = doubled xs
  if i >= 0 && i < List.length xs then List.get_proven i ys else 0
```

`doubled` still returns a list. A client sees the same arrow, dictionary
parameters, effects and ABI. The extra clause asks the compiler to construct
and check a term proving the property of the returned value. Replacing
`map` with `filter (> 0)` must fail at the clause. Input `[0]` distinguishes
the two bodies. Without the clause, a separately compiled caller still
needs to check the length of `ys`.

### Ordinary inference and dependent checking

1. Infer ordinary expressions as today, including let-generalization,
   overload resolution, rows, regions, captures and ownership. Finish the
   scheme before checking a postcondition. A proof cannot select another
   instance, add an effect, consume an argument again or change that scheme.
2. Enter dependent checking through an explicit dependent signature, a
   certified clause or an application of an already checked dependent
   declaration. In the total fragment, `(x : A) -> B x` binds a term in the
   result type and `Σ (x : A). B x` packages a witness and a dependent result.
   For example, `replicate : (n : Nat) -> a -> Vec n a` gives
   `replicate 3 true : Vec 3 Bool`. Existing static index kinds retain their
   own rules. A bridge must relate a logical natural to a static index.
3. Synthesize the head type, insert implicit arguments from its telescope,
   check arguments left to right and substitute them into the codomain.
   Check lambdas and dependent matches against an expected type. Solve
   scoped pattern metavariables using arguments and expected types. Request
   an annotation at an ambiguous argument or motive. Never guess an inverse
   to an index function or a path between equivalent types.
4. After ordinary calls resolve, instantiate certified facts at immutable
   value bindings. Within one body, compose facts through local value aliases
   and direct calls. Stop at every uncertified function boundary, including
   a helper in the same module. `certify … by auto` checks the wrapper's
   body once using local facts, checked call summaries, conversion and
   bounded equality composition. It emits an explicit derivation for replay.
   Failure leaves a goal with its endpoints and source span.

This uses [bidirectional checking](https://davidchristiansen.dk/tutorials/nbe/)
in a restricted fragment. The goal for existing source is identical inferred
schemes and diagnostics. There is no claim of principal types for arbitrary
dependent programs.

## Equality and the trusted boundary

| Judgment or value | What can use it |
| --- | --- |
| `x == y` | Runtime comparison. Even signed zeros can compare equal and have distinct observations. |
| `same_type`, static conversion | Existing [type-level computation](../formal/type-level.md) and its certificates. |
| [`TypeEq a b`](../../packages/core/src/TypeEq.fl) | A GADT witness for ordinary type refinement and `cast`. |
| Legacy `equal`, `holds`, `funext` | [λPT certificates](../formal/proofs.md) for a logical relation over admitted total terms. |
| `t ≡ u : A` | Judgmental conversion in the dependent kernel, decided by computation under a context. |
| `p : Path A x y` | A term whose type records the carrier and both endpoints. It supports explicit dependent transport. |

Keep all six judgments distinct. The internal
[`Proof a`](../../flick-core/src/types/proof_decls.rs#L152) indexes a
certificate by the carrier. Its [equation](../../flick-core/src/logic/mod.rs#L185)
stores the sides separately. Consequently, a legacy premise written
`h : equal p q` gives no general translation to a higher path. Forming
`Path (Path A x y) p q` requires **both** terms to check at `Path A x y`.
For example, loops at `true` and `false` fail this formation rule.
Existing proof syntax retains its meaning. Use explicit `Path` at the new
boundary. A path never adds a conversion rule, a `TypeEq` witness or a
dictionary equation.

### Two kinds of type information

The new calculus has predicative, non-cumulative universes
`U ℓ : U (ℓ+1)` with explicit lifting. A member is a **fibrant** type,
meaning the kernel supplies transport and composition for its families.
Use Russell-style notation, so a member can itself be used as a type.
Π and Σ take the maximum of the domain and codomain levels. Levels are
static and distinct from terms and dimensions.

Flick's ordinary `Type` admits [inspection of nominal heads](../../tests/check/pass/types/type_conversion.fl#L30).
Importing arbitrary `type let` functions as families over `U` would be
unsound. Suppose a typecase sends `Bool` to `Unit` and an equivalent
two-constructor `Two` to `Empty`. Transporting `()` along the equivalence
would inhabit `Empty`. Reject the family at admission. Require a checked
interpretation for every imported type and operation. An ordinary list can
expose its length even when its elements have no such interpretation.

Start with pure total data, Π, Σ, paths and explicitly admitted inductive
families. Definitions terminate by structural descent. Check strict
positivity, coverage, dependent motives and the computation of eliminators
under dimension substitution. A new fibrant former requires transport and
composition rules before admission. Opaque symbols stay neutral. Effects,
general recursion, arbitrary foreign calls, runtime typecase, mutable cells,
resources, row inspection and layout observations stay outside conversion.
No transport changes authority, creates a region witness or casts a foreign
handle.

## Kernel contract

Use the **De Morgan** presentation with generalized transport and homogeneous
composition from [Cubical Agda](https://doi.org/10.1017/S0956796821000034),
including its dedicated universe composition. Follow the
[split of composition into two operations](https://arxiv.org/pdf/1802.01170#page=18).
The following rules fix the interface that an implementation must preserve.
The complete reduction tables and metatheory are phase deliverables.

**Make phase 2 an extension of phase 1.** Represent term, dimension and
level variables separately. Give the evaluator access
to the family and both boundaries of a path application, and to the extent
or partial system of a transport or composition. A blocked computation must
support substitution and restriction without calling the elaborator again.
Store `Path`, `refl`, `J`, `Jβ` and `ua` as checked definitions over this
interface. No primitive eliminator, rewrite hook or serialized shortcut for
them is needed. Phase 2 adds universe and Glue forms and their computation
to this evaluator. It must leave the representation and typing of existing
paths and motives intact.

### Dimensions, faces and conversion

Write `Ψ | Γ | φ ⊢ t : A` for dimension names, typed terms and a face
restriction. Track use of erased variables separately. Dimensions range
over the free De Morgan algebra on `Ψ` with `0`, `1`, `∧`, `∨` and `~`.
Dimension abstraction and application have their own binders and
substitution. The interval has no ordinary case split and no code in `U`.
Neither `i ∨ ~i ≡ 1` nor exhaustive coverage by the two endpoints holds.

Faces are joins and meets of endpoint constraints, with contradictory
constraints on a name giving the empty face. Check a partial system on its
declared cover, check agreement by conversion on every overlap, and restrict
terms and types together. Weakening, term substitution, dimension
substitution (including diagonals and connections) and face restriction
must preserve typing and computed boundaries. Re-evaluate a blocked term
when a substitution makes its face total.

Use typed conversion with normal forms and neutral terms. Compare at the
expected type under the current restriction. Include β and η for functions,
pairs and paths, projection and constructor computation, and unfolding of
admitted transparent definitions. Preserve face and endpoint data when
quoting neutrals. A cache entry depends on the calculus version, environment,
transparency, binders and face. Exhaustion, an unresolved metavariable and
a failed conversion have distinct outcomes. None proves path inequality.

### PathP is primitive

For fresh `i`, let `A(i) : U ℓ`, `a₀ : A(0)` and `a₁ : A(1)`.

```text
PathP (i. A(i)) a₀ a₁ : U ℓ
Path A x y             := PathP (i. A) x y

⟨i⟩ t : PathP (i. A(i)) a₀ a₁
    if t : A(i), t[0/i] ≡ a₀ and t[1/i] ≡ a₁
p @ r : A(r)     if p : PathP (i. A(i)) a₀ a₁

(⟨i⟩ t) @ r ≡ t[r/i]        ⟨i⟩ (p @ i) ≡ p   (i fresh for p)
p @ 0 ≡ a₀                   p @ 1 ≡ a₁
```

The endpoint equations hold for an unknown `p`. A suspended application
must retain or recover the family and both endpoints. There is no unique
constructor tag to inspect. Ordinary path operations are checked definitions.

```text
refl x    := ⟨i⟩ x
sym p     := ⟨i⟩ p @ ~i
cong f p  := ⟨i⟩ f (p @ i)
funExt h  := ⟨i⟩ λ x. (h x) @ i
```

### Transport, composition and J

`transp (i. A(i)) r u : A(1)` takes `u : A(0)`. The extent `r` is
independent of `i`. On the face `r = 1`, check `A(i) ≡ A(0)` for the
whole line and reduce the result to `u`. At extent zero the operation
computes by the type family. A neutral constant family can remain stuck.

`hcomp A [φ ↦ (j. u(j))] b : A` fills a box in a fixed type. Check
`b : A` and `u(0) ≡ b` on `φ`. The output restricts to `u(1)` on
that face. There is no general reduction to the base on an empty cover.
For paths `p : Path A x y` and `q : Path A y z`, composition has the
following definition. Its side conditions use both endpoints of `p`.

```text
p ∙ q := ⟨i⟩ hcomp A [(i = 0) ↦ (j. x), (i = 1) ↦ (j. q @ j)] (p @ i)
transport P p u := transp (i. P (p @ i)) 0 u
coe p u         := transp (i. p @ i) 0 u
```

**Derive based path induction.** Fix `A : U ℓ` and `x : A`. The motive
may depend on the moving endpoint and the path itself.

```text
C : (y : A) → Path A x y → U m
d : C x (refl x)
J C d : (y : A) → (p : Path A x y) → C y p

J C d y p := transp (i. C (p @ i) (⟨j⟩ p @ (i ∧ j))) 0 d

Jβ C d : Path (C x (refl x)) (J C d x (refl x)) d
Jβ C d := ⟨k⟩ transp (i. C x (refl x)) k d
```

At `i = 0` the prefix of `p` is constant at `x`. At `i = 1` it is
`p` by path η. In `Jβ`, the endpoint at zero unfolds the definition of
`J`. The endpoint at one uses the extent rule. Thus the general β law
is a **path**. With neutral `C` and `d`, conversion must not identify
`J C d x (refl x)` with `d`. A closed instance can compute further.
See the [transport rules](https://agda.readthedocs.io/en/latest/language/cubical.html#transport)
and [checked derivation of J](https://agda.github.io/cubical/Cubical.Foundations.Prelude.html).

The following pair of tests distinguishes path induction from axiom K.
In the first, the point and the path to it can move together.

```text
Based x := Σ (y : A). Path A x y
shrink : (y : A) → (p : Path A x y) →
         Path (Based x) (x, refl x) (y, p)
shrink := J (λ y p. Path (Based x) (x, refl x) (y, p)) (refl (x, refl x))

K : (p : Path A x x) → Path (Path A x x) (refl x) p
```

`shrink` checks. Trying the same derivation for `K` fixes the endpoint
at `x` before induction. For a varying `y`, the proposed motive would
compare `refl x` and `p : Path A x y` in different types. In the universe,
applying such a `K` to the path induced by Boolean negation would identify
`true` and `false`.

Initially expose explicit `J`. Any later pattern sugar must elaborate to a
checked motive over varying `y, p`. Reject a general `match p with Refl`
on `p : Path A x x` that would derive `K`. Neither global uniqueness of
identity proofs nor proof irrelevance is a conversion rule. A separate
identity type with strict computation could be studied later, as in
[CCHM §9.1](https://arxiv.org/pdf/1611.02108#page=24).

### Computational univalence

An equivalence is a function whose fibers are contractible. A contraction
gives a center and a path from it to every point. Quantify the source and
target levels independently.

```text
isContr : (X : U i) → U i
isContr X := Σ (c : X). (z : X) → Path X c z

isEquiv : {X : U i} → {Y : U j} → (X → Y) → U (max i j)
isEquiv f := (y : Y) → isContr (Σ (x : X). Path Y (f x) y)

Equiv : (X : U i) → (Y : U j) → U (max i j)
Equiv X Y := Σ (f : X → Y). isEquiv f
```

For `A, B : U ℓ`, the domain of `pathToEquiv` lives in `U (ℓ+1)` and
its codomain in `U ℓ`. This is why `isEquiv` needs the two levels.

```text
pathToEquiv : Path (U ℓ) A B → Equiv A B
univalence  : isEquiv pathToEquiv
ua          : Equiv A B → Path (U ℓ) A B
```

The forward map of `pathToEquiv p` is `coe p`. Path induction and the
constant transport law justify its equivalence. Prove `univalence` in the
calculus and identify `ua` as its inverse, checking both inverse laws.
Merely declaring a function of type `ua` would leave computation unspecified.

Use [Glue](https://agda.readthedocs.io/en/latest/language/cubical.html#glue-types)
to construct the line. `Glue B [φ ↦ (T,e)]` restricts to `T` on `φ`,
where `e : Equiv T B`. Its map to `B` restricts to `e.forward` there.

```text
ua e := ⟨i⟩ Glue B [(i = 0) ↦ (A, e), (i = 1) ↦ (B, idEquiv B)]
uaβ e a : Path B (coe (ua e) a) (e.forward a)
```

The endpoints compute by conversion. The general `uaβ` law is a path.
In particular, computation may leave constant transport in the target.
Require the following **closed computations** in the kernel, with a
transparent equivalence `neg` built from Boolean negation and its inverse.

```text
keep := ua (idEquiv Bool)       flip := ua neg
coe keep true  ⇓ true           coe flip true  ⇓ false
transport List flip [true, false]             ⇓ [false, true]
transport List (flip ∙ flip) [true, false]    ⇓ [true, false]
```

The same test gives a genuinely dependent path. For `p : Path (U ℓ) A B`
and `a : A`, fill along the line of types up to the current dimension.

```text
lift p a : PathP (i. p @ i) a (coe p a)
lift p a := ⟨i⟩ transp (j. p @ (i ∧ j)) (~i) a

lift flip true : PathP (i. flip @ i) true false
```

At zero the extent is one and the line is constant. At one the extent is
zero and the result is `coe p a`. The last line requires the closed Boolean
computation above. A constant `⟨i⟩ true` fails at this type even though
both endpoint types are `Bool`.

Also check `Path (Path (U 0) Bool Bool) (flip ∙ flip) (refl Bool)` by
the equivalence laws. A proof that `keep` and `flip` differ follows by
applying a hypothetical path to `λ p. coe p true` and separating the two
Boolean constructors. Both tests exercise the identity of paths with
identical endpoints. Do not compare paths by sampling endpoints.

### What must be designed together

Before accepting a calculus version, the kernel, executable model and Lean
specification need a shared inventory of the following rules. Every row
needs typing, reduction, restriction to faces, behavior on neutrals and a
substitution test. Unsupported forms cannot enter a certificate.

| Former | Required computation or check |
| --- | --- |
| Π and Σ | Transport arguments backwards and results forwards in the dependent codomain. For pairs, transport the second component over the line of first components. |
| `PathP` | Compose with both endpoint faces. Test a varying family and a square whose corners must agree. |
| `U ℓ` | Give universe composition its own representation and computation on its boundary, including transport through the resulting type. |
| `Glue` | Check partial equivalences, `glue` and `unglue` compatibility, their β/η and face rules, and composition and transport with changing faces. |
| Bool, Nat, List, Vec | Give each admitted former its constructor and elimination rules under transport and composition. Test matching after transport at changed indices. |

This rules out a prototype that succeeds by recognizing the syntax
`coe (ua e)` alone. An opaque path must stay neutral until instantiated,
and paths built by abstraction, application and composition use the same
evaluator. Pin the exact rule inventory before coding the corresponding
reductions. [Huber's canonicity result](https://arxiv.org/abs/1607.04156)
covers a specified operational semantics. [Sterling and Angiuli's
normalization theorem](https://arxiv.org/abs/2101.11479) concerns Cartesian
cubical type theory. Establish the correspondence or discharge the remaining
obligations for this calculus separately.

## Proving that map preserves length

### A mathematical list

For structurally recursive `map` and `len` over pure total data, the
proof is ordinary library code. `len` returns a mathematical natural.

```text
map f []        := []
map f (x :: xs) := f x :: map f xs
len []          := 0
len (x :: xs)   := succ (len xs)

lengthMap : (f : A → B) → (xs : List A) →
            Path Nat (len (map f xs)) (len xs)
lengthMap f []        := refl 0
lengthMap f (x :: xs) := cong succ (lengthMap f xs)
```

In the second branch both endpoints reduce to successors. The recursive
call connects their predecessors. This checks using constructor reduction
and path application alone. A separate library theorem connects this example
to univalence. For `p : Path (U ℓ) A B`, prove

```text
Path (List B) (transport List p xs) (map (coe p) xs)
```

Use `J` on `p`. At reflexivity use the constant transport path on the list
and on each element, then induction on `xs`. Substituting `ua e` and using
`uaβ` gives the result for `map e.forward`. The length theorem applies to
arbitrary total functions, including functions that lose information.

### The implementation in Flick

The [pure body](../../packages/std/src/List.fl#L151) uses
[`initialize`](../../packages/std/src/List/Core.fl#L370) on a dense array.
[`List.length`](../../packages/std/src/List/Core.fl#L307) returns a
[32-bit `Int`](../src/content/docs/spec/index.md).
The [existing Lean lemma](../../formal/Formal/Refine/Order.lean#L42)
concerns mathematical lists. Three separate obligations connect code to a
fact that a caller can use.

1. **Specify the observations.** Interpret machine lengths as representable
   nonnegative integers. Establish zero for the empty list and the link to
   logical size on every admitted input. Reject a missing range argument
   or a proof relying on unbounded arithmetic across overflow.
2. **Check the body.** For every admitted `n ≥ 0`, a successful
   `initialize n g` returns a list of length `n`. The empty branch uses
   zero. In the nonempty branch instantiate this contract at the input
   length. The elements chosen by `g` are irrelevant to this claim. This
   reasoning makes no claim about element correctness.
3. **Account for the implementation selected at each call.** The public
   `map` has a foreign effectful implementation, the `@pure_impl` selection
   and native overrides. Require a reviewed primitive specification and a checked
   correspondence or explicit trusted assumption for each active primitive
   and replacement. Record that boundary with the evidence. A proof for
   the pure body alone cannot authorize another implementation.

The interface between program evaluation and the kernel needs its own
soundness lemma. Here `size32` is a checked observation of an immutable
list in a program state, and `Returns` records a successful evaluation of
the selected implementation.

```text
Returns(σ, map f xs, σ′, ys)
  ⇒ Path Int (size32 σ′ ys) (size32 σ xs)
```

In the clause, `List.length xs` denotes the symbolic pre-state observation
and `List.length ys` the post-state observation. Check their interpretation,
signed comparisons and the evidence family `InBounds` against the runtime
semantics before consuming a fact. An error, cancellation or divergence
supplies no result fact. Never execute a callback for checking, duplicate
the call or read an already consumed linear input. No totality claim about
the callback follows from successful return.

### From a checked fact to a read

For `pick`, let `InBounds i n` express the two bounds as a type of
evidence. The branch supplies `h : InBounds i (length xs)`. The certificate
supplies `p : Path Int (length ys) (length xs)`. Reverse the path to move
the original index evidence to the output.

```text
transport (λ n. InBounds i n) (sym p) h : InBounds i (length ys)
```

Implement this as an explicit checked equality substitution into the
existing [bounds obligation](../../flick-core/src/types/proofs/bounds.rs#L131).
It changes the evidence for the bound, never the identity of the collection
read. Keep [the runtime check and optimization conditions](../formal/refinements.md#8-reads-that-are-proven)
intact. Generalize the consumer to equalities on admitted observations.
Remove a producer from `preserving` only after all of its current cases have
equivalent coverage. `reverse` and `sort` need their own evidence.

## Checking, replay and erasure

**Mandatory evidence.** Today's [function contracts](../../flick-core/src/types/contracts.rs)
can [run despite a false postcondition](../../tests/run/codegen/contract_runs_nowhere.fl).
Keep `ensure` and optional proof modules unchanged. A new `certify` clause
must pass kernel checking when compiling its definition and before any
consumer relies on it, including builds without the optional contracts
solver and browser checking. Where replay is unavailable report unsupported
evidence. A missing proof, an editor hole, a cycle through the clause being
proved or a cached success flag cannot discharge an obligation.

**Separate compilation.** Generate the expected claim from the resolved,
typed definition and its call convention independently of the submitted
term. Version the calculus and the interface section. Bind the claim,
checked term and dependency closure to the subject, arguments, effects,
selected dictionaries and implementations, primitive assumptions, unfolding
policy and rules used. Include the identities of opaque dependencies and
the bodies of transparent ones. Recheck under the importing environment
before using the fact, following the [certificate replay precedent](../../flick-core/src/ir/lower/proofs/certificates.rs).
Reject a stale subject, mismatched claim, unknown rule version or incomplete
closure. Reuse an old interface only for judgments it actually supports.
Never silently publish private bodies to make replay work.

**Relevance.** Mark uses as erased or computational during elaboration
and recheck the distinction in the kernel. Terms in erased positions may
justify a bound. They cannot control a returned value, branch, allocation,
effect or resource lifetime. Existing [erased GADT witnesses](../../flick-core/src/types/erased.rs)
keep their own rules. A path type alone never implies erasability.

Initially allow cubical computation only inside the checker. A later
execution profile may lower closed computations to verified ordinary
values and supported open transports to checked conversion code. For
example `coe (ua e)` can retain `e.forward` when the required computation
and representation correspondence have been established. If a relevant
path may arrive through a parameter or an opaque module, preserve sufficient
computational evidence or reject the definition. Identity lowering based
only on equal endpoints is invalid. No new IR, VM, FFI or plugin ABI is
assumed by the proof-only profile.

## Implementation plan

Each phase ends in a reviewable result. Phases 0–2 are experiments with
no application-facing syntax. Keep the existing compiler and Lean build
usable without an external cubical toolchain.
Production work requires a recommendation for the small kernel in
[#2433](https://github.com/bondiano/flick-lang/issues/2433) and explicit
acceptance of [#2614](https://github.com/bondiano/flick-lang/issues/2614).

| Phase | Deliverable and ownership | Exit check |
| --- | --- | --- |
| 0. Compare foundations · [#2615](https://github.com/bondiano/flick-lang/issues/2615) | With [#2421](https://github.com/bondiano/flick-lang/issues/2421) and [#2422](https://github.com/bondiano/flick-lang/issues/2422), pin the De Morgan rules, toolchain, library and assumptions. Compare the same Bool and Vec obligations with explicit relations in Lean and the Cartesian alternative. | Reproduce closed evaluation, path proofs, neutral cases and rejected controls separately. Identify the metatheory that applies to each calculus. |
| 1. Check terms · [#2616](https://github.com/bondiano/flick-lang/issues/2616), [#2617](https://github.com/bondiano/flick-lang/issues/2617) | Specify the kernel in `docs/formal`. Add isolated typed syntax and conversion in `flick-core`, an independent checker in `flick-model` and object-language judgments in `formal`. Implement dimensions, faces, Π, Σ, `PathP`, transport and composition. | Check the definitions of `J`, `Jβ` and composition, including open terms. Save a versioned corpus of judgments and expected conversions. Block unsupported universe operations. |
| 2. Compute univalence · [#2618](https://github.com/bondiano/flick-lang/issues/2618), [#2619](https://github.com/bondiano/flick-lang/issues/2619) | Complete universe composition, Glue and Bool in the same evaluator. Derive `pathToEquiv`, `ua` and univalence. Keep every earlier test. | Recheck the phase 1 terms without changing their meaning or introducing new conversions between old terms. Run the Boolean experiments through variables and higher-order calls. Stop before public stabilization if the path contract changes. |
| 3. Admit data and syntax · [#2620](https://github.com/bondiano/flick-lang/issues/2620), [#2621](https://github.com/bondiano/flick-lang/issues/2621) | After the adoption review, implement Nat, List and indexed Vec with dependent elimination. Connect explicit dependent signatures to `flick-syntax`, the checker, formatter, IDE and editor grammars. Add EN/RU examples and diagnostics. | Check `lengthMap`, transport on empty and nonempty Vec, and both List computations. Compare ordinary schemes, effects, ambiguity errors, spans and generated code against the baseline. |
| 4. Certify the boundary · [#2622](https://github.com/bondiano/flick-lang/issues/2622), [#2623](https://github.com/bondiano/flick-lang/issues/2623), [#2624](https://github.com/bondiano/flick-lang/issues/2624) | Prove the successful-return bridge for machine lengths, comparisons and `InBounds`. Add `certify`, replay and versioned interfaces. Cover `initialize`, the pure body and the selected runtime implementations. | Accept the certified `doubled` example across modules with the legacy map rule disabled. Break only the callee body and require fresh evidence. Keep unchecked contracts powerless. |
| 5. Replace the lookup · [#2625](https://github.com/bondiano/flick-lang/issues/2625) | Compare the certificate path to the old checker in parallel on fixtures. Switch [length tracking](../../flick-core/src/types/proofs/lengths.rs) per operation after full coverage. | Preserve existing positive and negative fixtures, including effectful calls and pipes. A same-named user function gains nothing. A certified user function works without a compiler edit. |
| 6. Execute relevant paths · [#2626](https://github.com/bondiano/flick-lang/issues/2626) | Optional separate decision on supported residual programs, IR validation, specialization, ABI and backend coverage. Keep the proof-only profile available. | On every enabled target compare debug and release executions with independent expected results. Deliberately erasing `flip` changes the answer and must fail validation. Reject unsupported escapes. |

Phase 1 may use internal test terms with an explicitly delimited fragment.
Do not treat incomplete reduction rules as axioms. For the phase 2 replay,
load the phase 1 terms directly, without re-elaborating source. Compare
typing, positive and negative conversion judgments, and relevance under
the recorded contexts. A mismatch blocks stabilization. Fix the contract
and rerun both phases before committing to a public format.

A change to conversion, admissible contexts or erasure after stabilization
requires a new calculus version and replay policy. Higher inductive types,
general recursion in conversion and automatic transport of arbitrary Flick
programs are outside this plan.

## Alternatives considered

**Keep only explicit relations and certified summaries.** This is the
control for [the adoption review](https://github.com/bondiano/flick-lang/issues/2433)
and may solve the length problem at lower cost. It leaves
generic computation along a chosen equivalence to library-specific code.
Prefer it if the reuse and safety experiments do not justify a kernel.

**Start with a single-constructor equality GADT and add `ua` later.**
Flick's GADT refinement and erased witnesses would let clients rely on
representation identity. A postulated `ua` would also leave the evaluator
without a computation for negation.

**Give primitive `Path` strict J computation.** Strict identity elimination
can coexist with cubical paths in a separate construction. Making that
equation part of conversion for this `PathP` would exceed the chosen rules
and let proofs depend on a reduction our derived `J` cannot supply.

**Use a Cartesian cubical kernel.** Its normalization results make this a
serious alternative. The displayed `J` uses De Morgan connections, and the
universe computation rules differ. If phase 0 selects Cartesian rules,
revise the derivation and tests before implementing phase 1.

## Acceptance criteria

| Test | Required observation |
| --- | --- |
| Neutral path, diagonal and face substitution | Both endpoints compute. A mismatched boundary, incompatible overlap or illegal transport extent fails. Restricting a neutral can unblock it. |
| Moving versus fixed endpoint | Check a motive that mentions the path, its β path and inverse involution. Reject closing the general β goal by `refl`, generic K, mixed endpoints and equality reflection. |
| Universe isolation | Reject `U ℓ : U ℓ`, the typecase counterexample, a path-to-`TypeEq` cast and a transported capability. |
| Evidence and authority | Reject the wrong dictionary, a substituted primitive, a proof cycle, a changed opaque helper, a forged summary and an unsupported rule version. A timeout produces no fact. |
| Source compatibility | Keep the uncertified wrapper and shortened-list negatives at `FLICK-T142`. Accept the certified wrapper under the same guard. Verify one evaluation, no extra callback and no new unchecked read. |
| Relevance | Erased paths cannot select data. Distinguish identity and negation via a path parameter and a module boundary. Report the checked computation separately from backend execution. |

At each semantic phase update the [model and Lean obligations](../agents/validation.md#formal-gate)
with the implementation. Prove substitution and restriction stability,
type preservation, soundness of conversion and certificate replay, then
preservation of observations under admitted erasures. Give a normalization
and canonicity argument for the supported closed fragment before relying
on its output. Use Lean to describe the object language. Its
[native equality](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Propositional-Equality/#uniqueness-of-equality-proofs)
identifies proofs of a proposition and cannot represent distinct computational
paths directly. Model theorems alone cannot certify Rust or a runtime.

Run the [validation matrix](../agents/validation.md), including `just model`,
`just lean` and the affected compiler and backend suites. Measure clean and
warm builds, incremental edits, memory, interface bytes, term sizes, proof
replay and annotations on identical inputs. Report the cost for ordinary
modules separately. No proof tool invocation or runtime proof allocation
is required of an ordinary program.

## Risks and open decisions

- **Conversion cost.** Face splitting and unfolding can dominate checking.
  Bound work, record where it stopped and keep the result unproved. Choose
  limits from the phase 0 measurements before enabling default checks.
- **Trust in the library boundary.** Decide which primitive specifications
  can be trusted per target and publish their scope. With incomplete
  coverage keep that producer on its current rule. Never turn a failed
  certificate into a successful legacy lookup.
- **Distribution.** Decide whether an opaque package can provide a replayable
  derivation without exposing implementation details. Until then keep its
  unsupported facts private.
- **Execution cost.** Retaining a path through a higher-order call may cost
  more than an explicit conversion. The proof-only release can stand on
  its own if phase 6 lacks a sound, useful lowering.
