---
title: "Proofs"
---

A `proof` states a property of the module's definitions and proves it. The
compiler checks every proof with a small kernel and then erases it: a proof
has no value, runs nowhere and changes nothing in the program. Proofs are
opt-in, and a module without them is compiled as before.

## Proof declarations

```flick
proof rebuilt (v : Option a)
where equal (match v with | None -> None | Some x -> Some x) v =
  match v with
  | None -> refl
  | Some y -> refl

proof same where same_type a a = refl
```

A proof has a name, parameters, a goal after `where` and a proof after `=`.
A parameter is a typed pattern, and its type variables are rigid: the proof
holds for every type, as a signature's variables do. The goal's sides are
ordinary expressions of one type; the proof is an expression built from the
rules below. `proof` is a keyword only at the start of a declaration, and
`equal`, `holds`, `same_type` and the rules are names everywhere else.

## Goals

| Goal | States |
| - | - |
| `equal l r` | `l` and `r`, of one type, are the same value |
| `holds p` | the `Bool` `p` is `true`, as `equal p true` |
| `same_type A B` | the two types are the same type |

A premise such as `(h : equal x y)` lets a proof use `h` as evidence that
`x` equals `y`. To apply a lemma with premises, supply a proof of each one.
Premises may use `equal` or `holds`. A `same_type` premise gives `FLICK-T082`.

```flick
is_some : Option a -> Bool
let is_some = fun
  | Some _ -> true
  | None -> false

proof some_is_some (x : a) where holds (is_some (Some x)) = refl

proof lifted (x : a) (y : a) (h : equal x y)
where equal (Some x) (Some y) = cong (fun z -> Some z) h
```

### Computed indices

The two sides of `same_type` can use
[type-level functions](../syntax/#types-rows-and-kinds). Here the proof
kernel repeats the checker's calculation of `Next 2` and checks each step.
Both sides reduce to `Page 3`, so `refl` proves the goal.

```flick
type Page (n : Nat) = Page

type Next : Nat -> Nat
type let Next n = n + 1

proof third where same_type (Page (Next 2)) (Page 3) = refl
```

Changing the right side to `Page 4` gives `FLICK-T080`. Even identical
sides must be well defined. Subtracting one from zero at kind `Nat` falls
outside the domain of subtraction, so the kernel rejects this goal before
comparing the types.

```flick fail T082
type Page (n : Nat) = Page

type Previous : Nat -> Nat
type let Previous n = n - 1

proof below where same_type (Page (Previous 0)) (Page (Previous 0)) = refl
```

## Rules

| Rule | Proves |
| - | - |
| `refl` | `l = r` when both sides evaluate to the same normal form |
| `symm p` | `r = l` from `p : l = r` |
| `trans m p q` | `l = r` from `p : l = m` and `q : m = r` |
| `cong (fun x -> e) p` | `e[a/x] = e[b/x]` from `p : a = b` |
| `funext (fun x -> p)` | `f = g` from `p : f x = g x` for every `x` |
| `match v with …` | the goal in each case of a parameter `v`, one arm per constructor |
| a premise `h` | its goal |
| `let h = p` then a proof | the proof, with `h` a proof of what `p` proves |
| a lemma `name args` | an earlier proof's goal at `args`, its premises proved |

```flick
proof back (x : a) (y : a) (h : equal x y) where equal y x = symm h

proof eta (f : a -> b) where equal (fun x -> f x) f = funext (fun y -> refl)

proof through (x : a) (y : a) (z : a) (p : equal x y) (q : equal y z)
where equal x z = trans y p q
```

A `match` in a proof splits a parameter: each arm proves the goal with the
parameter replaced by the arm's pattern, and a missing arm is `FLICK-T009`,
as in any `match`.

## Definitions and lemmas

A proof sees the bodies of the definitions it names, of the module's own,
of the modules it imports and of the core instances, and unfolds them as it
evaluates. A method is the one of the instance its constraint resolves to.

```flick
twice : (a -> a) -> a -> a
let twice f x = f (f x)

proof unfolded (f : a -> a) (x : a) where equal (twice f x) (f (f x)) = refl

proof twice_identity (x : a)
where equal (twice identity x) x = trans (identity (identity x)) (unfolded identity x) refl

proof right_identity (v : Option a)
where equal (flat_map pure v) v =
  match v with
  | None -> refl
  | Some x -> refl
```

A proof checked before is a lemma of the later ones, and a proof module's
proofs are lemmas of the modules that import it, as `M.name`. A lemma takes a
value of its type for each parameter and a proof of each premise; an argument
of another type is refused with `FLICK-T003`. A lemma proves its goal about
exactly the definitions it names: `unfolded identity x` proves
`twice identity x = identity (identity x)`, not `twice identity x = x`, so
`trans` adds the step that unfolds `identity`.

## Lists and induction

A `match` of a list parameter has two arms, `[]` and `[x, ...rest]`. In the
second one the proof may use itself, by its own name, at `rest`: that is
induction on the list, and the kernel checks that every use is at a shorter
one. The other arguments are free. `cong` carries what the proof says of
`rest` under the first element.

```flick
append : List a -> List a -> List a
let append xs ys =
  match xs with
  | [] -> ys
  | [x, ...rest] -> [x] ++ append rest ys

proof append_empty (xs : List a) where equal (append xs []) xs =
  match xs with
  | [] -> refl
  | [x, ...rest] -> cong (fun tail -> [x] ++ tail) (append_empty rest)

proof append_associative (xs : List a) (ys : List a) (zs : List a)
where equal (append (append xs ys) zs) (append xs (append ys zs)) =
  match xs with
  | [] -> refl
  | [x, ...rest] -> cong (fun tail -> [x] ++ tail) (append_associative rest ys zs)
```

A use at the list itself, at a longer one or at the rest of another
parameter proves nothing, and is `FLICK-T083`:

```flick fail T083
proof circular (xs : List a) where equal xs [] =
  match xs with
  | [] -> refl
  | [_, ..._] -> circular xs
```

A definition that calls itself is unfolded in the same case: one of its
parameters is a list, and each call passes there the `rest` that a `match`
of that parameter gave. The kernel reads this from the body; no annotation
says it. Two functions that call each other, or a call at `drop 1 rest`, stay
outside the domain. So does `++` after a list that is not written out, as in
`xs ++ ys`: a proof needs a function like `append` above.

## The domain

A proof is about the values of `PureTotalV1`: pure, total functions over
`Bool`, data types that do not contain themselves, lists, tuples and
functions. A statement that names something else is outside the domain,
`FLICK-T082`, and the proof is not checked: other recursion and recursive
types, foreign code, effects, primitive operations such as `+` on `Int`,
records, and a method or definition that takes dictionaries.

```flick fail T082
proof add_zero (x : Int) where equal (x + 0) x = refl
```

```flick fail T082
interleave : List a -> List a -> List a
let interleave xs ys =
  match xs with
  | [] -> ys
  | [x, ...rest] -> [x] ++ interleave ys rest

proof nothing_first (ys : List Int) where equal (interleave [] ys) ys = refl
```

Total means that a proof says nothing of a function that fails or loops: a
law proved of `Option` holds for every total function, and the program is
free to call a function that is not.

## Failures

| Code | The proof |
| - | - |
| `FLICK-T080` | is false: the two sides are different values |
| `FLICK-T081` | does not close its goal; the message shows what is left |
| `FLICK-T082` | names something outside the domain |
| `FLICK-T083` | is no valid certificate, as a bundle without a lemma for a law |
| `FLICK-T084` | needs more steps than the kernel's budget allows |

```flick fail T080
proof never (x : a) where equal (Some x) None = refl
```

```flick fail T081
proof constant (f : Bool -> Bool) where equal (f true) (f false) = refl
```

A proof is checked only in a module that has no other errors, and its
diagnostics are those of the module it is in.

## Laws and bundles

A class states its laws with `law` members: a law is a statement that every
instance should satisfy, typed as a default method is, with no proof. The
compiler erases it.

```flick
class Wrap (f : Type -> Type) =
  wrap : a -> f a
  unwrap : f a -> a
  law round (x : a) where equal (unwrap (wrap x : f a)) x
```

`Functor`, `Applicative` and `Monad` state their laws in the core. A proof
whose goal is `lawful C T` is a bundle: it proves the laws of `C`, and of
each of its superclasses, of the instance `C T` resolves to. Its body is a
record that names, for each law, a lemma proved before; the laws of a
superclass are a record in that superclass's field, as in a dictionary.

```flick
type Box a = Box a

instance Functor Box =
  let map = fun
    | f, Box x -> Box (f x)

proof box_identity (v : Box a)
where equal (map (fun x -> x) v) v =
  match v with
  | Box x -> refl

proof box_composition (g : b -> c) (h : a -> b) (v : Box a)
where equal (map (fun x -> g (h x)) v) (map g (map h v)) =
  match v with
  | Box x -> refl

proof box where lawful Functor Box = {
  identity = box_identity
  composition = box_composition
}
```

Each law is read at the bundle's dictionary and types, and its lemma must
state exactly that law: the same parameters, of the same types, and the
law's sides with that instance's methods. A lemma of another function, type
or dictionary proves nothing of the instance, and a field missing for a law
is `FLICK-T083`.

```flick fail T083
type Box a = Box a

instance Functor Box =
  let map = fun
    | f, Box x -> Box (f x)

proof box_identity (v : Box a)
where equal (map (fun x -> x) v) v =
  match v with
  | Box x -> refl

proof box where lawful Functor Box = { identity = box_identity }
```

A broken instance gets no bundle, because its laws have no lemmas: a `map`
that drops every value fails `identity` itself.

```flick fail T080
type Bag a = Empty | Full a

instance Functor Bag =
  let map _ _ = Empty

proof bag_identity (v : Bag a)
where equal (map (fun x -> x) v) v =
  match v with
  | Empty -> refl
  | Full x -> refl
```

### Named dictionaries

`lawful C T from d` certifies the dictionary that the top-level value `d`
holds, instead of an instance. Each law is read at the fields that
dictionary has. The compiler follows the definition of `d` to the
`C.dictionary { … }` that builds it, through an alias of another value, a
function that builds the dictionary, and the `let`s on the way. It then
puts that dictionary's methods and superclass fields in place of the
class's, so a lemma states the law of those fields.

```flick
class KeyEq a =
  key_eq : a -> a -> Bool
  law reflexive (x : a) where holds (key_eq x x)

class KeyEq a => KeyHash a =
  key_hash : a -> Bool
  law respects (x : a) (y : a) (same : holds (key_eq x y))
  where equal (key_hash x) (key_hash y)

all_equal : Bool -> Bool -> Bool
let all_equal _ _ = true

constant_hash : Bool -> Bool
let constant_hash _ = false

equality : KeyEq.Dict Bool
let equality = KeyEq.dictionary { key_eq = all_equal }

mk : KeyEq.Dict Bool -> (Bool -> Bool) -> KeyHash.Dict Bool
let mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }

good : KeyHash.Dict Bool
let good = mk equality constant_hash

proof all_reflexive (x : Bool)
where holds (all_equal x x) = refl

proof constant_respects
  (x : Bool) (y : Bool) (same : holds (all_equal x y))
where equal (constant_hash x) (constant_hash y) = refl

proof good_laws where lawful KeyHash Bool from good = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}
```

The certificate is about the fields, not the builder or the class head:
with `mk equality identity` the lemma of `constant_hash` proves nothing, and
`respects` is false of `identity` at `true` and `false`. A superclass whose
`key_eq` answers `false` fails `reflexive`, whatever the hash.

```flick fail T081
# class KeyEq a =
#   key_eq : a -> a -> Bool
#   law reflexive (x : a) where holds (key_eq x x)
#
# class KeyEq a => KeyHash a =
#   key_hash : a -> Bool
#   law respects (x : a) (y : a) (same : holds (key_eq x y))
#   where equal (key_hash x) (key_hash y)
#
# all_equal : Bool -> Bool -> Bool
# let all_equal _ _ = true
#
# constant_hash : Bool -> Bool
# let constant_hash _ = false
#
# equality : KeyEq.Dict Bool
# let equality = KeyEq.dictionary { key_eq = all_equal }
#
# mk : KeyEq.Dict Bool -> (Bool -> Bool) -> KeyHash.Dict Bool
# let mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }
#
# proof all_reflexive (x : Bool)
# where holds (all_equal x x) = refl
#
# proof constant_respects
#   (x : Bool) (y : Bool) (same : holds (all_equal x y))
# where equal (constant_hash x) (constant_hash y) = refl

by_identity : KeyHash.Dict Bool
let by_identity = mk equality identity

proof identity_laws where lawful KeyHash Bool from by_identity = {
  KeyEq = { reflexive = all_reflexive }
  respects = constant_respects
}
```

A dictionary with no definition to read is outside the domain
(`FLICK-T082`): a parameter, a call written in the goal, or foreign code.
Name the dictionary first, as `good` above. The module is checked again on
every run, so an edit of a definition the bundle reads is checked again.
A [module contract](../modules/#module-contracts-and-parameterized-modules)
can ask for a dictionary together with its certificate, as
`proof name where lawful C T from value`.

## Function contracts

`require` sets the range of allowed withdrawals. `ensure` says that the
remaining balance is nonnegative and that adding the withdrawal back
gives the original balance.

```flick
withdraw : Int -> Int -> Int
let withdraw balance amount
where
  require (0 <= amount && amount <= balance)
  ensure (fun remaining -> 0 <= remaining && remaining + amount == balance)
=
  balance - amount
```

During ordinary compilation, including in the playground, Flick checks
direct calls to functions in the same module when all arguments are
supplied. If the compiler can evaluate `require` to `false`, it rejects
the call with [FLICK-T148](../errors/flick-t148/). This works even in
a `main` with no contract.

| Call | Result |
| --- | --- |
| `withdraw 1000 350` | Accepted. The precondition holds. |
| `withdraw (-1000) 150505` | FLICK-T148. `150505 <= -1000` is false. |
| `withdraw 1000 1500` | FLICK-T148. `1500` exceeds `1000`. |
| `withdraw 1000 (500 + 600)` | FLICK-T148. The amount evaluates to `1100`. |
| `withdraw balance amount` with unknown arguments | Accepted. The compiler cannot tell whether the precondition holds. |
| `withdraw balance amount` in a caller being verified | `flick prove` must establish the precondition at the call. |

Flick can evaluate simple integer and Boolean expressions, including
calls to small pure predicates in the same module. If it cannot evaluate
a precondition, it leaves the call alone. Neither clause runs at runtime.
For user input, guard the call with `if amount >= 0 && amount <= balance`
and handle invalid withdrawals in the `else` branch.

`flick prove` checks `ensure` for every input allowed by `require`.
When verifying a caller, it uses the caller's preconditions and the
conditions on the path to the call to establish the verified callee's
preconditions. If those facts are insufficient, see
[FLICK-T088](../errors/flick-t088/).

Every `+`, `-` and negation in the body must also stay within `Int`, not
only the last result. `x + 1 - 1` gives `x` back for every `x`, but without
`require (x < 2147483647)` it is [FLICK-T089](../errors/flick-t089/).

A clause itself computes over the integers: `x + 1 > x` holds in a clause
at every `x`. A function with a contract takes only `Int`s, so when a clause
calls one, `flick prove` shows that each integer it passes is an `Int`. With
`double (x + 1)` in a clause and nothing that bounds `x`, it reports
[FLICK-T088](../errors/flick-t088/). Add the bound to `require`, here
`x < 2147483647`, or write the clause without the call.

A contract says what a function promises, not whether an edit kept it.
`flick prove --against <rev>` compares a function and its contract with those
of a Git revision; see [checking a refactoring](../../handbook/verified-refactoring/).

## Proof modules and `flick prove`

Proofs may stand beside the definitions in any module, or in proof modules
under `project.proof-dir` (by default `proofs/`). Proof modules import the
project's modules and each other, and no source module imports one.
`flick check`, `build`, `test` and `pack` never read them, so a library's
proofs cost its users nothing; `flick prove` checks them, and the editor
checks one that is open ([cli](../cli/)).

A module with proofs is checked again on every run, so a proof follows an
edit of a body it names even when the signature stays. The core proves the
twelve laws of its `Option` instances in `packages/core/proofs/Laws/Option.fl`
and certifies them with the bundle `lawful Monad Option`.

## What a proof promises

A checked proof promises that its goal holds of the definitions the compiler
read, for every value of the domain. The kernel, its reading of the
compiled definitions, and the compiler and runtimes that run the program
are trusted; [the proof contract](https://github.com/bondiano/flick-lang/blob/main/docs/formal/proofs.md)
gives the rules and the boundary.

For function contracts, Lean proves the rules of the checker sound: when it
accepts a contract, the function meets it for all arguments that `require`
allows, in the program's own 32-bit `Int` arithmetic. A function can rely on
the contract of another only after that one is checked, and never on its own.
The proof is about a model of those rules, not about the compiler's code.
