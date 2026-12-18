---
title: "FLICK-T115"
---

A constructor of a GADT may hold class evidence: `| (forall a. Eq a => Eq (f a)) => K … : T f`
stores a dictionary in each value it builds, and a `match` arm on `K` uses
it. The arm cannot see where the value was built, so that evidence may
differ from other evidence for the same constraint, such as an assumption
of the signature or an instance. When both serve one constraint, the
compiler does not choose between them and reports this error.

```flick fail T115
module App.HeldConflict exposing (..)

type Carrier (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => Carrier (f Int) : Carrier f

both : (forall a. Eq a => Eq (f a)) => Carrier f -> f Int -> Bool
let both c y =
  match c with
  | Carrier x -> x == y
```

Keep one source of the evidence: drop the assumption from the signature and
use what the matched value holds, or drop the evidence from the constructor.

```flick
module App.HeldOnly exposing (..)

type Carrier (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => Carrier (f Int) : Carrier f

held : Carrier f -> f Int -> Bool
let held c y =
  match c with
  | Carrier x -> x == y
```

A held dictionary that is the only evidence in scope, or an ordinary held
constraint such as `Eq a` next to the same assumption, is used as before:
the innermost assumption serves.
