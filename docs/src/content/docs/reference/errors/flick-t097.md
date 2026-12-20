---
title: "FLICK-T097"
---

A `fun`, a section, an application hole or a composition that a shorter
unambiguous form spells the same is an error, with a safe fix that writes
that form; `[lint] short-functions = "warn"` in `flick.toml` makes it a
warning and `"off"` turns it off. The enforced forms, from the most
preferred:

- the function itself: `fun x -> f x` and `f _` are `f`, and `fun x -> x`
  is `identity` where that name is the Prelude's;
- an accessor: `fun p -> p.price` is `.price` (including `.?` optional
  steps);
- an operator: `fun a b -> a + b` is `(+)`, and `fun b -> not b` is `not`;
- a partial application: `fun x -> add 1 x` is `add 1`;
- an operator section: `fun x -> x * 2` is `(* 2)`, `fun x -> 10 / x` is
  `(10 /)`;
- a simple application hole: `fun x -> add (count ()) x` is
  `add (count ()) _`, `fun x -> f a x c` is `f a _ c`;
- a simple anonymous section: `fun x -> x.price * 0.9` and
  `.price >> (* 0.9)` are `(_.price * 0.9)`.

Rewrites that would introduce numbered placeholders (`_1`, `_2`, …, such as
reordered or repeated parameters) or wrap control flow (`if`, `match`,
`try`, `catch`), record spreads (`{ ..._; ... }`), multi-field record
construction, or nested compound boolean/arithmetic expressions over `_`
are not enforced by `FLICK-T097`. Hand-written `_1`/`_2` and expression
sections remain valid opt-in syntax, and the editor offers manual
conversions in both directions.

A replacement is offered only when it has fewer tokens, or as many and an
earlier form above. Each one is the same function: a section and an
application hole are checked and run as the `fun` they stand for, so
types, effects and the order of evaluation do not change. The function
itself and a partial application are offered only when making them runs
nothing and the function checks the same way as a value: it is a value
whose type quantifies over no region and holds no capture qualifier, and
a partial application gives values to a constructor or to a function of
the same module that names more parameters. A declaration checked against
a plain type of its own, a local one or a top-level one under its
signature, goes further. Its body may also be a class method or a service
operation unapplied, since each finds its instance or service when it is
called: `let render x = show x` is `let render = show`. Its body is
`identity` only under a signature written `t -> t`, or none, without `~`:
at `String -> UserId` or a computed `Label (Rebuild "a") -> Label "a"` its
parameter is the result through an equality `identity` is checked against
apart. It may also be a
function of another module given fewer arguments than its definition
names, as that module's interface records it, and an argument may be a
function written there. An argument position keeps the hole for these: the
type expected there, such as `forall t. a^{t} -> b`, checks a value apart
from a `fun`. `T.prove` and a constructor with an invariant are only
applied, so they get the hole.
`fun x -> add (count ()) x` runs `count ()` at each call, and so does the
hole; `add (count ())` would run it once. A composition is written as a
section only when the section's operand is a value.

A private or local declaration takes the same forms after its `=`:
`let say line = Platform.stdout_line line` is `let say = Platform.stdout_line`,
keeping its name, signature and documentation. An exposed declaration,
`rec`, a result annotation, a contract, an attribute, a native body and a
comment inside keep their parameters. A `fun` whose parameter is a pattern, is bound
again inside, sits under another owner of holes or a `task`, `lazy` or
`fun`, or carries a comment is left alone.

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map (fun item -> item.price) items
```

The fix writes:

```flick keep
module App.Example exposing (prices)

prices : List { price : Float } -> List Float
let prices items = List.map .price items
```
