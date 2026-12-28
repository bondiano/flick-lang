---
title: "The Monadic Way"
description: "Learn monads from the inside out: why do notation is nested anonymous functions, how a tiny evaluator grows into a monadic stack, and how monad transformers pull the complexity back apart."
---

This two-part tutorial adapts Andrea Rossato's classic HaskellWiki series
[The Monadic Way](https://wiki.haskell.org/The_Monadic_Way) (itself a guided
walkthrough of Philip Wadler's paper
[*Monads for functional programming*](https://homepages.inf.ed.ac.uk/wadler/papers/marktoberdorf/baastad.pdf))
to Flick.

## Contents

- **[Part I: Building a monadic evaluator](./part-1/)** — starts from a three-line
  arithmetic evaluator and adds tracing output, exceptions and an evaluation
  counter one feature at a time, first by hand, then through `flat_map` and
  `do` notation, until the combined monad becomes visibly unwieldy.
- **[Part II: Monad transformers](./part-2/)** — pulls that complexity back
  out of `flat_map` using `StateT`, refines the state record step by step, and
  then compares the transformer stack with Flick's built-in algebraic effects
  and typed errors.

## Starting from the inside

Many monad tutorials start from the outside: they show a polished `do` block
and explain it by analogy. That gets you writing monadic code quickly, yet
lines like `a <- eval t` still feel like magic — and the magic breaks down as
soon as you debug a type error or stack two monads together.

This series works from the **inside out**. You will see the messy, explicit
code first: unpacking pairs by hand, threading a state argument through nested
`let`s, and writing nested anonymous functions with `flat_map`. Only once the
plumbing is unmistakable do we turn on `do` notation.

Compare the two ways of writing the exact same computation in Flick:

```flick keep
type Step a = Step (a, String)

run_step : Step a -> (a, String)
let run_step (Step pair) = pair

instance Functor Step =
  let map f (Step (x, log)) = Step (f x, log)

instance Applicative Step =
  let pure x = Step (x, "")
  let map2 f (Step (a, l1)) (Step (b, l2)) = Step (f a b, l1 ++ l2)

instance Monad Step =
  let flat_map f (Step (a, l1)) =
    let (b, l2) = run_step (f a)
    Step (b, l1 ++ l2)

tell_step : String -> Step Unit
let tell_step text = Step ((), text)

// Explicit nested anonymous functions via `flat_map`
explicit_flow : Step Int
let explicit_flow =
  flat_map
    (fun () ->
      flat_map
        (fun a ->
          flat_map
            (fun b -> pure (a + b))
            (Step (3, "second; "))
        )
        (Step (10, "first; "))
    )
    (tell_step "start; ")

// The exact same nested callbacks written with `do` notation
do_flow : Step Int
let do_flow = do {
  tell_step "start; "
  a <- Step (10, "first; ")
  b <- Step (3, "second; ")
  pure (a + b)
}
```

A `do` block is not imperative assignment. Every `x <- expr` desugars directly
into `flat_map (fun x -> ...) expr`, and every bare statement `expr` desugars
into `flat_map (fun _ -> ...) expr`. Once you recognize `do` as nested
anonymous functions glued together by one `flat_map` implementation, both
monads and monad transformers stop being mysterious.

## What you need before Part I

To follow the series comfortably, you only need four core Flick tools:

- **Nominal types vs aliases:** `type Box a = Box a` creates a new nominal type
  that can have `Functor`, `Applicative` and `Monad` instances, while
  `type alias Pair a = (a, String)` is only a shorthand
  ([Kinds and types](../../reference/types/)).
- **Constructors and pattern matching:** constructing values (`Add (Con 5) (Con 6)`)
  and unpacking them with `match ... with` or function clauses (`fun | ... -> ...`).
- **Anonymous functions:** `fun x -> ...` or `\x -> ...` and curried application.
- **Type classes:** `Functor` (`map`), `Applicative` (`pure`, `map2`) and
  `Monad` (`flat_map`), which live in Flick's Prelude
  ([Classes and instances](../../reference/classes/)).

## Monads and Flick's effect system

In Haskell, monads and monad transformers are the primary way to track I/O,
errors, state and environment dependencies. Flick supports that entire style
natively — `Functor`, `Applicative`, `Monad`, `Alternative`, `do` notation
and quantified-constraint transformers like `MonadTrans` are all built into the
language — **and** Flick also provides first-class algebraic effects
(`effect`, `service`, typed errors and `try ... with` handlers).

Following Part I and Part II shows *why* monad transformers were invented and
how they work under the hood, and Part II ends by contrasting the final
transformer stack with the same evaluator written using Flick's native effects.

Ready? Continue to [Part I: Building a monadic evaluator](./part-1/), or jump
straight to the broader reference guide in
[All about monads](../all-about-monads/).
