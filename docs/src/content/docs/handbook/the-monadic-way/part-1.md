---
title: "The Monadic Way, Part I: Building a monadic evaluator"
description: "Transform a three-line arithmetic evaluator step by step into a monadic evaluator with output, exceptions and a state counter."
---

This is Part I of [The Monadic Way](../), adapting
[The Monadic Way/Part I](https://wiki.haskell.org/The_Monadic_Way/Part_I) and
Philip Wadler's *Monads for functional programming* to Flick. We start from a
tiny pure evaluator and add features one at a time — output, exceptions and a
step counter — watching how monads emerge directly from factoring out repeated
plumbing.

## A simple evaluator

Our miniature language has just two forms: integer constants (`Con Int`) and
addition (`Add Term Term`):

```flick
type Term =
  | Con Int
  | Add Term Term
  deriving Show

eval : Term -> Int
let rec eval = fun
  | Con a -> a
  | Add t u -> eval t + eval u

eleven : Int
let eleven = eval (Add (Con 5) (Con 6))
```

When `eval` sees `Con a`, it returns `a`. When it sees `Add t u`, it evaluates
`t`, evaluates `u` and returns their sum.

## Adding output without monads

Now suppose we want a trace showing every sub-expression evaluated along the
way. Without mutable globals, a pure function can return a **pair** of its
computed result and the trace text accumulated so far:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Output = String
type alias MOut a = (a, Output)

format_line : Term -> Int -> Output
let format_line term value = "eval (\{show term}) <= \{value} - "

eval_out_plain : Term -> MOut Int
let rec eval_out_plain = fun
  | Con a -> (a, format_line (Con a) a)
  | Add t u ->
    let (a, x) = eval_out_plain t
    let (b, y) = eval_out_plain u
    (a + b, x ++ y ++ format_line (Add t u) (a + b))
```

Evaluating `eval_out_plain (Add (Con 5) (Con 6))` returns:

```text
(11, "eval (Con 5) <= 5 - eval (Con 6) <= 6 - eval (Add (Con 5) (Con 6)) <= 11 - ")
```

It works, but `eval_out_plain` now mixes two completely separate jobs: adding
two numbers, and unpacking `(a, x)` and `(b, y)` to concatenate their output
strings in order.

## Going monadic by hand

Look closely at what happens in the `Add` branch:

1. Run a computation `m : MOut a`, getting `(a, x)`.
2. Pass the value `a` into the next computation `f : a -> MOut b`, getting
   `(b, y)`.
3. Return `(b, x ++ y)`.

Factor that exact pattern into a helper `bind_out`, plus two tiny primitives:
`mk_out` (wrap a value with empty output `""`) and `emit_out` (append a piece
of output while returning `()`):

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias MOut a = (a, Output)
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
mk_out : a -> MOut a
let mk_out = (_, "")

bind_out : MOut a -> (a -> MOut b) -> MOut b
let bind_out (a, x) f =
  let (b, y) = f a
  (b, x ++ y)

combine_out : MOut a -> MOut b -> MOut b
let combine_out first second = bind_out first (fun _ -> second)

emit_out : Output -> MOut Unit
let emit_out = ((), _)

eval_out_manual : Term -> MOut Int
let rec eval_out_manual = fun
  | Con a -> combine_out (emit_out (format_line (Con a) a)) (mk_out a)
  | Add t u ->
    bind_out (eval_out_manual t) (fun a ->
      bind_out (eval_out_manual u) (fun b ->
        combine_out (emit_out (format_line (Add t u) (a + b))) (mk_out (a + b))
      )
    )
```

### What does `bind` actually thread?

Trace the data flow across the nested callbacks of `eval_out_manual`:

```text
eval_out_manual t  ==>  (a, out1)
                            |     \___ concatenated with ++
            passed as `a` --+             |
                                          v
eval_out_manual u  ==>  (b, out2)   out1 ++ out2
                            |             |
            passed as `b` --+             v
                                     concatenated with ++
emit_out (...)     ==>  ((), out3)        |
                                          v
mk_out (a + b)     ==>  (a + b, "")  out1 ++ out2 ++ out3 ++ ""
```

Every `bind_out` unpacks the left pair, passes the **value** into the next
anonymous function, and quietly glues the **output** strings together on the
way back out. That trio — a parameterized type (`MOut a`), an embedding
(`mk_out`), and a sequencing combiner (`bind_out`) — **is** a monad.

## Turning on `do` notation: `type` vs `type alias`

Why can we not write `instance Monad MOut` directly? Because `MOut` was
declared with `type alias`: it is transparent shorthand for `(a, String)`, not a
distinct nominal type constructor. Flick only allows class instances on nominal
types (`FLICK-C006` / `FLICK-C012`).

Wrapping `(a, Output)` in a nominal type `EvalOut a` lets us implement Flick's
Prelude `Functor`, `Applicative` and `Monad` classes — and immediately unlocks
`do` notation:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalOut a = EvalOut (a, Output)
  deriving Show

run_eval_out : EvalOut a -> (a, Output)
let run_eval_out (EvalOut pair) = pair

instance Functor EvalOut =
  let map f (EvalOut (a, out)) = EvalOut (f a, out)

instance Applicative EvalOut =
  let pure a = EvalOut (a, "")
  let map2 f (EvalOut (a, o1)) (EvalOut (b, o2)) = EvalOut (f a b, o1 ++ o2)

instance Monad EvalOut =
  let flat_map f (EvalOut (a, o1)) =
    let (b, o2) = run_eval_out (f a)
    EvalOut (b, o1 ++ o2)

print_out : Output -> EvalOut Unit
let print_out text = EvalOut ((), text)

eval_io : Term -> EvalOut Int
let rec eval_io = fun
  | Con a -> do {
    print_out (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_io t
    b <- eval_io u
    print_out (format_line (Add t u) (a + b))
    pure (a + b)
  }
```

Compare `eval_io` with `eval_out_manual`:

- `a <- eval_io t` desugars to `flat_map (fun a -> ...) (eval_io t)`.
- `print_out ...` (with no `<-`) desugars to `flat_map (fun _ -> ...) (print_out ...)`.
- `pure (a + b)` embeds the final `Int` with an empty output string `""`.

`EvalOut (54, "eval (Con 6) <= 6 - ...")` carries its nominal constructor tag;
calling `run_eval_out` unwraps the plain `(Int, Output)` pair whenever you need
it.

## Adding exceptions ("Errare monadicum est")

Now suppose we want evaluation to abort with an error message whenever a sum
equals `42` ("The Ultimate Answer Has Been Computed!").

### Non-monadic evaluator with exceptions

Without a monad, every recursive call has to inspect `Raise` vs `Return` by
hand:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Exception = String

type MaybeFail a =
  | Raise Exception
  | Return a
  deriving Show

eval_err_plain : Term -> MaybeFail Int
let rec eval_err_plain = fun
  | Con a -> Return a
  | Add t u ->
    match eval_err_plain t with
    | Raise e -> Raise e
    | Return a ->
      match eval_err_plain u with
      | Raise e -> Raise e
      | Return b ->
        if a + b == 42 then
          Raise "The Ultimate Answer has been computed! Now I'm tired."
        else
          Return (a + b)
```

### Monadic evaluator with exceptions

Moving that nested `match` into `Monad` collapses the evaluator back to five
readable lines:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Exception = String
type EvalErr a =
  | Except Exception
  | Done a
  deriving Show

instance Functor EvalErr =
  let map f = fun
    | Except e -> Except e
    | Done a -> Done (f a)

instance Applicative EvalErr =
  let pure a = Done a
  let map2 f left right =
    match (left, right) with
    | (Except e, _) -> Except e
    | (_, Except e) -> Except e
    | (Done a, Done b) -> Done (f a b)

instance Monad EvalErr =
  let flat_map f = fun
    | Except e -> Except e
    | Done a -> f a

raise_err : Exception -> EvalErr a
let raise_err = Except

eval_err : Term -> EvalErr Int
let rec eval_err = fun
  | Con a -> pure a
  | Add t u -> do {
    a <- eval_err t
    b <- eval_err u
    if a + b == 42 then
      raise_err "The Ultimate Answer has been computed! Now I'm tired."
    else
      pure (a + b)
  }
```

### Combining output and exceptions

What happens when we want **both** output and exceptions in one monad? The type
holds either `Ex Exception` or `DoneOut (a, Output)`, and `flat_map` now has
two levels of `match`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalOutErr a =
  | Ex Exception
  | DoneOut (a, Output)
  deriving Show

instance Functor EvalOutErr =
  let map f = fun
    | Ex e -> Ex e
    | DoneOut (a, out) -> DoneOut (f a, out)

instance Applicative EvalOutErr =
  let pure a = DoneOut (a, "")
  let map2 f left right =
    match (left, right) with
    | (Ex e, _) -> Ex e
    | (_, Ex e) -> Ex e
    | (DoneOut (a, o1), DoneOut (b, o2)) -> DoneOut (f a b, o1 ++ o2)

instance Monad EvalOutErr =
  let flat_map f = fun
    | Ex e -> Ex e
    | DoneOut (a, o1) ->
      match f a with
      | Ex e -> Ex e
      | DoneOut (b, o2) -> DoneOut (b, o1 ++ o2)

raise_oe : Exception -> EvalOutErr a
let raise_oe = Ex

print_oe : Output -> EvalOutErr Unit
let print_oe text = DoneOut ((), text)

eval_oe : Term -> EvalOutErr Int
let rec eval_oe = fun
  | Con a -> do {
    print_oe (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_oe t
    b <- eval_oe u
    let out = format_line (Add t u) (a + b)
    print_oe out
    if a + b == 42 then
      raise_oe (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }
```

Notice the evaluator body itself barely changed, while `flat_map` grew a second
`match` to inspect the result of `f a` before concatenating `o1 ++ o2`.

## Adding a state counter

Next we want to count how many times `eval` is invoked during an evaluation.

### Non-monadic counter and functions inside nominal types

Without a monad, pass the current counter in and return the updated counter out:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Count = Int
type alias St a = Count -> (a, Count)

eval_state_plain : Term -> St Int
let rec eval_state_plain term count =
  match term with
  | Con a -> (a, count + 1)
  | Add t u ->
    let (a, c1) = eval_state_plain t count
    let (b, c2) = eval_state_plain u c1
    (a + b, c2 + 1)
```

Notice a subtle distinction that trips up many newcomers:

- `St Int` is a `type alias` for `Count -> (Int, Count)`, so `eval_state_plain t 0`
  calls it directly as a two-argument function.
- Wrapping a function in a nominal `type` (`type BoxFn a = BoxFn (a -> a)`)
  creates a **value that holds a function**, not a function itself: you unpack
  it with a runner (`run_box_fn (BoxFn f) x = f x`) before calling it.

```flick
type alias PlainFn a = a -> a
type BoxFn a = BoxFn (a -> a)

run_box_fn : BoxFn a -> a -> a
let run_box_fn (BoxFn f) x = f x

square : Int -> Int
let square x = x * x

plain_call : Int
let plain_call =
  f : PlainFn Int
  let f = square
  f 4

boxed_call : Int
let boxed_call =
  let f : BoxFn Int = BoxFn square
  run_box_fn f 4
```

### Monadic evaluator with a counter

Wrap `Count -> (a, Count)` in `EvalState a` and hide the state threading inside
`flat_map`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
type alias Count = Int
type EvalState a = EvalState (Count -> (a, Count))

run_eval_state : EvalState a -> Count -> (a, Count)
let run_eval_state (EvalState step) s = step s

instance Functor EvalState =
  let map f (EvalState step) =
    EvalState (fun s ->
      let (a, s1) = step s
      (f a, s1)
    )

instance Applicative EvalState =
  let pure a = EvalState (a, _)
  let map2 f left right =
    EvalState (fun s ->
      let (a, s1) = run_eval_state left s
      let (b, s2) = run_eval_state right s1
      (f a b, s2)
    )

instance Monad EvalState =
  let flat_map f action =
    EvalState (fun s ->
      let (a, s1) = run_eval_state action s
      run_eval_state (f a) s1
    )

inc_count : EvalState Unit
let inc_count = EvalState ((), _ + 1)

eval_counter : Term -> EvalState Int
let rec eval_counter = fun
  | Con a -> do {
    inc_count
    pure a
  }
  | Add t u -> do {
    a <- eval_counter t
    b <- eval_counter u
    inc_count
    pure (a + b)
  }

// run_eval_state (eval_counter (Add (Con 6) (Add (Con 16) (Add (Con 20) (Con 12))))) 0
// => (54, 7)
```

### Output and counter together

Adding output back into `EvalState` extends the returned tuple to
`(a, Count, Output)`:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Count = Int
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type EvalStateOut a = EvalStateOut (Count -> (a, Count, Output))

run_sio : EvalStateOut a -> Count -> (a, Count, Output)
let run_sio (EvalStateOut step) s = step s

instance Functor EvalStateOut =
  let map f (EvalStateOut step) =
    EvalStateOut (fun s ->
      let (a, s1, out) = step s
      (f a, s1, out)
    )

instance Applicative EvalStateOut =
  let pure a = EvalStateOut (a, _, "")
  let map2 f left right =
    EvalStateOut (fun s ->
      let (a, s1, o1) = run_sio left s
      let (b, s2, o2) = run_sio right s1
      (f a b, s2, o1 ++ o2)
    )

instance Monad EvalStateOut =
  let flat_map f action =
    EvalStateOut (fun s ->
      let (a, s1, o1) = run_sio action s
      let (b, s2, o2) = run_sio (f a) s1
      (b, s2, o1 ++ o2)
    )

inc_sio : EvalStateOut Unit
let inc_sio = EvalStateOut ((), _ + 1, "")

print_sio : Output -> EvalStateOut Unit
let print_sio text = EvalStateOut ((), _, text)

eval_sio : Term -> EvalStateOut Int
let rec eval_sio = fun
  | Con a -> do {
    inc_sio
    print_sio (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_sio t
    b <- eval_sio u
    inc_sio
    print_sio (format_line (Add t u) (a + b))
    pure (a + b)
  }
```

## Dealing with complexity: output, counter and exceptions all at once

Now combine all three features: counter state, accumulated output, and
short-circuiting exceptions.

A tempting mistake (famous from Andrea Rossato's original `haskell-cafe`
question) is to put the `Raise` constructor **outside** the state function:
`type Broken a = Raise (Count -> ...) | Ok (Count -> ...)`. That fails because
the exception depends on values computed *inside* the state function — so by
the time `flat_map` sees the outer constructor, the computation has already
committed to `Ok (fun s -> ...)`, and exceptions never stop the remaining
steps.

The fix (Brian Hulley's solution in the original tutorial) puts the `Good` /
`Bad` decision **inside** the result returned by the state function:

```flick
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# type alias Count = Int
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type Outcome a =
  | Good a Count Output
  | Bad Count Output Exception
  deriving Show

type EvalAll a = EvalAll (Count -> Outcome a)

run_eval_all : EvalAll a -> Count -> Outcome a
let run_eval_all (EvalAll step) s = step s

instance Functor EvalAll =
  let map f (EvalAll step) =
    EvalAll (fun s ->
      match step s with
      | Bad count out err -> Bad count out err
      | Good a count out -> Good (f a) count out
    )

instance Applicative EvalAll =
  let pure a = EvalAll (Good a _ "")
  let map2 f left right =
    EvalAll (fun s ->
      match run_eval_all left s with
      | Bad c1 o1 err -> Bad c1 o1 err
      | Good a c1 o1 ->
        match run_eval_all right c1 with
        | Bad c2 o2 err -> Bad c2 (o1 ++ o2) err
        | Good b c2 o2 -> Good (f a b) c2 (o1 ++ o2)
    )

instance Monad EvalAll =
  let flat_map f action =
    EvalAll (fun s ->
      match run_eval_all action s with
      | Bad c1 o1 err -> Bad c1 o1 err
      | Good a c1 o1 ->
        match run_eval_all (f a) c1 with
        | Bad c2 o2 err -> Bad c2 (o1 ++ o2) err
        | Good b c2 o2 -> Good b c2 (o1 ++ o2)
    )

raise_all : Exception -> EvalAll a
let raise_all err = EvalAll (Bad _ "" err)

inc_all : EvalAll Unit
let inc_all = EvalAll (fun s -> Good () (s + 1) "")

print_all : Output -> EvalAll Unit
let print_all text = EvalAll (Good () _ text)

eval_all : Term -> EvalAll Int
let rec eval_all = fun
  | Con a -> do {
    inc_all
    print_all (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_all t
    b <- eval_all u
    inc_all
    let out = format_line (Add t u) (a + b)
    print_all out
    if a + b == 42 then
      raise_all (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }

summarize : Term -> String
let summarize expr =
  match run_eval_all (eval_all expr) 0 with
  | Bad count out err ->
    "Error at iteration \{count} - Output = \{out} - Exception = \{err}"
  | Good value count out ->
    "Result = \{value} - Iterations = \{count} - Output = \{out}"
```

`EvalAll` works and even preserves every output line written *before* the
exception fired! Yet look at `flat_map`: every new feature multiplies the
branches we have to write by hand.

In [Part II: Monad transformers](../part-2/), we reverse direction: we pull
state and output back **out** of `EvalAll` with `StateT`, then compare the
final transformer stack with Flick's native algebraic effects.

## See also

- [The Monadic Way (overview)](../)
- [Part II: Monad transformers](../part-2/)
- [All about monads](../../all-about-monads/)
- [The Monadic Way/Part I](https://wiki.haskell.org/The_Monadic_Way/Part_I) —
  the HaskellWiki original.
