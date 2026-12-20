---
title: "The Monadic Way, Part II: Monad transformers"
description: "Refactor the combined evaluator from Part I with StateT and MonadTrans, then compare the transformer stack with Flick's native algebraic effects."
---

In [Part I](../part-1/), adding output, exceptions and a state counter one by
one made `flat_map` grow into a bespoke two-level `match` tailored to a single
monad. Here in Part II — adapting
[The Monadic Way/Part II](https://wiki.haskell.org/The_Monadic_Way/Part_II) to
Flick — we do the opposite: we build the reusable **`StateT`** monad
transformer, pull state and output out of our custom monad step by step, and
then see how Flick's native algebraic effects solve the same composition
problem without stacking transformers at all.

## The `StateT` monad transformer

A monad transformer wraps an arbitrary inner monad `m : Type -> Type` and adds
one capability on top. `StateT s m a` stores a transition function
`s -> m (a, s)`: given an initial state `s`, it produces a computation in `m`
that yields both a result `a` and the updated state `s`.

Notice `MonadTrans` below: Flick's quantified constraint
`(forall m. Monad m => Monad (t m))` guarantees that applying `t` to any monad
`m` yields a `Monad`!

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)

exec_state_t : Functor m => s^d -> (StateT s m a)^c -> (m s)^(c + d)
let exec_state_t initial action = map (fun (_, next) -> next) (run_state_t action initial)

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) =
    StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure value = StateT (fun s -> pure (value, s))
  let map2 f left right =
    StateT (fun s -> do {
      (a, s1) <- run_state_t left s
      (b, s2) <- run_state_t right s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state_t action s
      run_state_t (f a) s1
    })

instance MonadTrans (StateT s) =
  let lift action =
    StateT (fun s -> do {
      value <- action
      pure (value, s)
    })

get_state : Applicative m => StateT s m s
let get_state = StateT (fun s -> pure (s, s))

put_state : Applicative m => s^c -> (StateT s m Unit)^c
let put_state next = StateT (fun _ -> pure ((), next))

modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
let modify_state update = StateT (fun s -> pure ((), update s))
```

Look at `lift`: it embeds any action `m a` into `StateT s m a` by running the
inner action and threading the state `s` through unchanged.

## Step 1: Move the counter out into `StateT`

First we strip the counter out of Part I's three-feature monad. The inner monad
`MTa` only tracks output and exceptions, while `StateT Int MTa` owns the
iteration counter:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
# let modify_state update = StateT (fun s -> pure ((), update s))
type Term =
  | Con Int
  | Add Term Term
  deriving Show

type alias Output = String
type alias Exception = String

format_line : Term -> Int -> Output
let format_line term value = "eval (\{show term}) <= \{value} - "

type MTa a =
  | FailTa Exception
  | DoneTa (a, Output)
  deriving Show

instance Functor MTa =
  let map f = fun
    | FailTa e -> FailTa e
    | DoneTa (a, out) -> DoneTa (f a, out)

instance Applicative MTa =
  let pure a = DoneTa (a, "")
  let map2 f left right =
    match (left, right) with
    | (FailTa e, _) -> FailTa e
    | (_, FailTa e) -> FailTa e
    | (DoneTa (a, o1), DoneTa (b, o2)) -> DoneTa (f a b, o1 ++ o2)

instance Monad MTa =
  let flat_map f = fun
    | FailTa e -> FailTa e
    | DoneTa (a, o1) ->
      match f a with
      | FailTa e -> FailTa e
      | DoneTa (b, o2) -> DoneTa (b, o1 ++ o2)

raise_ta : Exception -> StateT Int MTa a
let raise_ta err = lift (FailTa err)

print_ta : Output -> StateT Int MTa Unit
let print_ta text = lift (DoneTa ((), text))

eval_ta : Term -> StateT Int MTa Int
let rec eval_ta = fun
  | Con a -> do {
    modify_state (+ 1)
    print_ta (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_ta t
    b <- eval_ta u
    modify_state (+ 1)
    let out = format_line (Add t u) (a + b)
    print_ta out
    if a + b == 42 then
      raise_ta (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }

run_eval_ta : Term -> String
let run_eval_ta expr =
  match run_state_t (eval_ta expr) 0 with
  | FailTa err -> err
  | DoneTa ((value, count), out) ->
    "Result = \{value}; Iteration = \{count}; Output = \{out}"
```

## Step 2: Move output into `StateT` as well

Why keep a custom `MTa` at all? If `StateT` holds `(Output, Int)` as its state,
the inner monad only needs to model failures — which is already Flick's
built-in `Result Exception`!

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# modify_state : Applicative m => (s^v -> s^(c + v))^c -> (StateT s m Unit)^c
# let modify_state update = StateT (fun s -> pure ((), update s))
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Output = String
# type alias Exception = String
# format_line : Term -> Int -> Output
# let format_line term value = "eval (\{show term}) <= \{value} - "
type alias EvalB a = StateT (Output, Int) (Result Exception) a

raise_tb : Exception -> EvalB a
let raise_tb err = lift (Err err)

print_tb : Output -> EvalB Unit
let print_tb text = modify_state (fun (out, count) -> (out ++ text, count))

inc_tb : EvalB Unit
let inc_tb = modify_state (fun (out, count) -> (out, count + 1))

eval_tb : Term -> EvalB Int
let rec eval_tb = fun
  | Con a -> do {
    inc_tb
    print_tb (format_line (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_tb t
    b <- eval_tb u
    inc_tb
    let out = format_line (Add t u) (a + b)
    print_tb out
    if a + b == 42 then
      raise_tb (out ++ "The Ultimate Answer has been computed! Now I'm tired.")
    else
      pure (a + b)
  }
```

Not a single custom `Monad` instance for the evaluator remains! All the custom
plumbing disappeared into `StateT` and `Result`.

## Step 3: The final cut — structured state, debug notes and fatal errors

Now we make the state a clean record holding three fields — an output stack
(`List String`), non-fatal debug notes (`List String`), and the iteration
counter (`Int`) — while `Result Exception` stops evaluation immediately on
fatal errors (such as `11`, which the original tutorial dislikes!) and records
non-fatal notes when `42` appears:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
# let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)
# exec_state_t : Functor m => s^d -> (StateT s m a)^c -> (m s)^(c + d)
# let exec_state_t initial action = map (fun (_, next) -> next) (run_state_t action initial)
# instance Functor m => Functor (StateT s m) =
#   let map f (StateT step) =
#     StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))
# instance Monad m => Applicative (StateT s m) =
#   let pure value = StateT (fun s -> pure (value, s))
#   let map2 f left right =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t left s
#       (b, s2) <- run_state_t right s1
#       pure (f a b, s2)
#     })
# instance Monad m => Monad (StateT s m) =
#   let flat_map f action =
#     StateT (fun s -> do {
#       (a, s1) <- run_state_t action s
#       run_state_t (f a) s1
#     })
# instance MonadTrans (StateT s) =
#   let lift action =
#     StateT (fun s -> do {
#       value <- action
#       pure (value, s)
#     })
# get_state : Applicative m => StateT s m s
# let get_state = StateT (fun s -> pure (s, s))
# put_state : Applicative m => s^c -> (StateT s m Unit)^c
# let put_state next = StateT (fun _ -> pure ((), next))
# type Term =
#   | Con Int
#   | Add Term Term
#   deriving Show
# type alias Exception = String
type alias EvalST = {
  outputs : List String;
  debug : List String;
  count : Int;
}

empty_state : EvalST
let empty_state = { outputs = []; debug = []; count = 0 }

type alias Eval a = StateT EvalST (Result Exception) a

format_entry : Term -> Int -> String
let format_entry term value = "eval (\{show term}) <= \{value}"

stop_eval : Exception -> Eval a
let stop_eval err = lift (Err err)

record_debug : String -> Eval Unit
let record_debug msg = do {
  st <- get_state
  let note = "Debug msg at iteration \{st.count}: \{msg}"
  put_state { ...st; debug = [note] ++ st.debug }
}

record_output : String -> Eval Unit
let record_output line = do {
  st <- get_state
  let entry = "\{st.count} - \{line}"
  put_state { ...st; outputs = [entry] ++ st.outputs }
}

inc_counter : Eval Unit
let inc_counter = do {
  st <- get_state
  put_state { ...st; count = st.count + 1 }
}

eval_t : Term -> Eval Int
let rec eval_t = fun
  | Con a -> do {
    inc_counter
    record_output (format_entry (Con a) a)
    pure a
  }
  | Add t u -> do {
    a <- eval_t t
    b <- eval_t u
    inc_counter
    record_output (format_entry (Add t u) (a + b))
    match a + b with
    | 42 -> do {
      record_debug "The Ultimate Answer has been computed! Now I'm tired."
      pure 42
    }
    | 11 -> stop_eval "11.... I do not like this number!"
    | total -> pure total
  }

report : Term -> String
let report expr =
  match run_state_t (eval_t expr) empty_state with
  | Err err -> err
  | Ok (value, st) ->
    let trace = String.join "\n" (List.reverse st.outputs)
    let notes = String.join "\n" (List.reverse st.debug)
    "\{trace}\nResult: \{value}\n\{notes}\nIterations: \{st.count}"
```

Notice what `StateT EvalST (Result Exception)` means for failure semantics:
when `11` triggers `stop_eval`, the outer `StateT` returns `Err "..."` without
exposing the intermediate state. If instead you wanted the accumulated output
and counter to *survive* a failure, you would invert the stack to
`ExceptT Exception (StateT EvalST Identity)` — a trade-off explored in detail
in [All about monads](../../all-about-monads/#selecting-the-correct-order) and
in the repository's [`examples/mtl`](https://github.com/bondiano/flick-lang/tree/main/examples/mtl).

## The Flick alternative: native effects without transformer stacks

Understanding `StateT` and `MonadTrans` is valuable whenever you work with pure
interpreters or non-deterministic search. For application code, however, Flick
lets you write the **exact same evaluator** directly with algebraic effects and
typed errors — no `StateT`, no `lift`, and no fixed stack order forced onto
`eval_fx`:

```flick
import Ref

type Term =
  | Con Int
  | Add Term Term
  deriving Show

type error DislikedNumber = DislikedNumber String

effect Counter =
  tick : Unit ->{} Int

effect Trace =
  log_line : String ->{} Unit
  log_debug : String ->{} Unit

eval_fx : Term ->{Counter, Trace; DislikedNumber} Int
let rec eval_fx = fun
  | Con a ->
    let n = Counter.tick ()
    Trace.log_line "\{n} - eval (\{show (Con a)}) <= \{a}"
    a
  | Add t u ->
    let a = eval_fx t
    let b = eval_fx u
    let n = Counter.tick ()
    let total = a + b
    Trace.log_line "\{n} - eval (\{show (Add t u)}) <= \{total}"
    match total with
    | 42 ->
      Trace.log_debug "Debug msg at iteration \{n}: The Ultimate Answer has been computed!"
      42
    | 11 -> Fail.fail (DislikedNumber "11.... I do not like this number!")
    | other -> other

run_eval_fx : Term ->{State} (Result String Int, Int, List String, List String)
let run_eval_fx expr =
  let count = Ref.make 0
  let lines = Ref.make []
  let debug = Ref.make []
  let outcome =
    try
      Ok (eval_fx expr)
    with
    | Counter.tick () ->
      let next = Ref.get count + 1
      Ref.set count next
      next
    | Trace.log_line line -> Ref.update lines (List.append _ [line])
    | Trace.log_debug msg -> Ref.update debug (List.append _ [msg])
    | DislikedNumber msg -> Err msg
  (outcome, Ref.get count, Ref.get lines, Ref.get debug)
```

Compare `eval_fx` with `eval_t`:

- `eval_fx` reads like straightforward direct code (`let a = eval_fx t`,
  `Counter.tick ()`, `Trace.log_line ...`, `Fail.fail ...`).
- Its signature `{Counter, Trace; DislikedNumber}` lists every effect and typed
  error explicitly, in **any** order, with no `lift` calls.
- Because `count`, `lines` and `debug` live in the handler outside `try`, the
  handler even lets you choose whether partial traces survive `DislikedNumber`
  simply by deciding what to return in the `| DislikedNumber msg ->` arm.

## See also

- [The Monadic Way (overview)](../)
- [Part I: Building a monadic evaluator](../part-1/)
- [All about monads](../../all-about-monads/) — full catalog of standard monads
  and transformers.
- [Designing a program with effects](../../designing-with-effects/) — services,
  layers and testing in Flick.
- [Effects and errors](../../../reference/effects/#effects-and-handlers) —
  algebraic effects and `try ... with` handlers.
- [The Monadic Way/Part II](https://wiki.haskell.org/The_Monadic_Way/Part_II) —
  the HaskellWiki original.
