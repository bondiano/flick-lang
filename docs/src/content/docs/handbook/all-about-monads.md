---
title: "All about monads"
description: "A complete Flick guide to monads, monad laws and proofs, the catalog of standard monads, monad transformers, stack ordering and how monads fit alongside Flick's native effects."
---

This guide adapts Jeff Newbern's classic HaskellWiki tutorial
[All About Monads](https://wiki.haskell.org/All_About_Monads) to Flick. It
covers all three parts of the original tutorial:

1. **Understanding monads** — type constructors, `Option`, `List` and `Seq`,
   Flick's `Functor` / `Applicative` / `Monad` / `Alternative` classes, `do`
   notation, monad laws (checked with Flick `proof`s), exercises with solutions,
   and reusable monadic combinators.
2. **A catalog of standard monads** — `Identity`, `Option`, `Result` (Error),
   `List` and `Seq`, `Eff`, `State`, `Reader`, `Writer` and `Cont`.
3. **Monads in the real world** — combining monads manually, monad transformers
   with `MonadTrans`, the Kalotan logic puzzle (`StateT` over `List`), N-Queens
   (`WriterT` over `StateT` over `List`), stack ordering, lifting, the
   assembly-line analogy, and how pure monad stacks complement Flick's native
   effect rows.

If you prefer to build a monad from scratch out of a small arithmetic evaluator
first, start with [The Monadic Way](../the-monadic-way/).

---

# Part I: Understanding monads

## Introduction

### What is a monad?

A **monad** is a strategy for structuring computations out of typed steps and
combining them into larger pipelines. If you think of a Unix pipeline as
feeding one stage's output into the next without static types, a monad is a
*type-checked* pipeline where the monad itself decides how each step connects
to the next:

- `Option a` short-circuits the pipeline as soon as any step returns `None`.
- `Result e a` short-circuits on `Err e`, preserving the failure reason.
- `List a` and lazy `Seq a` feed every candidate from one step into the next
  step, exploring multiple branches at once.
- `Eff r e a` sequences effectful computations while tracking required services
  `r` and typed errors `e`.

Why learn monads in Flick when Flick already has direct-style effects and
`?` early returns? Three reasons carry over directly from functional
programming:

1. **Modularity** — separating *what* each step computes from *how* steps are
   combined lets the same workflow run under different strategies.
2. **Flexibility** — polymorphic code written against `Monad m` or
   `Alternative m` works unchanged on `Option`, `List`, `Seq`, `Result` or any
   user-defined monad.
3. **Pure domain modeling** — backtracking search, parsers, state machines and
   interpreters stay pure values that are trivial to test without touching
   external services.

## Meet the monads

### Type constructors

A type declaration such as `Option` takes a type parameter `a` and produces a
concrete type:

```flick
// Built into Flick's Prelude:
// type Option a = None | Some a

country : Option String
let country = Some "Iceland"
```

`Option` is a **type constructor** of kind `Type -> Type`; `None` and `Some`
are **data constructors**. When we write a polymorphic signature using `m a`,
`m` stands for *any* type constructor of kind `Type -> Type` — `Option`,
`List`, `Seq`, `Result e`, `State s`, and so on.

### The cloned-sheep example (`Option`)

Suppose we track cloned sheep whose `mother` or `father` may not exist, so
both lookups return `Option Sheep`:

```flick keep
type Sheep = Sheep {
  name : String;
  mother : Option Sheep;
  father : Option Sheep;
}

mother : Sheep -> Option Sheep
let mother (Sheep s) = s.mother

father : Sheep -> Option Sheep
let father (Sheep s) = s.father

// Manual pattern matching grows nested fast:
maternal_grandfather : Sheep -> Option Sheep
let maternal_grandfather s =
  match mother s with
  | None -> None
  | Some m -> father m

mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s =
  match mother s with
  | None -> None
  | Some m ->
    match father m with
    | None -> None
    | Some gf -> father gf
```

Every `match` repeats the exact same rule: if the previous lookup gave `None`,
stop with `None`; if it gave `Some x`, feed `x` to the next lookup. Factor that
rule into a polymorphic combinator `comb`:

```flick
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
comb : Option a -> (a -> Option b) -> Option b
let comb value next =
  match value with
  | None -> None
  | Some x -> next x

mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s =
  Some s
  |> comb _ mother
  |> comb _ father
  |> comb _ father
```

`Option` (the type constructor), `Some` (embedding a plain value) and `comb`
(chaining a value with the next step) already form a complete monad.

### `List` and `Seq` are monads too

`List` represents computations with zero, one or many results:

- `pure x` produces the singleton list `[x]`.
- `flat_map f xs` applies `f` to every item in `xs` and concatenates all
  resulting lists.

`Seq` has the exact same monadic semantics, except every step runs **lazily**
on demand — which makes `Seq` ideal when you only need the first answer of a
search.

## Doing it with class

### Flick's `Functor`, `Applicative` and `Monad` hierarchy

Flick's Prelude organizes monads into a three-tier hierarchy over
`Type -> Type`:

```text
class Functor (f : Type -> Type) =
  map : (a -> b) -> f a -> f b

class Functor f => Applicative (f : Type -> Type) =
  pure : a -> f a
  map2 : (a -> b -> x) -> f a -> f b -> f x

class Applicative m => Monad (m : Type -> Type) =
  flat_map : (a -> m b) -> m a -> m b
```

(In the real Prelude, each signature also carries capture-row qualifiers
`^c`, `^d`, `^v` so resource captures never escape through a container; see
[Classes and instances](../../reference/classes/) and
[Regions and captures](../../reference/regions/#qualifiers).)

Notice the argument order: Flick's `flat_map f ma` puts the function first (to
match `map f fa` and pipe smoothly with `ma |> flat_map f`), while `Std.Base`
also exposes `bind ma f = flat_map f ma` when you want Haskell's `>>=` order.

`Option`, `Result e`, `List`, `Seq` and `Eff r e` already have Prelude
instances for `Functor`, `Applicative` and `Monad`.

### `do` notation

Any `Monad` can be written with Flick's `do { ... }` block:

```flick keep
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Written with `do` notation:
mothers_paternal_grandfather : Sheep -> Option Sheep
let mothers_paternal_grandfather s = do {
  m <- mother s
  gf <- father m
  father gf
}

// Exact desugaring into nested `flat_map` calls:
mothers_paternal_grandfather_desugared : Sheep -> Option Sheep
let mothers_paternal_grandfather_desugared s =
  flat_map (fun m -> flat_map (fun gf -> father gf) (father m)) (mother s)
```

Flick's `do` also supports two extra forms beyond sequential `x <- e`:

- **Applicative `and`:** `x <- a and y <- b` combines independent computations
  through `Applicative.map2` — if followed only by `pure`, it needs no `Monad`
  instance at all!
- **Guards with `if`:** a bare `if cond` inside `do { ... }` desugars to
  `if cond then rest else nothing` using `Alternative`.

When writing reusable functions, constrain `Monad m => ...` instead of fixing
one concrete monad whenever possible: a polymorphic function adapts to every
monad automatically.

## The monad laws — and proving them in Flick

Every lawful `Monad` must satisfy three algebraic identities:

1. **Left identity:** `flat_map f (pure x) == f x`
2. **Right identity:** `flat_map pure m == m`
3. **Associativity:** `flat_map g (flat_map f m) == flat_map (fun x -> flat_map g (f x)) m`

Unlike Haskell, Flick's Prelude declares these laws directly as `law` members
on `Functor`, `Applicative` and `Monad` — and for pure, non-recursive types
such as `Option` and `Result`, Flick's built-in proof kernel checks them at
compile time:

```flick
proof option_left_identity (f : a -> Option b) (x : a)
where equal (flat_map f (pure x)) (f x) = refl

proof option_right_identity (v : Option a)
where equal (flat_map pure v) v =
  match v with
  | None -> refl
  | Some _ -> refl

proof option_associativity (g : b -> Option c) (f : a -> Option b) (v : Option a)
where equal (flat_map g (flat_map f v)) (flat_map (fun x -> flat_map g (f x)) v) =
  match v with
  | None -> refl
  | Some _ -> refl
```

Every `proof` above is verified by the compiler kernel and erased before code
generation; see [Proofs](../../reference/proofs/).

### One-way monads (`Eff`) and `Alternative` (zero and plus)

Notice that `Monad` has `pure` (putting values in) and `flat_map` (chaining
steps inside), but **no** generic `extract : m a -> a`. That omission allows
**one-way monads**: `Option` and `List` can be pattern-matched back into plain
values, whereas `Eff r e a` keeps side effects, services and errors sealed
inside the effect system until handled or executed at `main`.

Some monads also support a failure identity (`nothing`, Haskell's `mzero`) and
a choice operator (`or_else`, Haskell's `mplus`), captured by Flick's
`Alternative` class:

- For `Option`: `nothing` is `None`, and `or_else first second` keeps the first
  `Some`.
- For `List` and `Seq`: `nothing` is empty (`[]` / `Seq.empty`), and `or_else`
  concatenates both branches.

For a lawful `Monad` + `Alternative`, `nothing` absorbs `flat_map` on the left
and acts as the identity for `or_else`.

## Exercises (with Flick solutions)

Using the `Sheep` model from earlier:

1. **Exercise 1 (`do` desugaring):** rewrite `maternal_grandfather`,
   `fathers_maternal_grandfather` and `mothers_paternal_grandfather` using
   `flat_map` / `bind` and `pure`, without `do`.
2. **Exercise 2 (`Option` + `or_else`):** write `parent_opt` and
   `grandparent_opt : Sheep -> Option Sheep` returning one matching ancestor.
3. **Exercise 3 (`List`):** write `parent_list` and
   `grandparent_list : Sheep -> List Sheep` returning all matching ancestors.
4. **Exercise 4 (polymorphic `Monad` + `Alternative`):** write a single
   `parent_m` and `grandparent_m` with `(Monad m, Alternative m) => Sheep -> m Sheep`
   that works for both `Option` (first match) and `List` (all matches)!

```flick keep
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Exercise 1: explicit bind / flat_map without `do`
maternal_grandfather_ex1 : Sheep -> Option Sheep
let maternal_grandfather_ex1 s =
  pure s
  |> bind _ mother
  |> bind _ father

// Exercise 2: Option + Alternative (`or_else`)
parent_opt : Sheep -> Option Sheep
let parent_opt s = or_else (mother s) (father s)

grandparent_opt : Sheep -> Option Sheep
let grandparent_opt s = do {
  p <- parent_opt s
  parent_opt p
}

// Exercise 3: List monad (all parents and all grandparents)
parent_list : Sheep -> List Sheep
let parent_list s = Option.to_list (mother s) ++ Option.to_list (father s)

grandparent_list : Sheep -> List Sheep
let grandparent_list s = do {
  p <- parent_list s
  parent_list p
}

// Exercise 4: Polymorphic over any (Monad m, Alternative m)
from_option_alt : Alternative m => Option a -> m a
let from_option_alt = fun
  | Some x -> pure x
  | None -> nothing

parent_m : (Monad m, Alternative m) => Sheep -> m Sheep
let parent_m s = or_else (from_option_alt (mother s)) (from_option_alt (father s))

grandparent_m : (Monad m, Alternative m) => Sheep -> m Sheep
let grandparent_m s = do {
  p <- parent_m s
  parent_m p
}

// Instantiating the exact same `grandparent_m` at two monads:
one_grandparent : Sheep -> Option Sheep
let one_grandparent = grandparent_m

all_grandparents : Sheep -> List Sheep
let all_grandparents = grandparent_m
```

Look at the difference in Exercise 4: `one_grandparent` stops at the first
grandparent found (because `Option`'s `or_else` short-circuits), while
`all_grandparents` returns every grandparent (because `List`'s `or_else`
appends all branches).

## Standard monad combinators

Beyond `map`, `pure`, `map2`, `flat_map`, `nothing` and `or_else` from Prelude
(and `Foldable`, `Traversable`, `bind` from `Std.Prelude`), the classic
Haskell `Control.Monad` combinators are concise one-liners in Flick:

```flick
# type Sheep = Sheep {
#   name : String;
#   mother : Option Sheep;
#   father : Option Sheep;
# }
# mother : Sheep -> Option Sheep
# let mother (Sheep s) = s.mother
# father : Sheep -> Option Sheep
# let father (Sheep s) = s.father
// Sequence a list of applicative/monadic actions
sequence_m : Applicative m => List (m a) -> m (List a)
let sequence_m =
  List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _

sequence_unit : Applicative m => List (m Unit) -> m Unit
let sequence_unit = List.fold_right (map2 (fun () () -> ())) (pure ()) _

// Map a monadic function over a list
map_m : Applicative m => (a -> m b) -> List a -> m (List b)
let map_m f xs = sequence_m (List.map f xs)

// Monadic left fold
fold_m : Monad m => (b -> a -> m b) -> b -> List a -> m b
let rec fold_m step acc xs =
  match xs with
  | [] -> pure acc
  | [x, ...rest] -> do {
    next <- step acc x
    fold_m step next rest
  }

// Trace any lineage path through our cloned-sheep family tree:
trace_family : Sheep -> List (Sheep -> Option Sheep) -> Option Sheep
let trace_family = fold_m (fun sheep lookup -> lookup sheep)

paternal_grandmother : Sheep -> Option Sheep
let paternal_grandmother = trace_family _ [father, mother]

// Conditional execution & guards
when_m : Applicative m => Bool -> m Unit -> m Unit
let when_m cond action = if cond then action else pure ()

guard_m : Alternative m => Bool -> m Unit
let guard_m cond = if cond then pure () else nothing

// Lifting functions: Prelude `map` is `liftM` and `map2` is `liftM2`;
// higher arities compose cleanly with applicative `and` in `do`:
lift_m3 :
  forall m a b c d.
  Applicative m =>
  (a^u -> b^v -> c^w -> d)^k -> (m a)^r -> (m b)^r -> (m c)^r -> (m d)^(k + r)
let lift_m3 f ma mb mc = do {
  a <- ma and b <- mb and c <- mc
  pure (f a b c)
}

// Choice fold `msum`
msum : Alternative m => List (m a) -> m a
let msum = List.fold_right or_else nothing _
```

---

# Part II: A catalog of standard monads

Each monad below encapsulates one computational strategy:

| Monad | Computation type | Binding strategy (`flat_map`) |
| - | - | - |
| `Identity a` | Pure value (transformer base) | Applies `f` directly to the wrapped value |
| `Option a` | Computations that may have no answer | `None` bypasses `f`; `Some x` feeds `x` to `f` |
| `Result e a` | Computations that may fail with `e` | `Err e` bypasses `f`; `Ok x` feeds `x` to `f` |
| `List a` / `Seq a` | Non-deterministic / multi-result search | Applies `f` to every branch and joins results (lazily for `Seq`) |
| `Eff r e a` | Effectful computations with services `r` and errors `e` | Runs in order inside Flick's effect runtime |
| `State s a` | Computations threading state `s` | Feeds `(value, next_state)` into the next transition |
| `Reader r a` | Computations reading shared environment `r` | Passes the same environment `r` to both steps |
| `Writer w a` | Computations accumulating a `Monoid w` log | Runs `f` and combines logs with `combine` |
| `Cont r a` | Continuation-passing computations (`call_cc`) | Inserts `f` into the continuation chain |

## The `Identity` monad

`Identity a` adds no effect at all: `flat_map f (Identity x)` is simply `f x`.
Its real job is serving as the pure base monad underneath a transformer stack
(for instance, `State s a` is `StateT s Identity a`).

```flick
type Identity a = Identity a
  deriving Eq, Show

run_identity : (Identity a)^c -> a^c
let run_identity (Identity value) = value

instance Functor Identity =
  let map f (Identity value) = Identity (f value)

instance Applicative Identity =
  let pure value = Identity value
  let map2 f (Identity left) (Identity right) = Identity (f left right)

instance Monad Identity =
  let flat_map f (Identity value) = f value
```

## The `Option` monad

`Option` is built into Flick's Prelude with `Functor`, `Applicative`, `Monad`
and `Alternative`. Here is the classic mail-preferences example combining a
full-name directory, a nickname fallback (`or_else`), and a preferences table:

```flick
import OrderedMap

type MailPref =
  | Html
  | Plain
  deriving Eq, Show

type alias MailSystem = {
  full_names : OrderedMap.OrderedMap String String;
  nicknames : OrderedMap.OrderedMap String String;
  prefs : OrderedMap.OrderedMap String MailPref;
}

get_mail_pref : MailSystem -> String -> Option MailPref
let get_mail_pref sys name = do {
  addr <- or_else (OrderedMap.get name sys.full_names) (OrderedMap.get name sys.nicknames)
  OrderedMap.get addr sys.prefs
}
```

## The Error (`Result`) monad and `MonadError`

Flick's `Result e` is already a Prelude `Monad`. Defining a `MonadError` class
with a functional dependency `| m -> e` gives `throw_error` and `catch_error`
for `Result e` — and later for transformer stacks too.

Here is the hexadecimal parser example from *All About Monads*, recording the
exact character index of an invalid digit and recovering with `catch_error`:

```flick
class Monad m => MonadError (m : Type -> Type) e | m -> e =
  throw_error : forall c a. e^c -> (m a)^c
  catch_error : forall c d a. (e^v -> (m a)^(c + v))^c -> (m a)^d -> (m a)^(c + d)

instance MonadError (Result e) e =
  let throw_error = Err
  let catch_error handler = fun
    | Err problem -> handler problem
    | Ok value -> Ok value

type alias ParseError = { location : Int; reason : String }

hex_digit_value : String -> Option Int
let hex_digit_value ch =
  match ch with
  | "0" -> Some 0
  | "1" -> Some 1
  | "2" -> Some 2
  | "3" -> Some 3
  | "4" -> Some 4
  | "5" -> Some 5
  | "6" -> Some 6
  | "7" -> Some 7
  | "8" -> Some 8
  | "9" -> Some 9
  | "a" | "A" -> Some 10
  | "b" | "B" -> Some 11
  | "c" | "C" -> Some 12
  | "d" | "D" -> Some 13
  | "e" | "E" -> Some 14
  | "f" | "F" -> Some 15
  | _ -> None

parse_hex_digit : String -> Int -> Result ParseError Int
let parse_hex_digit ch idx =
  match hex_digit_value ch with
  | Some d -> pure d
  | None -> throw_error { location = idx; reason = "Invalid character '\{ch}'" }

parse_hex : String -> Result ParseError Int
let parse_hex input =
  let chars = String.split "" input
  go : List String -> Int -> Int -> Result ParseError Int
  let rec go rest acc idx =
    match rest with
    | [] -> pure acc
    | [c, ...cs] -> do {
      d <- parse_hex_digit c idx
      go cs (acc * 16 + d) (idx + 1)
    }
  go chars 0 1

convert_hex : String -> String
let convert_hex input =
  let handled =
    catch_error
      (fun err -> pure "At index \{err.location}: \{err.reason}")
      (map show (parse_hex input))
  Result.with_default "" handled
```

## The `List` (and `Seq`) monad

Ambiguous parsing is the classic showcase for `List` as a non-deterministic
monad. `"dead"` can parse as both a hexadecimal integer (`57005`) and a word
(`"dead"`); `"10"` parses as decimal `10` and hexadecimal `16`:

```flick
type Parsed =
  | Digit Int
  | Hex Int
  | Word String
  deriving Eq, Show

# hex_digit_value : String -> Option Int
# let hex_digit_value ch =
#   match ch with
#   | "0" -> Some 0 | "1" -> Some 1 | "2" -> Some 2 | "3" -> Some 3 | "4" -> Some 4
#   | "5" -> Some 5 | "6" -> Some 6 | "7" -> Some 7 | "8" -> Some 8 | "9" -> Some 9
#   | "a" | "A" -> Some 10 | "b" | "B" -> Some 11 | "c" | "C" -> Some 12
#   | "d" | "D" -> Some 13 | "e" | "E" -> Some 14 | "f" | "F" -> Some 15
#   | _ -> None
# fold_m : Monad m => (b -> a -> m b) -> b -> List a -> m b
# let rec fold_m step acc xs =
#   match xs with
#   | [] -> pure acc
#   | [x, ...rest] -> do {
#     next <- step acc x
#     fold_m step next rest
#   }
is_ascii_letter : String -> Bool
let is_ascii_letter ch = (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z")

parse_hex_step : Parsed -> String -> List Parsed
let parse_hex_step state ch =
  match state with
  | Hex n ->
    match hex_digit_value ch with
    | Some d -> pure (Hex (n * 16 + d))
    | None -> nothing
  | Digit _ | Word _ -> nothing

parse_digit_step : Parsed -> String -> List Parsed
let parse_digit_step state ch =
  match state with
  | Digit n ->
    match Int.parse ch with
    | Some d -> pure (Digit (n * 10 + d))
    | None -> nothing
  | Hex _ | Word _ -> nothing

parse_word_step : Parsed -> String -> List Parsed
let parse_word_step state ch =
  match state with
  | Word s -> if is_ascii_letter ch then pure (Word (s ++ ch)) else nothing
  | Hex _ | Digit _ -> nothing

parse_char : Parsed -> String -> List Parsed
let parse_char state ch =
  or_else (parse_hex_step state ch) (or_else (parse_digit_step state ch) (parse_word_step state ch))

parse_arg : String -> List Parsed
let parse_arg input = do {
  init <- or_else (pure (Hex 0)) (or_else (pure (Digit 0)) (pure (Word "")))
  fold_m parse_char init (String.split "" input)
}
```

## The `Eff` monad (Flick's counterpart to `IO`)

In Haskell, `IO` is a single monolithic one-way monad for every external side
effect. In Flick, cold effectful computations have type `Eff r e a`, tracking
the **exact** service row `r` (such as `{Host.Console}` or `{Users, Log}`) and
typed error row `e` (such as `{NotFound}`).

`Eff r e` implements `Functor`, `Applicative` and `Monad` in the Prelude, so
generic monadic code works on `Eff r e` directly. Because `Monad (Eff r e)`
fixes one `r` and `e`, everyday Flick code uses direct-style runtime arrows
`->{r; e}` (which automatically join rows across calls) and reaches for
`task { ... }` / `Eff` when storing, passing or combining computations as
values:

```flick
import Host
import Platform

translate_char : List String -> List String -> String -> String
let rec translate_char from_chars to_chars ch =
  match (from_chars, to_chars) with
  | ([], _) -> ch
  | ([x, ...xs], []) -> if x == ch then " " else translate_char xs [] ch
  | ([x, ...xs], [y]) -> if x == ch then y else translate_char xs [y] ch
  | ([x, ...xs], [y, ...ys]) -> if x == ch then y else translate_char xs ys ch

translate_string : String -> String -> String -> String
let translate_string set1 set2 text =
  let from_cs = String.split "" set1
  let to_cs = String.split "" set2
  text
  |> String.split ""
  |> List.map (translate_char from_cs to_cs)
  |> String.join ""

// Cold `Eff` computation built with `task` (preferred over `do` for `Eff`
// because direct calls inside `task` join rows automatically)
print_translated : String -> String -> String -> Eff {Host.Console} none Unit
let print_translated set1 set2 text = task {
  let out = translate_string set1 set2 text
  Platform.stdout_line out
}
```

## The `State` monad

`State s a` threads a state value `s` through pure computations without manual
`(v1, s1)`, `(v2, s2)` plumbing. Here is a deterministic linear-congruential
PRNG threaded through `State Int`:

```flick
# type Identity a = Identity a
# run_identity : (Identity a)^c -> a^c
# let run_identity (Identity value) = value
# instance Functor Identity =
#   let map f (Identity value) = Identity (f value)
# instance Applicative Identity =
#   let pure value = Identity value
#   let map2 f (Identity left) (Identity right) = Identity (f left right)
# instance Monad Identity =
#   let flat_map f (Identity value) = f value
type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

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

class Monad m => MonadState (m : Type -> Type) s | m -> s =
  get : m s
  put : forall c. s^c -> (m Unit)^c

instance Monad m => MonadState (StateT s m) s =
  let get = StateT (fun s -> pure (s, s))
  let put next = StateT (fun _ -> pure ((), next))

// Derive the plain `State` monad by applying `StateT` to `Identity`
type alias State s a = StateT s Identity a

run_state : (State s a)^c -> s^d -> (a, s)^(c + d)
let run_state action initial = run_identity (run_state_t action initial)

// Deterministic PRNG stepping a seed inside `State Int`
next_raw : State Int Int
let next_raw = do {
  seed <- get
  let next = (seed * 1103515245 + 12345) % 2147483647
  let positive = if next < 0 then 0 - next else next
  put positive
  pure positive
}

next_in_range : Int -> Int -> State Int Int
let next_in_range lo hi = do {
  raw <- next_raw
  pure (lo + raw % (hi - lo + 1))
}

type Sample = Sample Int Bool Int
  deriving Show

make_random_sample : Int -> (Sample, Int)
let make_random_sample =
  let gen = do {
    n <- next_in_range 1 100
    flag <- next_in_range 0 1
    m <- next_in_range (0 - n) n
    pure (Sample n (flag == 1) m)
  }
  run_state gen
```

## The `Reader` monad

`Reader r a` models computations that read from a shared immutable environment
`r` and can run sub-computations in a locally modified environment via `local`.

Here is the template-expansion example from *All About Monads*, where included
templates receive extra scoped variable bindings through `local`:

```flick
import OrderedMap

type Reader r a = Reader (r -> a)

run_reader : Reader r a -> r -> a
let run_reader (Reader f) env = f env

instance Functor (Reader r) =
  let map f (Reader g) = Reader (fun env -> f (g env))

instance Applicative (Reader r) =
  let pure a = Reader (fun _ -> a)
  let map2 f (Reader l) (Reader r) = Reader (fun env -> f (l env) (r env))

instance Monad (Reader r) =
  let flat_map f (Reader g) = Reader (fun env -> run_reader (f (g env)) env)

class Monad m => MonadReader (m : Type -> Type) r | m -> r =
  ask : m r
  local : forall c d a. (r^v -> r^(c + v))^c -> (m a)^d -> (m a)^(c + d)

instance MonadReader (Reader r) r =
  let ask = Reader identity
  let local f (Reader g) = Reader (fun env -> g (f env))

asks : forall c m r a. MonadReader m r => (r^v -> a)^c -> (m a)^c
let asks = map _ ask

type Template =
  | Text String
  | Var Template
  | Include Template (List (Template, Template))
  | Compound (List Template)

type alias TemplateEnv = {
  templates : OrderedMap.OrderedMap String Template;
  variables : OrderedMap.OrderedMap String String;
}

add_defs : List (String, String) -> TemplateEnv -> TemplateEnv
let add_defs defs env =
  let updated =
    List.fold_left (fun acc (k, v) -> OrderedMap.insert k v acc) env.variables defs
  { ...env; variables = updated }

# sequence_m : Applicative m => List (m a) -> m (List a)
# let sequence_m =
#   List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _
# map_m : Applicative m => (a -> m b) -> List a -> m (List b)
# let map_m f xs = sequence_m (List.map f xs)
resolve : Template -> Reader TemplateEnv String
let rec resolve = fun
  | Text s -> pure s
  | Var name_tpl -> do {
    name <- resolve name_tpl
    found <- asks (OrderedMap.get name _.variables)
    pure (Option.with_default "" found)
  }
  | Include name_tpl defs -> do {
    name <- resolve name_tpl
    body <- asks (OrderedMap.get name _.templates)
    match body with
    | None -> pure ""
    | Some inner -> do {
      pairs <-
        map_m
          (fun (k_tpl, v_tpl) -> do {
            k <- resolve k_tpl
            v <- resolve v_tpl
            pure (k, v)
          })
          defs
      local (add_defs pairs) (resolve inner)
    }
  }
  | Compound parts -> map (String.join "") (map_m resolve parts)
```

## The `Writer` monad

`Writer w a` carries a value paired with an accumulated log `w` constrained by
Flick's standard `Monoid w` (`empty` and `combine`). Here is the packet-filter
firewall example with `tell`, `listen`, `pass` and `censor`:

```flick
type Writer w a = Writer (a, w)

run_writer : Writer w a -> (a, w)
let run_writer (Writer pair) = pair

instance Functor (Writer w) =
  let map f (Writer (a, w)) = Writer (f a, w)

instance Monoid w => Applicative (Writer w) =
  let pure a = Writer (a, empty)
  let map2 f (Writer (a, w1)) (Writer (b, w2)) = Writer (f a b, combine w1 w2)

instance Monoid w => Monad (Writer w) =
  let flat_map f (Writer (a, w1)) =
    let (b, w2) = run_writer (f a)
    Writer (b, combine w1 w2)

class (Monad m, Monoid w) => MonadWriter (m : Type -> Type) w | m -> w =
  tell : forall c. w^c -> (m Unit)^c
  listen : forall c a. (m a)^c -> (m (a, w))^c
  pass : forall c d a. (m (a, (w -> w)^c))^d -> (m a)^(c + d)

instance Monoid w => MonadWriter (Writer w) w =
  let tell w = Writer ((), w)
  let listen (Writer (a, w)) = Writer ((a, w), w)
  let pass (Writer ((a, modify), w)) = Writer (a, modify w)

censor : MonadWriter m w => (w -> w) -> m a -> m a
let censor f action = pass (map (_, f) action)

// Firewall packet filtering example
type Action =
  | Accept
  | Reject

type alias Packet = { src : String; dst : String; payload : String }
type alias Rule = { action : Action; match_src : String; log_it : Bool }
type alias LogEntry = { count : Int; msg : String }

log_msg : String -> Writer (List LogEntry) Unit
let log_msg msg = tell [{ count = 1; msg }]

filter_one : List Rule -> Packet -> Writer (List LogEntry) (Option Packet)
let filter_one rules packet =
  match List.find (_.match_src == packet.src) rules with
  | None -> do {
    log_msg "DROPPING UNMATCHED PACKET from \{packet.src}"
    pure None
  }
  | Some rule -> do {
    if rule.log_it then log_msg "MATCH \{rule.match_src} -> \{packet.dst}" else pure ()
    match rule.action with
    | Accept -> pure (Some packet)
    | Reject -> pure None
  }
```

## The Continuation monad (`Cont`)

`Cont r a` represents a computation in continuation-passing style (CPS):
given a continuation `a -> r` describing "the rest of the computation", it
produces the final result `r`.

`call_cc` ("call with current continuation") hands the current escape
continuation `exit` to your block so you can jump straight out from nested
computations:

```flick
type Cont r a = Cont ((a -> r) -> r)

run_cont : (Cont r a)^c -> (a -> r) -> r^c
let run_cont (Cont f) k = f k

instance Functor (Cont r) =
  let map f (Cont c) = Cont (fun k -> c (fun a -> k (f a)))

instance Applicative (Cont r) =
  let pure x = Cont (_ x)
  let map2 f (Cont ca) (Cont cb) = Cont (fun k -> ca (fun a -> cb (fun b -> k (f a b))))

instance Monad (Cont r) =
  let flat_map f (Cont c) = Cont (fun k -> c (fun a -> run_cont (f a) k))

call_cc : ((a -> Cont r b) -> Cont r a) -> Cont r a
let call_cc f = Cont (fun k -> run_cont (f (fun a -> Cont (fun _ -> k a))) k)

// Nested escape continuations (Example 18 from All About Monads):
// `exit1` escapes both scopes; `exit2` escapes only the inner scope.
inner_step : Int -> List String -> (String -> Cont String Unit) -> Cont String Int
let inner_step n half_digits exit1 =
  call_cc (fun exit2 -> do {
    if List.length half_digits < 3 then exit2 (List.length half_digits) else pure ()
    if List.length half_digits < 5 then exit2 n else pure ()
    if List.length half_digits < 7 then
      exit1 (String.join "" (List.reverse half_digits))
    else
      pure ()
    pure (List.length half_digits * 10)
  })

describe_number : Int -> String
let describe_number n =
  run_cont
    (do {
      str <-
        call_cc (fun exit1 -> do {
          if n < 10 then exit1 (show n) else pure ()
          let half_digits = String.split "" (show (n / 2))
          n_prime <- inner_step n half_digits exit1
          pure "(digits = \{List.length half_digits}) \{n_prime}"
        })
      pure "Answer: \{str}"
    })
    identity
```

Note that for real-world early exit in Flick application code, an algebraic
`abort` effect (`effect Escape = abort escape : forall b. String ->{} b`) is
usually much clearer than manual `Cont` and `call_cc` — see
[The Knight's Tour](../the-knights-tour/#second-solution-early-exit-with-an-algebraic-abort-effect).

---

# Part III: Monads in the real world

## Combining monads and monad transformers

Real programs rarely need only *one* computational feature: you often want
state **and** backtracking, or configuration **and** logging **and** errors.

Trying to combine two monads manually by nesting `Cont (Eff r e String) (Eff r e Int)`
quickly turns every line into wrapper plumbing. **Monad transformers** solve
this by parameterizing each monad over an arbitrary inner monad
`m : Type -> Type`:

| Standard monad | Transformer | Plain representation | Transformed representation |
| - | - | - | - |
| `Option` | `MaybeT m a` | `Option a` | `m (Option a)` |
| `Result e` | `ExceptT e m a` | `Result e a` | `m (Result e a)` |
| `State s` | `StateT s m a` | `s -> (a, s)` | `s -> m (a, s)` |
| `Reader r` | `ReaderT r m a` | `r -> a` | `r -> m a` |
| `Writer w` | `WriterT w m a` | `(a, w)` | `m (a, w)` |
| `Cont r` | `Cont (m r) a` | `(a -> r) -> r` | `(a -> m r) -> m r` |

In Flick, `MonadTrans` uses a quantified superclass constraint to prove that
applying `t` to any `Monad m` produces a `Monad (t m)`:

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
```

And lifting an `Eff` action into `Cont (Eff r e res)` (Example 21 from *All
About Monads*) works with `bind_eff`:

```flick
# type Cont r a = Cont ((a -> r) -> r)
# run_cont : (Cont r a)^c -> (a -> r) -> r^c
# let run_cont (Cont f) k = f k
# instance Functor (Cont r) =
#   let map f (Cont c) = Cont (fun k -> c (fun a -> k (f a)))
# instance Applicative (Cont r) =
#   let pure x = Cont (_ x)
#   let map2 f (Cont ca) (Cont cb) = Cont (fun k -> ca (fun a -> cb (fun b -> k (f a b))))
# instance Monad (Cont r) =
#   let flat_map f (Cont c) = Cont (fun k -> c (fun a -> run_cont (f a) k))
# call_cc : ((a -> Cont r b) -> Cont r a) -> Cont r a
# let call_cc f = Cont (fun k -> run_cont (f (fun a -> Cont (fun _ -> k a))) k)
lift_eff_cont : Eff re ee a -> Cont (Eff re ee res) a
let lift_eff_cont ma = Cont (bind_eff ma _)

cont_with_eff : Int -> Eff none none String
let cont_with_eff n =
  run_cont
    (do {
      s <-
        call_cc (fun exit -> do {
          if n < 10 then exit (show n) else pure ()
          doubled <- lift_eff_cont (pure (n * 2))
          pure (show doubled)
        })
      pure "Answer: \{s}"
    })
    pure
```

## Anatomy of `StateT` — and `StateT` over `List` (the Kalotan puzzle)

When `StateT s` wraps an `Alternative` monad such as `List`, every `or_else`
**forks** the state along both branches, while `nothing` (and `if cond` guards
in `do`) prunes inconsistent branches automatically:

```flick
class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state_t (StateT step) initial = step initial

eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)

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

instance (Monad m, Alternative m) => Alternative (StateT s m) =
  let nothing = StateT (fun _ -> nothing)
  let or_else (StateT l) (StateT r) = StateT (fun s -> or_else (l s) (r s))

instance MonadTrans (StateT s) =
  let lift action =
    StateT (fun s -> do {
      value <- action
      pure (value, s)
    })
```

Now apply `StateT ProblemState List` directly to the classic **Kalotan logic
puzzle** from Example 24 of *All About Monads* (males always tell the truth;
females never make two consecutive true statements or two consecutive false
statements; parent 1 says *"Kibi said: 'I am a boy'"*; parent 2 says *"Kibi is
a girl. Kibi lied."*):

```flick
import OrderedMap

# type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))
# run_state_t : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
# let run_state_t (StateT step) initial = step initial
# eval_state_t : Functor m => s^d -> (StateT s m a)^c -> (m a)^(c + d)
# let eval_state_t initial action = map (fun (value, _) -> value) (run_state_t action initial)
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
# instance (Monad m, Alternative m) => Alternative (StateT s m) =
#   let nothing = StateT (fun _ -> nothing)
#   let or_else (StateT l) (StateT r) = StateT (fun s -> or_else (l s) (r s))
type Predicate =
  | Is String String
  | Equal String String
  | And Predicate Predicate
  | Or Predicate Predicate
  | Not Predicate

type alias Vars = OrderedMap.OrderedMap String String
type alias ProblemState = { vars : Vars; constraints : List Predicate }
type alias NDS a = StateT ProblemState List a

implies : Predicate -> Predicate -> Predicate
let implies a b = Not (And a (Not b))

xor_pred : Predicate -> Predicate -> Predicate
let xor_pred a b = Or (And a (Not b)) (And (Not a) b)

check_pred : Predicate -> Vars -> Option Bool
let rec check_pred pred vars =
  match pred with
  | Is v expected -> map (== expected) (OrderedMap.get v vars)
  | Equal v1 v2 -> map2 (==) (OrderedMap.get v1 vars) (OrderedMap.get v2 vars)
  | And p1 p2 -> map2 (fun a b -> a && b) (check_pred p1 vars) (check_pred p2 vars)
  | Or p1 p2 -> map2 (fun a b -> a || b) (check_pred p1 vars) (check_pred p2 vars)
  | Not p -> map not (check_pred p vars)

get_st : NDS ProblemState
let get_st = StateT (fun s -> [(s, s)])

put_st : ProblemState -> NDS Unit
let put_st next = StateT (fun _ -> [((), next)])

set_var : String -> String -> NDS Unit
let set_var name value = do {
  st <- get_st
  put_st { ...st; vars = OrderedMap.insert name value st.vars }
}

is_consistent : Bool -> NDS Bool
let is_consistent allow_partial = do {
  st <- get_st
  let checks = List.map (fun p -> Option.with_default allow_partial (check_pred p st.vars)) st.constraints
  pure (List.all identity checks)
}

try_all_values : String -> NDS Unit
let try_all_values var = do {
  or_else (set_var var "male") (set_var var "female")
  ok <- is_consistent true
  if ok
  pure ()
}

said : String -> Predicate -> Predicate
let said speaker stmt = implies (Is speaker "male") stmt

said_both : String -> Predicate -> Predicate -> Predicate
let said_both speaker p1 p2 =
  And
    (implies (Is speaker "male") (And p1 p2))
    (implies (Is speaker "female") (xor_pred p1 p2))

lied : String -> Predicate -> Predicate
let lied speaker stmt = xor_pred (And (said speaker stmt) (Not stmt)) (And (said speaker (Not stmt)) stmt)

solve_kalotan : Option (List (String, String))
let solve_kalotan =
  let problem = {
    vars = OrderedMap.empty;
    constraints = [
      Not (Equal "parent1" "parent2"),
      said "parent1" (said "child" (Is "child" "male")),
      said_both "parent2" (Is "child" "female") (lied "child" (Is "child" "male")),
    ];
  }
  let search = do {
    try_all_values "parent1"
    try_all_values "parent2"
    try_all_values "child"
    ok <- is_consistent false
    if ok
    st <- get_st
    pure (Seq.to_list (OrderedMap.to_seq st.vars))
  }
  List.head (eval_state_t problem search)
```

`solve_kalotan` finds the unique solution: `parent1` is `"female"`, `parent2`
is `"male"`, and `child` (Kibi) is `"female"`.

## Managing the transformer stack

### Selecting the correct order

When stacking transformers, **order changes semantics**:

- `StateT s (Result e) a` unfolds to `s -> Result e (a, s)`: a failure returns
  `Err e` and discards the intermediate state.
- `ExceptT e (State s) a` unfolds to `s -> (Result e a, s)`: a failure still
  returns the state reached up to the point of failure.

Choose the order that matches whether state should roll back or survive an
error.

### Multi-transformer stacks (`WriterT` + `StateT` + `List`) and lifting

Stacking `WriterT (List String)` on top of `StateT QueensState List` lets an
N-Queens search both backtrack through candidate placements and keep a trace
log for each surviving branch, while capability classes (`MonadState`,
`MonadWriter`) keep helper functions independent of the concrete stack order:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
# class Monad m => MonadState (m : Type -> Type) s | m -> s =
#   get : m s
#   put : forall c. s^c -> (m Unit)^c
# class (Monad m, Monoid w) => MonadWriter (m : Type -> Type) w | m -> w =
#   tell : forall c. w^c -> (m Unit)^c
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
# instance Monad m => MonadState (StateT s m) s =
#   let get = StateT (fun s -> pure (s, s))
#   let put next = StateT (fun _ -> pure ((), next))
type WriterT w (m : Type -> Type) a = WriterT (m (a, w))

run_writer_t : (WriterT w m a)^c -> (m (a, w))^c
let run_writer_t (WriterT action) = action

instance Functor m => Functor (WriterT w m) =
  let map f (WriterT action) = WriterT (map (fun (a, w) -> (f a, w)) action)

instance (Monoid w, Applicative m) => Applicative (WriterT w m) =
  let pure a = WriterT (pure (a, empty))
  let map2 f (WriterT l) (WriterT r) =
    WriterT (map2 (fun (a, w1) (b, w2) -> (f a b, combine w1 w2)) l r)

instance (Monoid w, Monad m) => Monad (WriterT w m) =
  let flat_map f (WriterT action) =
    WriterT
      (do {
        (a, w1) <- action
        (b, w2) <- run_writer_t (f a)
        pure (b, combine w1 w2)
      })

instance Monoid w => MonadTrans (WriterT w) =
  let lift action = WriterT (map (_, empty) action)

instance (Monoid w, Monad m) => MonadWriter (WriterT w m) w =
  let tell w = WriterT (pure ((), w))

instance (Monoid w, MonadState m s) => MonadState (WriterT w m) s =
  let get = lift get
  let put next = lift (put next)

// Concrete stack: WriterT over StateT over List
type alias QueensState = { placed : List (Int, Int) }
type alias QueensM a = WriterT (List String) (StateT QueensState List) a

// Give deep lifts a clear domain name rather than repeating `lift (lift ...)`
choose_col : List Int -> QueensM Int
let choose_col cols = lift (lift cols)

prune_branch : QueensM Unit
let prune_branch = lift (lift [])

attacks : (Int, Int) -> (Int, Int) -> Bool
let attacks (r1, c1) (r2, c2) =
  let dr = r1 - r2
  let dc = c1 - c2
  c1 == c2 || dr == dc || dr == 0 - dc

place_queen : Int -> Int -> QueensM Unit
let place_queen size row = do {
  st <- get
  col <- choose_col (List.range 0 size)
  let safe = not (List.any (attacks (row, col)) st.placed)
  if safe then
    do {
      tell ["row \{row} -> col \{col}"]
      put { placed = [(row, col)] ++ st.placed }
    }
  else
    prune_branch
}
```

When a function only needs `MonadWriter m (List String)` or `MonadState m Int`,
give it a polymorphic capability signature — and when you do need to lift
across two or more layers, wrap `lift (lift ...)` in one named helper like
`choose_col` so changing the stack touches only that single helper.

## A physical analogy: the assembly line

Think of a monad as a mechanized assembly line:

1. **Trays** (`Tray a`) carry items down a conveyor belt.
2. **A loader** (`pure`) places any raw item into a tray.
3. **A combiner** (`flat_map`) opens each incoming tray, decides whether to
   pass its item to the next worker machine, and puts the result back on the
   belt.

Separating the conveyor/tray machinery from the worker stations means you can
upgrade the trays — for example from `Tray a` (like `Option a`, empty on
failure) to `Tray2 a` (like `Result String a`, carrying a failure report) —
without rewriting the assembly-line sequence:

```flick
type Wood = Wood String
type Chopsticks = Chopsticks String
type Wrapped a = Wrapped a

type Tray a =
  | EmptyTray
  | Contains a

instance Functor Tray =
  let map f = fun
    | EmptyTray -> EmptyTray
    | Contains x -> Contains (f x)

instance Applicative Tray =
  let pure = Contains
  let map2 f l r =
    match (l, r) with
    | (Contains a, Contains b) -> Contains (f a b)
    | _ -> EmptyTray

instance Monad Tray =
  let flat_map f = fun
    | EmptyTray -> EmptyTray
    | Contains x -> f x

make_chopsticks : Wood -> Tray Chopsticks
let make_chopsticks (Wood grain) =
  if grain == "" then EmptyTray else Contains (Chopsticks "rough-\{grain}")

polish_chopsticks : Chopsticks -> Tray Chopsticks
let polish_chopsticks (Chopsticks s) = Contains (Chopsticks "polished-\{s}")

wrap_chopsticks : Chopsticks -> Tray (Wrapped Chopsticks)
let wrap_chopsticks c = Contains (Wrapped c)

assembly_line : Wood -> Tray (Wrapped Chopsticks)
let assembly_line wood = do {
  rough <- make_chopsticks wood
  smooth <- polish_chopsticks rough
  wrap_chopsticks smooth
}
```

Switching `Tray` to `Result String` keeps `assembly_line` identical while
reporting *which* station failed.

## Monads vs Flick's native effects

Both monad transformers and Flick's built-in effect system are first-class
citizens in Flick, and each has a clear sweet spot:

- Reach for **monads and transformers** when modeling pure data-driven
  strategies such as non-determinism (`List`, `Seq`), backtracking search
  (`StateT s List`, `ChoiceT`), parsers, or pure domain interpreters. See the
  complete runnable projects
  [`examples/mtl`](https://github.com/bondiano/flick-lang/tree/main/examples/mtl)
  and
  [`examples/monad-choice`](https://github.com/bondiano/flick-lang/tree/main/examples/monad-choice).
- Reach for **Flick's native `service`, `effect` and typed error rows** when
  structuring applications, I/O, concurrency, resources and tests — you get
  order-independent effect rows, zero `lift` boilerplate, and direct-style
  code. See [Designing a program with effects](../designing-with-effects/) and
  [Effects and errors](../../reference/effects/).

## See also

- [The Monadic Way](../the-monadic-way/) — step-by-step introduction from a
  three-line evaluator to `StateT` and native effects.
- [The Knight's Tour](../the-knights-tour/) — comparing `List`, algebraic
  `abort` effects and lazy `Seq` on one search problem.
- [Classes and instances](../../reference/classes/) — `Functor`, `Applicative`,
  `Monad`, `Alternative`, functional dependencies and quantified constraints.
- [Proofs](../../reference/proofs/) — checking class laws in Flick's proof
  kernel.
- [All About Monads](https://wiki.haskell.org/All_About_Monads) — Jeff
  Newbern's original HaskellWiki tutorial.
