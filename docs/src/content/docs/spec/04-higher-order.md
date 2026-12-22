---
title: "Higher-order functions and collection traversal"
source_hash: "7f5a51126fba2ff1"
---

## Pure and effectful traversal

```flick
# type UserId = UserId String
# type alias User = { id : UserId; name : String }
# type error NotFound = NotFound UserId
# service Users =
#   get : UserId ->{; NotFound} User
# normalize_name : String -> String
# let normalize_name = String.trim
#
normalize_names : List String -> List String
let normalize_names = List.map normalize_name _

load_users : List UserId ->{Users; NotFound} List User
let load_users = List.map Users.get _

requests_for : List UserId -> List ((Eff {Users} {NotFound} User)^{})
let requests_for user_ids =
  List.map
    (fun id -> task { Users.get id })
    user_ids

load_users_parallel : List UserId ->{Users; NotFound} List User
let load_users_parallel user_ids =
  parallel_all 8 (requests_for user_ids)
```

`List.map` is unified over pure and effectful callbacks: with a pure callback it lowers directly to the zero-overhead pure implementation without runtime staging; with an effectful callback it runs sequentially from left to right and short-circuits on typed errors. `parallel_all` keeps concurrency explicit with a concurrency limit, and building `requests_for user_ids` does not start the requests. `List.map_effect` remains as a deprecated alias for `List.map`.

```text
List.map :
  forall (r : ServiceRow) (e : ErrorRow) (c : CaptureRow) (linear a) (linear b).
  (a ->{r; e} b)^c -> List a ->{r; e} List b

List.map_effect :
  forall (r : ServiceRow) (e : ErrorRow) (c : CaptureRow) (linear a) (linear b).
  (a ->{r; e} b)^c -> List a ->{r; e} List b
```

Partial application keeps the callback: a later runtime stage needs live what its earlier parameters reach, which elision reads into the signature, so the signature need not write it. After an eager traversal, the resulting `List b` keeps the captures of `b` itself, but need not retain the already executed callback. This is more precise than the general `Functor.map`, which remains pure and allows deferred application.

Because `a -> b` and `a ->{} b` are unified (`#2279`), pure instantiations of unified standard library combinators (`List.map`, `List.filter`, `List.fold_left`, `Option.map`, `Result.map`, `Stream.map`, etc.) dispatch directly to their `@pure_impl` fast paths, keeping a plain calling convention for pure callbacks and runtime staging only when effects or linear ownership require it. Separate `*_effect` functions remain only where the semantics genuinely differ (for example `Effect.filter_map_effect`, `Effect.replicate_effect`, `DateTime.zone_make_named_effect`, `Request.complete_effect`, `Logger.write_effect`, `Codec.catch_decoding_effect`, `Codec.catch_encoding_effect`, `Codec.check_effect`, and distinct `Stream`/`Channel`/`Sink` combinators).

## `do`, `for` and comprehensions

```flick keep
pair_optional : Option a -> Option b -> Option (a, b)
let pair_optional left right =
  match left with
  | None -> None
  | Some x ->
    match right with
    | None -> None
    | Some y -> Some (x, y)
```

With `do` the nested matches become bindings:

```flick
pair_optional : Option a -> Option b -> Option (a, b)
let pair_optional left right =
  do {
    x <- left
    y <- right
    pure (x, y)
  }
```

`do` is sugar over the `Monad` of the Prelude: `p <- e` binds through `flat_map`, a bare expression is sequenced and discarded, `if c` is a guard through `Alternative`, `let` scopes over the rest of the block, and the last expression is the result. Continuations are pure functions, as `flat_map` requires: a runtime call inside a `do` over `Option` is an error (`FLICK-E001`) that suggests binding it before the block. A refutable pattern after `<-` is an error; use `match`. `do` over `Eff` is allowed and gets the lint `FLICK-T029` with a fix to a `task` with direct calls, which join rows that `Monad (Eff r e)` keeps fixed.

Bindings joined with `and`, `x <- a and y <- b`, run independently: neither value sees what the other binds, and `map2` of `Applicative` combines them. A group followed only by `pure e` needs `Applicative` alone, so it fits types that are not monads, such as a validation that collects every error; with more statements after it, the rest is `flat_map` over the tuple of the group. Over `Eff`, `map2` runs the two one after the other; running them concurrently stays explicit with `parallel`.

`for { x <- xs; if p x; y <- ys x } yield e` is a lazy `Seq` compiled to one native generator; `[for … yield e]` is the strict `List`, compiled to a loop. `x <- source` takes the elements of an `Iterable` source (`List`, `Seq`), and a refutable pattern there skips the elements that do not match; `if c` skips the element unless `c`, and `let` scopes over the rest. Without braces the clauses are separated by `;`, and a guard's `if` starts a new one: `[for x <- xs if x > 0 yield x]`. The body of a generator makes Sync calls at most (`->{Atom.Read}`, [Sync stages](../01-direct-calls/#sync-stages)), and only where the stage that builds it may: each step of a lazy `Seq` reads the services of that stage, captured when the `Seq` is built, and a strict list reads them at once. A runtime call may suspend, so it is an error there; iterating a `Seq` again runs its Sync calls again, reading the atoms as they are then. A `Seq` runs its steps later, but they are pure and use no region; one whose steps read atoms holds the reader of the function that builds it, which ends when that function returns, so the sequence cannot leave it (`FLICK-G001`, `FLICK-G002`): iterate it there, pass it to a function that consumes it, or build a list.

`for … do body` in place of `yield e` runs the body, a `Unit` block, for each element right there. Its clauses and body may make runtime calls, which join the rows of the enclosing function.

The cost is a second style next to direct calls; lints keep effectful code on direct calls. The gain is short code for `Option`, `Result`, lists, parsers and user-defined monads.
