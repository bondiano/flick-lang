---
title: "Ownership, linearity, and borrowing"
---

Flick's ownership layer statically tracks values that must not be duplicated
or silently dropped, alongside [regions and captures](../regions/) and
[scoped resources](../resources/). Ordinary types stay unrestricted; only
types opted into `affine`, `linear`, `Owned`, or `Once` carry move, disposal,
or cardinality rules.

## Source ownership vs. memory-IR reference counting

Source ownership and the Phase M memory IR (`docs/formal/memory.md`) are
distinct contracts:

- **Source ownership permissions (`Dup`, `Discard`)** govern logical protocol
  safety in user code: whether a value may be duplicated (`Dup`) or implicitly
  discarded (`Discard`). They apply identically on JS, Go, and VM targets.
- **Memory-IR RC instructions (`Dup`, `Drop`, `Reuse`)** govern physical heap
  reclamation and FBIP in-place reuse during backend lowering.

Physical sharing or garbage collection never authorizes a source duplication
that `Dup` forbids, and garbage collection does not discharge a `linear`
value's static obligation.

## `linear`, `affine`, `Dup`, and `Discard`

Ownership permissions are modeled by two sealed compiler-derived classes in
`Prelude`:

- `Dup a` — values of `a` may be used more than once.
- `Discard a` — values of `a` may be ignored or dropped without explicit
  consumption.

Neither class permits user-written instances (`FLICK-C004`). Every type
declaration starts unrestricted (`Dup + Discard`) unless restricted:

- `affine type T` removes `Dup` (at-most-once use; dropping is allowed).
- `linear type T` removes both `Dup` and `Discard` (must be consumed along
  every continuing path).

Compound types (tuples, records, ADTs, `Option`, `Result`, `List`) inherit
`Dup` and `Discard` structurally from their fields. An unannotated type
variable in a signature defaults to unrestricted (`Dup + Discard`). Use
explicit binders `forall (affine a).` or `forall (linear a).` to accept
restricted owners:

```flick
linear type Ticket = Ticket Int

affine type Lease = Lease Int

close_ticket : Ticket -> Int
let close_ticket t =
  match t with
  | Ticket n -> n

swap_owners : forall (linear a) (linear b). (a, b) -> (b, a)
let swap_owners (x, y) = (y, x)

drop_affine : forall (affine a). a -> Unit
let drop_affine x = ignore x
```

Using a `!Dup` local after moving it (or reading a `!Dup` element from a
mutable slot or indexed slot during compound assignment) fails with
`FLICK-T106`. Leaving a `!Discard` (`linear`) value unconsumed on scope exit,
wildcard `_`, branch mismatch, early return (`?`), mutable variable or field
overwrite, or mutable indexed overwrite (`arr[i] = v`) fails with
`FLICK-T107`. Storing a handle from an inner `mut` region into an outer
`Local.Array` through `arr[i] = v` is rejected by region escape checking.
In an as-pattern `p as whole`, `whole` retains ownership of the matched value:
wildcards `_` and omitted record fields inside `p` do not discard linear parts
because `whole` still owns them (so `whole` itself must be consumed), while any
inner binder extracted alongside `whole` requires `Dup` (`FLICK-T106`).

## Typestate protocols with `Uncertain` recovery

Linear phantom-indexed types encode state machines where each transition
consumes the previous handle and returns the next phase. Recoverable
failures carry the owner back in a data `Result` or ADT rather than through
effect error rows (preserving `NoCapture`):

```flick
type Writing = Writing

type Sealed = Sealed

type Uncertain = Uncertain

linear type Upload p = Upload Int

type PublishResult =
  | Published Int
  | Rejected (Upload Sealed)
  | Unknown (Upload Uncertain)

write_chunk : Int -> Upload Writing -> Upload Writing
let write_chunk delta u =
  match u with
  | Upload n -> Upload (n + delta)

seal_upload : Upload Writing -> Upload Sealed
let seal_upload u =
  match u with
  | Upload n -> Upload n

publish_upload : Bool -> Upload Sealed -> PublishResult
let publish_upload uncertain u =
  match u with
  | Upload n ->
    if uncertain then Unknown (Upload n) else Published n

reconcile_upload : Upload Uncertain -> Int
let reconcile_upload u =
  match u with
  | Upload n -> n
```

## Callable, task, and lazy cardinality (`Once`)

Consuming a parameter is distinct from how many times a callable or deferred
computation may run:

- A reusable function `Ticket -> Int` can be called many times on distinct
  `Ticket` owners.
- A closure, partial application, or `task { … }` that captures a `!Dup`
  outer value is inferred as `Once (…)` (`linear type Once f`). Reusable
  callables convert to `Once`, never the reverse (`FLICK-T108`).
- `lazy { … }` producing a `!Dup` result or capturing a `!Discard` value is
  single-consumption (`Lazy` / `Once (Lazy …)`). Reassigning a `let lazy mut`
  holding a linear value requires forcing and consuming the prior value first.

```flick
linear type Token = Token Int

consume_token : Token -> Int
let consume_token t =
  match t with
  | Token n -> n

run_once_task : Token ->{} Int
let run_once_task t =
  let job = task { consume_token t }
  await job
```

## Cleanup handoff (`defer` and `errdefer`)

Inside a `scope { … }`:

- `defer { … }` atomically moves captured owners into unconditional scope
  cleanup; the body cannot use them afterward (`FLICK-T106`).
- `errdefer { … }` registers abnormal-exit cleanup while keeping captured
  owners live on the normal path. Competing cleanup handlers (`errdefer`
  plus `defer`, or duplicate `errdefer`) and performing a runtime or fallible
  effect after moving an `errdefer`-guarded owner are rejected (`FLICK-T106`).

```flick
linear type Handle = Handle Int

close_handle : Handle -> Int
let close_handle h =
  match h with
  | Handle n -> n

scoped_handoff : Handle ->{} Int
let scoped_handoff h =
  scope {
    errdefer {
      let _ = close_handle h
      ()
    }
    close_handle h
  }
```

## Handing off exclusive storage (`Owned`)

An `Owned r` handle is minted only where exclusive access is established: a
storage record literal or a mutable record spread whose expected type is
`Owned r`, such as the result of `make_counter` below. An existing
`Local s r` handle or an ordinary mutable record does not become an owner
by an annotation (`FLICK-T003`), and a `foreign pure` function cannot mint
one (`FLICK-F001`).

An owner never holds shared mutable state. No field of an `Owned` record may
reach an ordinary mutable record, a `Local` handle or a `Ref`, directly or
through a list, tuple, record or constructor (`FLICK-T117`). The rule holds
where the record is built, where a signature or annotation names an `Owned`
type, and where using a generic function fixes a type variable so that its
`Owned` type would hold such a field. Nested `Owned` fields, linear values
and immutable data are allowed, so two aliases of one mutable record cannot
be repackaged as one exclusive value.

Every field must also be [`Send`](#storage-capabilities-send-share-deepimmutable),
because a type can reach shared state without showing it. A function or
`task` field needs the qualifier `^{}`: under any other type, its code may
capture a cell that its maker still writes. An opaque type needs a `Send`
contract from its module. `SynchronizedRef` has one, since it orders the
writes of every binding that shares it; `ScopedRef` has none and is rejected.

A transfer consumes the previous binding implicitly. Binding the owner to a
new name, passing it as an argument, destructuring a result that holds it,
matching it with `let … else`, packing it into a record, tuple or
constructor, capturing it in a closure and partially applying a function to
it all move it. A closure or partial application that holds an owner is a
one-shot `Once` callable (`FLICK-T108` where a reusable function is
expected), and a record that holds one is itself `affine`. A later use of
the old binding fails with `FLICK-T106`; the diagnostic marks the use and
labels the transfer site "value moved here".

Control flow is tracked per path:

- A branch that moves the owner makes every later unconditional use invalid,
  and the error points at the move inside the branch.
- A join stays usable when every continuing branch gives an owner back as its
  value. A path that leaves early, such as the fallback of `let … else`, a
  `break` or a `continue`, does not reach the join.
- A loop body cannot move an owner declared outside the loop, unless it is a
  `let mut` binding that the body assigns a new owner before every back-edge.

On a recoverable failure the owner travels with the failure value, never
through an effect error row. An operation that may refuse a transfer returns
the owner in its result: `Queue.offer_owned : forall (e : ErrorRow) (linear a).
Send a => a -> Queue e a ->{Async} Result a Unit` gives `Ok ()` when the queue took the
owner and `Err returned` with the same owner when it did not. The caller's
original binding stays moved on both paths; the owner continues only through
`returned`. A raised error or an `abort` carries no owner back: it drops an
`affine` owner, and it is rejected for a `linear` one (`FLICK-T107`,
`FLICK-T110`).

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump : Owned Counter ->{State} Owned Counter
let bump c =
  c.count = c.count + 1
  c

try_bump : Bool -> Owned Counter ->{State} Result (Owned Counter) (Owned Counter)
let try_bump ok c = if ok then Ok (bump c) else Err c

handoff : Bool ->{State} Int
let handoff ok =
  let first = make_counter 1
  let moved = first
  let back =
    match try_bump ok moved with
    | Ok c -> c
    | Err c -> c
  back.count
```

Using `first` after the transfer to `moved`, or after a branch that consumed
it, is rejected:

```flick fail T106
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
# take : Owned Counter ->{State} Int
# let take c = c.count
consumed_on_a_branch : Bool ->{State} Int
let consumed_on_a_branch flag =
  let first = make_counter 1
  let n = if flag then take first else 0
  n + take first
```

Packing an existing mutable record into an owner is rejected:

```flick fail T117
# type alias Cell = { mut x : Int }
pack : Cell ->{Alloc} Owned { mut inner : Cell }
let pack c = { inner = c }
```

## Bounded synchronous borrows (`borrow_owned`, `borrow_read`)

An `Owned r` handle (`affine type Owned a`) grants exclusive mutable storage
outside a `mut` block. To use it for a while without giving it up, lend it to
a synchronous callback with a callback loan from `Prelude`:

- `borrow_owned : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r ->{mut s} a) ->{} a`
  lends it exclusively: the callback gets a view `Local s r` and may read
  and write its fields under `{mut s}`.
- `borrow_read : forall (linear r) (linear a). Owned r -> Once (forall (s : Region). Local s r -> a) -> a`
  lends it for reading: the callback is pure and reads plain fields only.

Each loan has a fresh region `s` that exists only while the callback runs.
When the callback returns, the owner is usable again and sees every write the
callback made. Multi-line and nested loans can also be written flat with
Flick's existing continuation syntax `use p <- e`, which elaborates directly to
the same callback call with identical single receiver evaluation, loan
lifetime, and diagnostics (dedicated borrow-block syntax was evaluated and
deferred post-freeze in `docs/architecture/borrow-syntax.md` so the core
grammar stays minimal and the callback API remains directly usable):

```flick
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
borrow_with_use : Unit ->{State} Int
let borrow_with_use () =
  let c = make_counter 10
  let n =
    use loc <- borrow_owned c
    loc.count = loc.count + 1
    loc.count
  let id =
    use view <- borrow_read c
    view.id
  ignore c
  n + id
```

The checker keeps the owner and the view apart:

- Nothing that reaches the view may outlive the callback (`FLICK-T118`): not
  the view itself, not a record, tuple or constructor holding it, not a value
  that hides it behind an existential, and not a closure or task over it.
- While the loan is live, the owner is frozen: using it, moving it or lending
  it again inside the callback is rejected (`FLICK-T119`).
- Both diagnostics point at the offending site and at the call where the loan
  starts.
- The callback's row admits only its own region. It cannot suspend or use a
  service (`FLICK-E001`), and an error cannot leave it (`FLICK-E002`). A
  `try`, a loop or a `mut` block inside the callback is fine.

Inside a callback the view may be aliased and passed to `->{mut s}` helpers;
every alias ends with the loan. Loans nest as [described below](#nested-loans).
General non-lexical borrows and borrowing across suspension are out of scope.

```flick
type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump_local : forall (s : Region). Local s Counter ->{mut s} Int
let bump_local loc =
  loc.count = loc.count + 1
  loc.count

borrow_example : Unit ->{State} Int
let borrow_example () =
  let c = make_counter 10
  let n = borrow_owned c bump_local
  let id = borrow_read c .id
  ignore c
  n + id
```

A closure that would read the view after the loan has closed is rejected:

```flick fail T118
# type alias Counter = { id : Int; mut count : Int }
peek_later : Owned Counter ->{State} Int
let peek_later c =
  let read = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  read ()
```

### Nested loans

Loans of different owners nest inside each other's callbacks:

- An exclusive loan may start right inside an exclusive loan's callback. Its
  callback writes its own view and every view around it, at any depth. Each
  view still stays inside its own loan (`FLICK-T118`).
- A shared loan may start in any callback. Inside exclusive loans, its
  callback reads the mutable fields of their views but changes nothing: an
  assignment to such a view, or a call of a `->{mut s}` helper on it, is
  rejected (`FLICK-T119`). Its own view still gives plain fields only.
- Shared loans of one owner nest inside each other.
- Lending an owner that is already lent is rejected at any depth
  (`FLICK-T119`), and so is an exclusive loan inside a shared loan's
  callback, which is pure.
- These rules hold right inside a callback. A loan inside a `mut` block or a
  `->{mut s}` function is an ordinary runtime call (`FLICK-E001`), even when
  that block sits inside a callback.

```flick
# type alias Counter = { id : Int; mut count : Int }
# make_counter : Int ->{Alloc} Owned Counter
# let make_counter id = { id = id; count = 0 }
nested_example : Unit ->{State} Int
let nested_example () =
  let c = make_counter 1
  let d = make_counter 2
  let n =
    borrow_owned c (fun outer ->
      let written =
        borrow_owned d (fun inner ->
          inner.count = outer.count + 1
          outer.count = inner.count
          inner.count
        )
      written + borrow_read d (outer.count + _.id)
    )
  ignore c
  ignore d
  n
```

A shared loan's callback that writes a view around it is rejected:

```flick fail T119
# type alias Counter = { id : Int; mut count : Int }
copy_id : Owned Counter -> Owned Counter ->{State} Int
let copy_id c d =
  let n =
    borrow_owned c (fun outer ->
      borrow_read d (fun view ->
        outer.count = view.id
        view.id
      )
    )
  ignore c
  ignore d
  n
```

### Lending a field

A view's plain field that holds an `Owned` record can be lent in place:
`borrow_owned lo.inner (fun li -> ...)` lends the record `lo.inner` owns, and
takes nothing out of `lo`. The field's loan gets a fresh region, so `li`
stays inside its own callback (`FLICK-T118`), like any view.

- An exclusive loan of a field freezes its view until the callback returns.
  Naming `lo` there, through a helper call or another loan of its fields
  included, is rejected (`FLICK-T119`), and so is any step on the region of
  `lo`, such as a call of a closure that writes it. The views of other
  owners around the loan stay writable, as in nested loans.
- A shared loan of a field leaves its view readable: its callback reads the
  mutable fields of the exclusive views around it, `lo` included, and
  changes nothing.
- Fields nest: `borrow_owned li.deeper (...)` inside the field's callback
  lends the next one, and freezes `li` in turn.
- Inside a shared loan's callback a field is lent only shared; an exclusive
  loan there is rejected (`FLICK-T119`). Inside a `mut` block a loan of a
  field is a runtime call (`FLICK-E001`), as other loans are.

```flick
# type alias Counter = { id : Int; mut count : Int }
# type alias Holder = { tag : Int; mut seen : Int; inner : Owned Counter }
field_example : Owned Holder ->{State} Int
let field_example h =
  let n =
    borrow_owned h (fun lo ->
      let counted =
        borrow_owned lo.inner (fun li ->
          li.count = li.count + 1
          li.count
        )
      lo.seen = counted
      lo.seen + borrow_read lo.inner .id
    )
  ignore h
  n
```

Using the view while its field is lent is rejected:

```flick fail T119
# type alias Counter = { id : Int; mut count : Int }
# type alias Holder = { tag : Int; mut seen : Int; inner : Owned Counter }
peek : Owned Holder ->{State} Int
let peek h =
  let n =
    borrow_owned h (fun lo ->
      borrow_owned lo.inner (fun li ->
        li.count = lo.tag
        li.count
      )
    )
  ignore h
  n
```

## Channels, fibers, and standard library support

- **`Queue`:** `Queue.offer_owned : forall (e : ErrorRow) (linear a). Send a => a -> Queue e a ->{Async} Result a Unit`
  atomically transfers an owner into the queue (`Ok ()`) or returns the exact
  owner on rejection (`Err returned`). For bounded `Suspend` queues where the
  calling fiber may be interrupted while waiting for room,
  `Queue.offer_owned_or_cancel : forall (r : ServiceRow) (e : ErrorRow) (c : CaptureRow) (linear a). Send a => (a ->{r} Unit)^c -> a -> Queue e a ->{Async | r} Result a Unit`
  guarantees single ownership across cancellation:
  - **Pre-acceptance cancellation** (interrupted before a consumer or capacity
    release accepts the offer): the runtime atomically withdraws the parked
    offer and runs `on_cancel message` once uninterruptibly before propagating
    the interruption. No consumer can observe the value, and the caller's old
    binding remains moved.
  - **Post-acceptance cancellation** (interrupted after the offer was accepted
    into the queue buffer or handed to a waiting taker): `on_cancel` does not
    run; the queue (and its consumer via `Queue.take` or recovery via
    `Queue.close_drain`) is the sole remaining owner.
  - **Closed, failed, or dropping queue rejection:** returns `Err message`
    without invoking `on_cancel`, returning the exact value for caller recovery.
  `Queue.take` and `Queue.close_drain` transfer ownership out deterministically
  (an interrupted `Queue.take` never drops a buffered item and wakes the next
  waiting taker). `Queue.peek` requires `Share a` (and `Dup`), and
  `Queue.shutdown` requires `Discard`.
- **`Fiber` and structured concurrency:** `Fiber.spawn`, `Fiber.spawn_once`,
  `FiberHandle.run`, `FiberSet.run`, `FiberMap.run`, `parallel`, `parallel_all`,
  `parallel_results`, `parallel_exits`, `race_success`, `race_first`, `timeout`,
  `timeout_option`, `Effect.race_all`, `Effect.race_all_first`, `Effect.all`,
  `Effect.for_each`, `Effect.partition`, `Effect.validate`, `Effect.filter`,
  `Effect.filter_map_effect`, `Effect.replicate_effect`, and
  `Effect.timeout_or_else` enforce execution-owner boundaries on both their
  captured environments (`Send c` / `Share c`) and their transferred results
  and errors (`Send a`, `Send e`). Even on single-threaded executors (JS and
  VM), capturing a confined alias (`Ref`, `Local`, a mutable record outside
  `Owned`, or an unqualified closure/task passed through a wrapper) is rejected
  (`FLICK-T120` / `FLICK-T121` / `FLICK-G001`), while shareable snapshots
  (`SynchronizedRef`, `Deferred`, `Queue`, `atomic` records, immutable values)
  and eligible moved owners (`Owned`, `linear` via `Fiber.spawn_once`) pass.
  `Fiber.join` transfers a non-`Dup` result once (joining an exclusive
  `Fiber e (Owned r)` twice is `FLICK-T106`), while joining an unrestricted
  immutable result multiple times still works (`Fiber.interrupt` requires
  `Discard`).
  - **Pre-acceptance refusal:** `Fiber.spawn` and `Fiber.spawn_once` against an
    already-closing owner fail before starting the child.
  - **Post-acceptance cancellation:** interrupting a running child triggers its
    `defer`/`errdefer` cleanup once; the parent's old binding moved into
    `spawn_once` remains unavailable.
  - **Cancellation before the first wait:** a child always runs up to its first
    `Async` operation. An interruption that comes earlier, also from an owner
    that closes right after the spawn, takes effect there. Register the
    `defer` or `errdefer` of an owner the child captured before that
    operation, and the owner is released however early the interruption comes.
- **`Option`, `Result`, and `List`:** Ownership-preserving combinators such
  as `Option.map`, `Option.bind`, `Option.to_result`, `Option.to_list`,
  `Option.flatten`, `Option.match_`, `Result.map`, `Result.map_err`,
  `Result.bind`, `Result.flip`, `Result.merge`, `Result.transpose_option`,
  `List.singleton`, `List.initialize`, `List.map`, `List.each`,
  and `List.fold_left` accept `linear` payloads; dropping queries such as
  `Option.is_some`, `Result.is_ok`, and `List.length` accept `affine`
  payloads; aliasing APIs such as `Ref.get` and `Queue.peek` require `Dup`.

## Storage capabilities (`Send`, `Share`, `DeepImmutable`)

Three sealed classes say what a value may do across execution owners. The
compiler derives each from everything a value can reach: its fields, the
payloads of its constructors and the arguments of the types it is made of.
No declaration adds one, and an `instance`, a `deriving` clause or a `via`
for one is rejected (`FLICK-C012`).

| Class | Holds when | Never for |
| - | - | - |
| `DeepImmutable a` | nothing reachable is mutable | a `mut` or `atomic` field, `Ref`, `Local`, `Owned`, a function or computation |
| `Share a` | the value is `Dup` and its only mutable state is `atomic` fields whose payload is `Share` | a `mut` field, `Ref`, `Local`, `Owned`, an `affine` or `linear` value, code without `^{}` |
| `Send a` | the value is `Share`, or an exclusive owner whose contents are `Send` | a `mut` field outside an `Owned` record, `Ref`, `Local`, code without `^{}` |

A `DeepImmutable` value is also `Send`, and it is `Share` when it is `Dup`;
a `Share` value is `Send`. The fields of an `Owned` record move with their
owner, so a mutable field there does not stop `Send`. An atomic field does
not make an ordinary mutable field next to it shareable. A function, a
computation (`Eff`, `Lazy`, `Seq`) or a packed module is never
`DeepImmutable`. It is `Send` and `Share` when its qualifier rules out
[storage only its owner may use](../regions/#storage-only-its-owner-may-use),
which only `^{}` does, and every value it captures has the class. A function
typed `^{s}` or `^c` is never `Send`. Data that keeps functions (`@stores`)
follows the same rule. A recursive type holds a class when
every constructor's fields do, assuming the class for the same type while it
is unfolded. A type whose argument grows on each level, as in
`Nest (List a)` or `Nest (a, a)`, unfolds into ever larger types, and the
check gives up on it. A constructor's own type variables have only the capabilities its
constraints name.

```flick
type alias Point = { x : Int; y : Int }
type alias Hits = { atomic hits : Int; name : String }
type alias Counter = { id : Int; mut count : Int }

type Tree a = Leaf | Node (Tree a) a (Tree a)

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

need_share : Share a => a -> Unit
let need_share _ = ()

need_frozen : forall (affine a). DeepImmutable a => a -> Unit
let need_frozen _ = ()

frozen : Tree Point -> Unit
let frozen = need_frozen

shared : Hits -> Unit
let shared = need_share

moved : Owned Counter -> Unit
let moved = need_send
```

A missing capability is `FLICK-T120` for `Send`, `FLICK-T121` for `Share`
and `FLICK-T122` for `DeepImmutable`. The error names the path from the
value to the part that lacks it:

```flick fail T121
type alias Stats = { atomic hits : Int; mut last : String }

need_share : Share a => a -> Unit
let need_share _ = ()

publish : Stats -> Unit
let publish = need_share
```

Each capability is solved like a class constraint: a signature that needs
one asks for it (`Send a =>`), and a caller proves it for the type it
passes. These checks need no dictionary at run time.

**Opaque and imported types.** Inside its module, an opaque type is derived
from its representation. Its importers cannot see the representation, so its
module publishes a contract with the type: each capability the
representation has when every storage-capable parameter (`Type` or `ErrorRow`)
has it too. An importer reads that contract and checks the arguments; an
opaque wrapper over a `Ref` or a mutable record publishes nothing and has none
of the three. A contract may ask more of an argument than the class it gives:
an `atomic` field of a parameter needs a `Share` payload, so such a type is
`Send` when its argument is `Share`. Imported error types follow the same
split: when an error's constructor is visible (`exposing (Err(..))`),
derivation checks its payload fields directly and reports the path to any
failing field; when an error is imported without its constructor or through a
transitive interface, derivation reads the contract published with its
definition.

**Error rows and capture rows.** `Send`, `Share` and `DeepImmutable` (unlike
`Dup` and `Discard`, which stay restricted to `Type`) accept an `ErrorRow`
argument (`Send e`, `Share e`, `DeepImmutable e`). An error row holds a class
when every error type in the row and every payload it carries holds the class
(vacuously for `none`); an open row checks its concrete entries and its tail,
and a row variable needs a matching given such as `Share e =>`. `Send` and
`Share` (never `DeepImmutable`) also accept a `CaptureRow` argument (`Send c`,
`Share c`): a qualifier governed by a `Send`/`Share` capture-row variable
admits scoped regions (checked by `Fiber.Outlives`) while rejecting owner-local
mutable storage (`Ref`, `Local`, mutable records, and unqualified closures).

**Claimed contracts.** A type whose representation typing cannot see, one
without a body or a native type (`@native when …`), has only the contracts
its declaration claims, apart from the language's own types: scalars,
`String`, `FuncRef`, `ServiceTag`, and `List` and `Redacted` of arguments
that have the capability. `@capability` claims one class; `when` lists the
class each parameter needs, separated by commas:

```flick
@reviewed "native-pool@3.0.1 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
@capability Share when Share a
type Pool a

@reviewed "native-pool@3.0.1 sha256:9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08"
@capability Send when Send k, Send v
type Table k v
```

- A `Share` or `DeepImmutable` claim gives `Send` too, and a `DeepImmutable`
  claim gives `Share` to a type that can be duplicated.
- A type whose body typing sees is derived, and a claim before it is
  `FLICK-S014`; so is a `when` that names something other than a parameter
  of the type, or a class claimed twice.
- A native type has a covering body, which the targets outside its `@native`
  condition run. That body must derive each claim, or the claim is
  `FLICK-T120`, `FLICK-T121` or `FLICK-T122` with the part that lacks it.
- The compiler cannot see the representation a claim is about, so outside
  the built-in modules each claim needs `@reviewed` with the package and the
  SHA-256 of the version someone reviewed (`FLICK-R016`). `@reviewed` stands
  only with the claims of its type.
- An importer reads a claimed contract as it reads a derived one, from the
  interface, and checks the arguments against it.

The standard library claims `DeepImmutable` for `Bytes`, `Duration`,
`DateTime`, `TimeZone`, `Cron`, `BigDecimal`, `RegExp`, `Json` and the
addresses and DNS records of `Net`, whose values never change on any target.
`NonEmpty`, `Chunk`, `NonEmptyChunk` and `Trie` have each class when their
elements have it. `SynchronizedRef`, `SubscriptionRef`, `PubSub`,
`PartitionedSemaphore`, `TxRef`, `TxChunk`, `TxPubSub`, `TxSubscriptionRef`
and `TxPriorityQueue` are `Share` when their parameters are, and
`Semaphore`, `Latch`, `TxSemaphore` and `TxReentrantLock` are `Share`: Go
guards their storage with a lock or a transaction, and JS and the VM run
fibers on one thread. `DeepImmutable` they are never. `Deferred`, `TxDeferred` and `TxQueue` are
`Share` when both their value parameter and their error row are `Share`
(`@capability Share when Share a, Share e`), `Queue` is `Share` when its items
are `Send` and its error row is `Share` (`@capability Share when Send a, Share e`,
because each item moves to at most one taker while `Queue.peek` separately
requires `Share a`), `Fiber.Owner` is `Share`, `Layer.MemoMap` is `Share`, `Exit` is `Send` when `Send a, Send e` and `Share`
when `Share a, Share e`, `Failure` is `Send` when `Send e` and `Share` when
`Share e`, `Fiber.Fiber` is `Send` when its
result and error row are `Send` and `Share` when both are `Share`,
`FiberHandle` and `FiberSet` are `Share` when their result and error row are
`Share` (and `FiberMap` also requires `Share k`), `Arena.Value` is `Send` when
its value is `Send` and `Share` when it is `Share`, `BufferPool` is `Share`
when its element type is `Share`, `Pool` is `Share` when its item and error row
are `Share` (its `make` and `make_with_ttl` take `acquire` under `^{}`),
`Request` has every class its payload has, `Request.Entry` and
`RequestResolver` are `Share` when their payload, value and error row are
`Share` (`RequestResolver` builders take callbacks and tasks under `^{}`), and
`Cache` is `Share` when its key, value and error row are `Share` (its `make`
and `make_with` take callbacks qualified `^{}`, since the cache keeps them).

Types that keep functions claim what the functions they take allow.
`EqHash` is `Share`, because `EqHash.with` takes its equality and hash
under `^{}`. `HashMap` has `Send` and `Share` when its keys and values have
them, and `HashSet` when its elements do. `TxHashMap` and `TxHashSet` are `Share` when their
parameters are. `Schema`, `Url` and `Form` are `Share` whatever their
parameter is: their builders take functions under `^{}`. `PureCodec`, `Codec`
and `FieldCodec` are `Share` when their parameters are, but only under
`^{}`, as other `@stores` data is. The tags `EqHash.Canonical`, `Sql.Pg`,
`Sql.Sqlite`, `Buffer.Managed`, and the `Memory.Placement` location and
direction tags have no values and claim `DeepImmutable`.

## Atomic record fields

Fields declared `atomic` inside a record type (for example `{ atomic hits : Int; label : String }`)
cannot be read or written with ordinary `.field`, `.field =`, or compound
assignment (`FLICK-T003`, `FLICK-T069`). Every access goes through the `Atomic`
module using a statically checked record label (`Record.HasAtomicField l r a`).

Supported scalar representations:

- **`AtomicScalar` (`load_field`, `store_field`, `swap_field`, `compare_and_set_field`, `compare_exchange_field`):**
  `Bool`, `Int` (32-bit signed), `Int8`, `Int16`, `Int64`, `UInt8`, `UInt16`,
  `UInt32`, `UInt64`.
- **`AtomicInt` (`fetch_add_field`, `fetch_sub_field`):** `Int`, `Int8`,
  `Int16`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64` with two's-complement
  wrapping arithmetic at the field's bit width.
- Records whose mutable fields are all `atomic` with `Share` field types derive
  `Share` and `Send`, so they can be shared directly across `Fiber.spawn`.
- On native/Go targets, each `atomic` slot is naturally aligned for its machine
  width and backed by hardware `sync/atomic` primitives; on cooperative
  single-threaded runtimes (JS and VM), each operation executes as one
  indivisible step.

Default operations use sequentially consistent (`SeqCst`) ordering:

| Operation | Constraints | Effect | Result |
| - | - | - | - |
| `Atomic.load_field label r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | Current value `a` |
| `Atomic.store_field label value r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Unit` |
| `Atomic.swap_field label value r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | Previous value `a` |
| `Atomic.fetch_add_field label delta r` | `HasAtomicField l r a`, `AtomicInt a` | `State` | Previous value `a` (wrapping add) |
| `Atomic.fetch_sub_field label delta r` | `HasAtomicField l r a`, `AtomicInt a` | `State` | Previous value `a` (wrapping sub) |
| `Atomic.compare_and_set_field label expected desired r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Bool` (`true` if exchanged) |
| `Atomic.compare_exchange_field label expected desired r` | `HasAtomicField l r a`, `AtomicScalar a` | `State` | `Ok previous` on match, `Err observed` on conflict |

A `load_field` followed by `store_field` is always two separate atomic events
and can lose an update when interleaved with another fiber or thread. The
compiler never lowers a load-plus-store pair into an implicit `fetch_add`; use
an explicit RMW operation whenever read and update must be indivisible.

### Advanced memory orders (`Atomic.Ordered`)

Callers that need explicit memory orders import `Atomic.Ordered`. Static order
tags (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`) are checked at
compile time by `ValidLoadOrder`, `ValidStoreOrder`, `ValidRmwOrder`, and
`ValidCasOrders`; dynamic `MemoryOrder` selections validate before touching
storage via `validate_*` and `try_*` (returning `Err OrderError` without
modifying the field).

Operation-specific legality matrix:

| Operation family | Legal orders | Forbidden orders |
| - | - | - |
| `load_field` | `Relaxed`, `Acquire`, `SeqCst` | `Release`, `AcqRel` (`FLICK-C001` / `InvalidLoadOrder`) |
| `store_field` | `Relaxed`, `Release`, `SeqCst` | `Acquire`, `AcqRel` (`FLICK-C001` / `InvalidStoreOrder`) |
| `swap_field`, `fetch_add_field`, `fetch_sub_field` | `Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst` | None |
| `compare_and_set_field`, `compare_exchange_field` | 9 legal `(success, failure)` pairs below | Any `failure` with release semantics (`Release`, `AcqRel`) or `failure` stronger than `success` (`FLICK-C001` / `InvalidCasFailureOrder`) |

Legal CAS `(success, failure)` pairs:

- `(Relaxed, Relaxed)`
- `(Acquire, Relaxed)`, `(Acquire, Acquire)`
- `(Release, Relaxed)`
- `(AcqRel, Relaxed)`, `(AcqRel, Acquire)`
- `(SeqCst, Relaxed)`, `(SeqCst, Acquire)`, `(SeqCst, SeqCst)`

Backend lowering and strengthening matrix (lowering **never weakens** a
requested order):

| Backend profile | Legal orders accepted | Lowered synchronization | Evidence |
| - | - | - | - |
| `flick/js` (cooperative single-threaded) | All legal load/store/RMW/CAS pairs | Strengthened to `SeqCst` (single-thread total order) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_js_1287`) |
| `flick/go` (`sync/atomic`) | All legal load/store/RMW/CAS pairs | Strengthened to `SeqCst` (Go memory model guarantees sequential consistency for `sync/atomic`) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_go_1287`), `runtime-go/flickrt/atomic_test.go` |
| `flick/vm` & reference model | All legal load/store/RMW/CAS pairs | Strengthened to `SeqCst` (indivisible `RefGet`/`RefSet`/`RefModify` steps) | `flick/tests/atomic_ordered.rs` (`atomic_ordered_runs_on_vm_1287`), `flick-model/tests/atomic_ordered.rs` |

### Versioned snapshot publication (`AtomicRef`)

`AtomicRef a` publishes coherent whole-value `DeepImmutable` snapshots across
fibers and threads (`@capability Send when DeepImmutable a`,
`@capability Share when DeepImmutable a`). Every `make`, `load`, `get`,
`store`, `publish`, `swap`, `compare_and_set`, and `compare_exchange` requires
`DeepImmutable a`, rejecting nested `Ref` cells, mutable or `atomic` records,
writable buffers, `SynchronizedRef`, unannotated opaque handles, and
unconstrained generic payloads (`FLICK-T122` / `FLICK-C001`).

Legacy value-based `Ref.compare_and_set` remains separate in `Ref` (requiring
`Eq a` and comparing payload equality). `AtomicRef` instead mints an immutable
`Snapshot a` on every publication:

- **Coherent whole snapshots:** publishing a composite value such as `(n, n)`
  is atomic; readers never observe a torn pair and may keep an older
  `Snapshot a` indefinitely (`Snapshot a` is itself `DeepImmutable`, `Send`,
  and `Share`).
- **Publication identity and ABA resistance:** `compare_and_set`,
  `compare_exchange`, and `same_publication` compare publication identity, not
  payload equality. After `A -> B -> A`, the stale token from the first `A`
  fails to commit, and payloads require no `Eq` instance.
- **Token validity domain and wrap/reuse policy:** a `Snapshot a` is valid only
  for the `AtomicRef` that minted it; presenting a token from another
  `AtomicRef` always conflicts. On GC backends (`flick/js` and `flick/go`),
  each publication allocates a fresh immutable snapshot node and CAS checks
  node identity (which remains live while held by the caller, so neither
  `A -> B -> A` nor 64-bit `version` wrap can alias live tokens). On VM and the
  reference model, each snapshot carries `(owning_cell, int64_version, value)`
  and checks both `RefSame` owner identity and monotonic 64-bit version.
- **Conformance coverage:** `flick/tests/atomic_ref.rs` (JS, Go, VM whole-pair
  coherence and `A -> B -> A`), `runtime-go/flickrt/atomic_ref_test.go`
  (`go test -race`), and `flick-model/tests/atomic_ref.rs` (model + counted VM).

#### One-shot (`try_modify`) vs retrying (`modify_retry`) updates

`AtomicRef` separates single-attempt and retrying updates so callers never
accidentally rerun side effects or reuse moved captures under contention:

- **`AtomicRef.try_modify` / `try_update` (one-shot):** accepts a pure
  `Once (a -> (b, a))^c` callback, evaluates it at most once against the current
  snapshot, and performs a single versioned CAS. On success it returns
  `Committed result snapshot`; on conflict it discards the unpublished
  candidate and returns `Conflict observed` without retrying. Callers may move
  `affine` or `Owned` captures into the single attempt, while runtime effects
  inside the pure arrow are rejected (`FLICK-E001` / `FLICK-E002`).
- **`AtomicRef.modify_retry` / `update_retry` (retrying):** requires a pure,
  reusable `(a -> (b, a))^{}` callback. On CAS conflict it reloads the newer
  snapshot and recomputes; only the committing attempt's result escapes.
  Runtime effects (`State`, `IO`, `Async`, `mut s`), mutable external captures
  (`Ref`, `Local`), and one-shot `Once` captures (`affine`, `linear`, `Owned`)
  are rejected statically (`FLICK-E001`, `FLICK-E002`, `FLICK-G001`,
  `FLICK-T108`).
- **Defects before CAS:** if the callback raises a defect before CAS executes,
  the current publication and version of the `AtomicRef` stay unchanged.
- **Deterministic conflict hooks:** `try_modify_before_cas` and
  `modify_retry_before_cas` let tests and schedules inject contention or count
  attempts right before CAS while keeping the candidate callback pure
  (`flick/tests/atomic_ref_modify.rs`, `flick-model/tests/atomic_ref_modify.rs`).

#### Reader protection and snapshot reclamation per backend

A reader that pauses immediately after `AtomicRef.load` must still read its
original `Snapshot a` after arbitrary writer replacement and storage churn, and
retired snapshots may be reclaimed only after all applicable reader protections
cease (including reader exit or cancellation):

| Backend profile | Advertised capabilities | Protection & retirement strategy | Verified assumptions & evidence |
| - | - | - | - |
| `flick/js` | `storage.publication`, `storage.publication.gc` | GC rooting of frozen `AtomicRefSnapshot` nodes across cooperative fiber suspension and cancellation | V8/JS GC keeps every live `Snapshot` reachable until dropped or cancelled; `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_js_1290`) |
| `flick/go` | `storage.publication`, `storage.publication.gc` | Concurrent GC rooting across lock-free `atomic.Pointer[AtomicRefSnapshot]` reads | Go tri-color GC roots stack/heap pointers across goroutine preemption and never reuses a live snapshot address; `runtime-go/flickrt/atomic_ref_test.go` (`TestAtomicRefPausedReaderChurnAndGC` under `go test -race`), `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_go_1290`) |
| `flick/vm` | `storage.publication`, `storage.publication.rc` | Protected-acquire Perceus reference counting (`RefGet` dups under the cell step) + verified epoch-based quiescent reclamation protocol (`vm/kernel/src/reclaim.rs`) | Active readers pin their snapshot (`RC >= 1` / epoch guard); cancellation and exit release guards deterministically and quiescence reclaims all retired slots with zero leaks (`Heap::finish()`), bumping versions on slot reuse; `vm/kernel/tests/reclaim.rs`, `flick-model/tests/atomic_reclaim.rs`, `flick/tests/atomic_reclaim.rs` (`atomic_reclaim_runs_on_vm_1290`) |
| `flick/wasm` | *(omits `storage.publication`)* | Unsupported — lacks a verified concurrent publication reclamation strategy | Reports `storage.publication` unsupported during `check_target` before execution; `flick/tests/atomic_reclaim.rs` (`enabled_and_unsupported_profiles_report_publication_reclamation_truthfully_1290`) |

### Progress guarantees per operation and profile (`Atomic.Progress`)

Semantic atomicity and hardware lock-free progress are reported separately by
`Atomic.Progress`, backend `describe()` capabilities, and the machine-readable
report in `flick_backend_support::atomic_progress::profile_report_json`.
Requesting `RequireLockFreeStrict` fails preflight before execution on any
ineligible profile or operation; `RequireLockFreeOrFallback` makes permitted
fallbacks explicitly visible to callers and inspection output. Arbitrary
`modify_retry` callbacks and heap-allocating snapshot publications never
inherit an unconditional lock-free claim.

| Profile | Descriptor progress capabilities | Scalar `load`/`store`/`swap`/`fetch_add`/`CAS` | `AtomicRef.load` | `AtomicRef.store`/`swap`/`CAS` | `AtomicRef.try_modify` / `modify_retry` | Key assumptions & evidence |
| - | - | - | - | - | - | - |
| `flick/go` | `atomic.progress.scalar-lock-free`, `atomic.progress.snapshot-conditional` | **Lock-free** (`Bool`: 1B; `Int8`/`Int16`/`Int`/`UInt8`/`UInt16`/`UInt32`: 4B aligned; `Int64`/`UInt64`: 8B aligned; `SeqCst`) | **Lock-free** (8B `atomic.Pointer.Load`, zero allocation) | **Conditional** (hardware lock-free pointer op; node allocation + Go GC safepoints can block) | **Conditional** (caller callback, allocation, GC safepoints, and contention retries) | `runtime-go/flickrt/atomic.go`, `atomic_ref.go`, `flick-backend-support/tests/atomic_progress.rs` |
| `flick/js` | `atomic.progress.cooperative` | **Cooperative atomic** (`SeqCst`, single-threaded event loop — not preemptive lock-free) | **Cooperative atomic** | **Cooperative atomic** | **Cooperative atomic** | `runtime/src/core/atomic.ts`, `atomic_ref.ts`, `flick/tests/atomic_progress.rs` |
| `flick/vm` | `atomic.progress.cooperative` | **Cooperative atomic** (`SeqCst`, indivisible `RefGet`/`RefSet`/`RefModify` step) | **Cooperative atomic** | **Cooperative atomic** | **Cooperative atomic** | `flick-core/src/opt/perceus/source/std_atomic.rs`, `vm/kernel/src/reclaim.rs` |
| `flick/wasm` | *(none)* | **Unsupported** | **Unsupported** | **Unsupported** | **Unsupported** | `backends/wasm/src/component.rs`, `flick/tests/atomic_progress.rs` |

The table is about storage of one program. [`Js.Shared`](../ffi/#cells-that-workers-share)
is not in it: its cells are for JavaScript workers, and each operation on them
is lock-free.

### Sequential reference oracle and trace replay (`flick-model::atomic_oracle`)

Actual atomic execution histories are checked against the versioned sequential
reference oracle (`ORACLE_VERSION = "0.1.0"` in `flick-model/src/atomic_oracle.rs`)
honoring real-time precedence, versioned snapshot tokens, reclamation
liveness, and ordering litmus specifications. Evidence categories
(`model_checking`, `controlled_schedule`, `litmus`, `stress`) are attributed
separately.

- **Versioned golden & failing-control fixtures (`tests/atomic_oracle/`):**
  - `golden_valid_concurrent.json` — valid concurrent scalar `fetch_add`, forced `A -> B -> A` snapshot CAS, and retained reader snapshot.
  - `control_lost_rmw.json`, `control_torn_snapshot.json`, `control_stale_token.json`, `control_premature_reclaim.json` — failing controls that the oracle must reject and minimize cleanly.
- **Seeded deterministic scenarios & replay:** `ForcedAba`, `PausedReaderChurn`, `CallbackRetryConflict`, and `TwoWriterFetchAdd` record scheduling decisions and replay bit-for-bit from a seed/trace.
- **Replay commands:**
  - Oracle, failing controls, seeded replay, and litmus matrix: `cargo test -p flick-model --test atomic_oracle`
  - Live trace capture & oracle replay across `flick/js`, `flick/go`, and `flick/vm`: `cargo test -p flick --profile e2e --test atomic_oracle_replay -- --include-ignored`

## Arrays shared on one owner (`MutableArray`)

`MutableArray a` is a fixed-length array that outlives a `mut` block. Every
binding of one array sees each write to it; two `make` or `from_list` calls
give independent arrays, and `from_list` and `to_list` copy, so a list never
changes. `get` and `set` have the bounds of `Local.Array`: an index outside
`0 .. length - 1` fails with `Local.Array.IndexError` and changes nothing, and
a negative size makes an empty array.

```flick
module App.Visits exposing (..)

import Local.Array exposing (IndexError)
import MutableArray exposing (MutableArray)

/// One counter for each page, which every holder of the array sees.
visit : MutableArray Int -> Int ->{State; IndexError} Int
let visit pages page =
  let count = MutableArray.get pages page + 1
  MutableArray.set pages page count
  count

twice : Unit ->{State; IndexError} List Int
let twice () =
  let pages = MutableArray.make 3 0
  let alias = pages
  let _ = visit pages 1
  let _ = visit alias 1
  MutableArray.to_list pages
```

The array stays with the code that made it. It is not `Send`, so a fiber
cannot capture one (`FLICK-T120`), and an `Owned` record cannot hold one
(`FLICK-T117`). To move storage to another owner, fill an `OwnedArray` instead
and hand it off; `OwnedArray.thaw (MutableArray.snapshot a)` copies the
elements of an existing array. Choose by where the state lives:

| Array | Lives in | Aliases | Crosses to another owner |
| - | - | - | - |
| `Local.Array` | one `mut` block | yes, in the block | no |
| `MutableArray` | the owner that made it | yes | no |
| `OwnedArray` | the binding that holds it | no | yes, by a move |

The VM, JavaScript and Go run it. Direct Wasm refuses it with `FLICK-P012`.

## Disjoint owned arrays (`OwnedArray`)

`OwnedArray a` (`affine type OwnedArray a`, `@capability Send when Send a`)
represents exclusive ownership of a contiguous half-open range `[start, end)`
of a mutable backing allocation:

- **Consuming split and zero-copy backing reuse:** `OwnedArray.split_at mid arr`
  consumes `arr` and returns disjoint `[start, start + mid)` and
  `[start + mid, end)` sharing the exact same backing (`same_backing == true`,
  zero element copies). Splitting at `0` or `length` yields a valid empty range
  that accepts no writes and rejoins cleanly; nested splits work at arbitrary
  depth. Using the parent after a split or passing an already-consumed piece to
  `join` is rejected at compile time (`FLICK-T106`).
- **Checked provenance rejoin and error preservation:** `OwnedArray.join left right`
  consumes both handles and verifies backing identity (`same_backing`) and
  exact adjacency (`left.end == right.start`) before reconstructing
  `[left.start, right.end)`. Unrelated backings (`UnrelatedBacking`),
  overlapping extents (`Overlapping`), reversed order (`Reordered`), and gaps
  (`NonAdjacent`) are rejected without minting a second owner, returning both
  original handles in `Err`. Out-of-bounds `split_at`, `get`, `set`, and `swap`
  likewise preserve the original owner.
- **Region-scoped synchronous borrowing:** `OwnedArray.borrow` lends a
  `Slice s a` tied to rank-2 region `s`, rejecting any attempt to retain or
  escape the slice after the callback returns.
- **Deep disjointness boundary:** index disjointness alone does not prevent two
  slots from reaching the same writable child. `OwnedArray.make`, `initialize`,
  and `from_list` therefore require `DeepImmutable a` (scalars and immutable
  data — refusing `Ref`, `Local`, mutable records outside `Owned`,
  `SynchronizedRef`, `AtomicRef`, and writable `Buffer.Local.Mutable` with
  `FLICK-T122`), while `from_owned_list` and `initialize_owned` accept
  exclusive `Owned r` elements (`!Dup`, checked by `FLICK-T117` to reach no
  shared mutable storage).
- **Structured parallel chunks (`parallel_chunks`, `try_parallel_chunks`):**
  partitions an `OwnedArray` into fixed deterministic half-open ranges
  `OwnedArray.chunk_ranges len chunk_size` (independent of worker count), lends
  each worker one checked disjoint `Slice s a`, and rejoins all workers before
  returning the reassembled `OwnedArray` (reusing the same backing) and results
  in chunk-index order.
  - **Schedules and worker backends:** `Sequential` and `Workers 1` run
    deterministically on the calling fiber; `Workers n` (`n > 1`) executes real
    concurrent goroutines on `flick/go` (verified race-free with `go run -race`
    across `Workers 1/2/4/8` in `flick/tests/owned_array_parallel.rs`) and
    bounded structured fibers on `flick/js` and `flick/vm`.
  - **Capture, effect, and escape rejection:** `^{}` rejects capturing external
    mutable aliases (`Ref`, `Local`, mutable records -> `FLICK-G001`) and
    non-reusable `Owned` captures (`FLICK-T108`); rank-2 `forall (s : Region).`
    rejects retaining or returning `Slice s a` (`FLICK-T007` / `FLICK-G002`);
    `->{State}` on `parallel_chunks` rejects `IO`/`Async`/`Console`
    (`FLICK-E002`); out-of-bounds chunk writes return `Err IndexOutOfBounds`
    without touching neighboring partitions.
  - **Cancellation, defect, and post-drain recovery:** if a worker fails,
    defects, or is interrupted while another worker is paused, all sibling
    workers are interrupted and drained (`live_writers_after_drain == 0`) before
    exiting; `try_parallel_chunks` exposes the recovered `OwnedArray` in
    `Err (ChunkFailed/Interrupted { partial_writes = true; live_writers_after_drain = 0 }, arr)`
    only after every borrow has ended.

## Copying, freezing and thawing buffers

`Local.Array`, `MutableArray`, `Buffer.Local` and `OwnedArray` name their
conversions alike. What the result shares with its source follows from the name:

| Conversion | Takes | Gives | Storage of the result | Elements |
| - | - | - | - | - |
| `to_list` | a buffer, which stays usable | a list | a copy | any; mutable ones are shared |
| `snapshot` | a buffer, which stays usable | a list that never changes | a copy | `DeepImmutable` |
| `clone` | a buffer, which stays usable | another buffer of its kind | a copy | any; mutable ones are shared |
| `freeze` | an `OwnedArray`, consumed | a list that never changes | not promised | `DeepImmutable` |
| `into_list` | an `OwnedArray`, consumed | a list | not promised | any, `Owned` ones too |
| `thaw` | a list, which stays usable | a new buffer | a copy | `DeepImmutable` |
| `from_list` | a list, which stays usable | a new buffer | a copy | any; mutable ones are shared |

An `OwnedArray` admits less, because two arrays may never reach one mutable
value: its `from_list` and `clone` take `DeepImmutable` elements only, and it has
no `to_list`. Its `snapshot` and `clone` give the owner back beside the result.
A `Buffer.Local` is filled by `make` and `copy` instead of `thaw`.

A copy is a copy of the buffer, not of what its elements lead to:

```flick
module App.Twins exposing (..)

import Local.Array exposing (IndexError)
import MutableArray

type alias Cell = { mut value : Int }

/// Both arrays hold one cell, so this is 7 and not 1.
seen_through_the_source : Unit ->{State; IndexError} Int
let seen_through_the_source () =
  let cell : Cell = { value = 1 }
  let cells = MutableArray.make 1 cell
  let copy = MutableArray.clone cells
  (MutableArray.get copy 0).value = 7
  (MutableArray.get cells 0).value

/// Numbers cannot change: the snapshot stays `[1, 2]`.
snapshot_stays : Unit ->{State; IndexError} List Int
let snapshot_stays () =
  let numbers = MutableArray.thaw [1, 2]
  let before = MutableArray.snapshot numbers
  MutableArray.set numbers 0 9
  before
```

`MutableArray.snapshot cells` would be `FLICK-T122`: contents that somebody can
still change are no snapshot. `freeze` needs the only owner, so that nobody can
write afterwards. It exists for `OwnedArray` alone; a later use of the array is
`FLICK-T106`, inside a loan of it too. A `MutableArray` may have other bindings,
and the array of a `mut` block has none outside it, so there `snapshot` is the
last step. None of these functions promises to reuse the storage or to copy
deeply.

### Reusing the storage

Two more conversions of an `OwnedArray` never copy an element. A
`FrozenArray a` (`affine type`) is an array nobody writes to for now. It has
one owner, and that is the whole proof: `thaw_unique` can give the storage back
to be written, on every target that has `OwnedArray`.

```flick
module App.Reuse exposing (..)

import OwnedArray exposing (OwnedArray)

/// Reads the first element of frozen contents and writes to them again. The
/// storage is the same all the way.
round_trip : OwnedArray Int ->{State} OwnedArray Int
let round_trip a =
  let frozen = OwnedArray.freeze_unique a
  let (_, frozen) = OwnedArray.frozen_get 0 frozen
  OwnedArray.thaw_unique frozen

/// The storage as a list, or a copy of the part this owner has. JavaScript only.
publish : OwnedArray Int ->{State} List Int
let publish a =
  match OwnedArray.freeze_zero_copy a with
  | Ok xs -> xs
  | Err part -> OwnedArray.freeze part
```

| Function | Takes | Gives |
| - | - | - |
| `freeze_unique` | an `OwnedArray`, consumed | a `FrozenArray` |
| `frozen_length`, `frozen_get` | a `FrozenArray` | the answer and the `FrozenArray` |
| `thaw_unique` | a `FrozenArray`, consumed | the `OwnedArray` |
| `share` | a `FrozenArray`, consumed | `Ok` with a list, or `Err` with the `FrozenArray` |
| `freeze_zero_copy` | an `OwnedArray`, consumed | `Ok` with a list, or `Err` with the `OwnedArray` |

`share` and `freeze_zero_copy` turn the storage itself into an ordinary list.

- They need a list and an array to look the same in memory (`storage.reuse`).
  On other targets the build stops at the call with `FLICK-P012` or
  `FLICK-P013`. They never copy instead.
- The range has to cover the whole storage. A part of a split array comes back
  in `Err`, unchanged: `join` the parts first, or use `freeze`.
- An empty array is no exception: its empty storage becomes the empty list.
- There is no way back. A list may have any number of holders, and nothing
  counts them, so `thaw_unique` takes no list, and `thaw` copies it.
- Whatever consumed the array has it for good. A later use of it, or one while
  a slice of it is lent, is `FLICK-T106`.

## Deterministic parallel collections (`Parallel`)

The `Parallel` module builds deterministic parallel collection operations over
disjoint `OwnedArray` partitions using `Parallel.sequential chunk_size`,
`Parallel.workers n chunk_size`, or `Parallel.default_config`:

- **`Parallel.tabulate`, `Parallel.map`, `Parallel.filter`:** require
  `DeepImmutable` elements and pure `^{}` callbacks. Callbacks may capture
  immutable read-only data (such as `List` or `HashMap` lookup tables), while
  runtime effects (`IO`, `State`, `Async`) and mutable or non-duplicable
  captures (`Ref`, `Local`, mutable records, `Owned`) are rejected statically
  (`FLICK-E001`, `FLICK-G001`, `FLICK-T108`, `FLICK-T122`). Output order always
  matches the sequential oracles (`Parallel.tabulate_reference`,
  `Parallel.map_reference`, `Parallel.filter_reference`) regardless of worker
  count or worker completion order.
- **`Parallel.reduce`, `Parallel.scan_inclusive`, `Parallel.scan_exclusive`:**
  use a fixed logical grouping tree determined solely by `config.chunk_size`,
  independent of worker count (`Sequential`, `Workers 1/2/3/4/8`):
  - `Parallel.reduce` returns `zero` on `[]`; on non-empty inputs it reduces
    each logical leaf of `chunk_size` elements left-to-right and combines leaf
    summaries in a fixed level-by-level pairwise binary tree
    (`(L_0 ⊕ L_1), (L_2 ⊕ L_3), ...`), matching `Parallel.reduce_reference`
    bit-for-bit even on non-associative IEEE-754 floating-point sums (e.g.,
    `[1e16, -1e16, 1.0]` with `chunk_size = 2` yields `1.0`, while
    `[0.0, 1e16, -1e16, 1.0]` yields `0.0` at `chunk_size = 2` and `1.0` at
    `chunk_size = 4`).
  - `Parallel.scan_inclusive` computes parallel local inclusive prefixes per
    logical block, scans block totals left-to-right into fixed carries, and
    shifts blocks `k >= 1` in parallel (`[]` -> `[]`), matching
    `Parallel.scan_inclusive_reference`.
  - `Parallel.scan_exclusive` returns `([], zero)` on `[]` and
    `(prefixes_len_n_starting_with_zero, total)` on non-empty inputs, matching
    `Parallel.scan_exclusive_reference`.
- **`Parallel.sort`, `Parallel.sort_by`:** strictly **stable** deterministic
  parallel sorting over private disjoint `OwnedArray` scratch partitions
  (never exposed to callers):
  - **Tie guarantee:** whenever `cmp left right != GT` (`LT` or `EQ`), `left`
    precedes `right`, so equal keys preserve original input index order
    identically across `Sequential`, `Workers 1/2/4/8`, `List.sort_by`, and
    `Parallel.sort_by_reference`.
  - **Pure comparator & fallback policy:** comparators have type
    `(a -> a -> Ordering)^{}`, permitting read-only immutable captures (such
    as priority tables) while rejecting `IO`/`State`/`Async` and mutable or
    `Owned` captures (`FLICK-E001`, `FLICK-G001`, `FLICK-T108`, `FLICK-T122`).
    Single-worker (`Sequential` / `Workers 1`) and small-input fallback paths
    run the same stable merge discipline with identical results; multi-worker
    `flick/go` execution is verified race-free with `go run -race` across
    `Workers 1/2/4/8` in `flick/tests/parallel_sort.rs`.

## Choosing where state lives

Start from the first row that fits. Each later row lets more code reach the
state and promises less about it.

| The state | Use | Rejected use |
| - | - | - |
| Lives in one call: a counter, an accumulator | A record or `let mut` in `mut { … }` ([private storage](../regions/#private-mutable-storage)) | A closure or result that keeps it: `FLICK-G002` |
| Is a buffer filled in one call | `Local.Array` ([local arrays](../regions/#local-arrays)) | The same |
| Is shared by the code of one fiber | A record with `mut` fields, or `MutableArray` | Capturing it in another fiber: `FLICK-T120` |
| Has one user at a time and moves between stages or fibers | [`Owned r`](#handing-off-exclusive-storage-owned) or `OwnedArray` | Use after the move: `FLICK-T106` |
| Is a number or flag that fibers update together | An [`atomic` field](#atomic-record-fields) | `field = field + 1`: `FLICK-T069` |
| Is a number that JavaScript workers update together | [`Js.Shared`](../ffi/#cells-that-workers-share) | An `atomic` field: another worker does not have it |
| Is an immutable value that fibers replace as a whole | [`AtomicRef`](#versioned-snapshot-publication-atomicref) | A mutable payload: `FLICK-T122` |
| Is the input of independent work | [`Parallel`](#deterministic-parallel-collections-parallel) or `OwnedArray.parallel_chunks` | A callback that captures mutable state: `FLICK-G001` |
| Is a cell with the existing `Ref` contract | `Ref` | Capturing it in another fiber: `FLICK-T120` |

`tests/run/stdlib/storage_choice.fl` uses these places in one program and
prints the same lines on JS, Go and the VM. The tour runs
[the same program](../../tour/storage/).

### What each target runs

| | JS | Go | VM | Direct Wasm |
| - | - | - | - | - |
| `mut { … }`, `Local.Array` | yes | yes | yes | yes |
| Mutable records, `MutableArray` | yes | yes | yes | no: `FLICK-P012` or `FLICK-P013` |
| `Owned`, `OwnedArray` | yes | yes | yes | no: `FLICK-P012` or `FLICK-P013` |
| `atomic` fields, `AtomicRef` | yes | yes | yes | no: `FLICK-P012` or `FLICK-P013` |
| Work of `Workers n` runs at the same time | no: fibers take turns | yes: goroutines | no: fibers take turns | |
| `OwnedArray.split_at` and `join` copy no elements | yes | yes | yes | |
| `freeze_unique` and `thaw_unique` copy no elements | yes | yes | yes | |
| `share` and `freeze_zero_copy` | yes | no: a list has typed elements | no: a list is another object | no |
| `Int` cells that workers share, in `Js.Shared` | yes, where the host shares memory | no: no module `Js` | no: no module `Js` | no: no module `Js` |
| Lock-free progress | `Js.Shared`; the rest is cooperative | scalars; `AtomicRef.load` | no: cooperative | |

The first four rows say that a program gives the same result, not that it runs
in parallel, shares memory or makes lock-free progress. The other rows say
that. The [progress table](#progress-guarantees-per-operation-and-profile-atomicprogress)
has each operation. The table describes the compiler of this version of the
documentation; `Atomic.Progress` answers for the program that is running.

Not available yet: hash maps, queues and builders on local storage, and
exporting a graph from an arena. A `mut` block is always written: the compiler
offers it as a fix (`FLICK-E001`) and never adds one by itself. A spread
`{ ...r; field = value }` of a mutable record makes a new record; nested
mutable values stay shared.

## Foreign ownership contracts (FFI)

Every `foreign` declaration involving borrowed storage (`Local`), unwrapped
storage records, or a non-duplicable (`linear`, `affine`, `Owned`, or `Once`)
type must declare explicit ownership and retention behavior:

- Ordinary records cross untrusted foreign bindings as deep copies; unwrapped
  records containing `mut` or `atomic` fields cannot cross external foreign
  boundaries (`FLICK-F002`).
- Borrowed `Local s r` parameters require `retention call` and (for external
  sources) `reviewed "<fingerprint>"`; `retention owner`, `owned <index>`,
  suspending `Async` calls, and returning `Local` are rejected (`FLICK-F002`).
  Only bindings declaring `mut s` pass `Local s r` by live reference; read-only
  borrows without `mut s` copy on the boundary.
- A `Range u a` or a `Writer u a` lends its elements in place to a function
  with the row `mut u` alone, `retention call` and `reviewed "<fingerprint>"`.
  No other parameter, and not the result, may have a region (`FLICK-F001`);
  see [elements in place](../ffi/#storage-mutation-borrowing-and-retention-at-the-boundary).
- Every non-duplicable parameter needs `owned <index>` (callee consumes it)
  or `retention call` (synchronous borrow only; `Async` is rejected on
  call-borrowed `Owned`) (`FLICK-F002`).
- An argument that `retention call` borrows stays the caller's. A direct call
  with all its arguments borrows a local by its name: the local cannot be
  used until the call returns (`FLICK-T119`) and is live again after it, so a
  `linear` value must still be consumed (`FLICK-T107`). A temporary has no
  owner left to consume it, and neither has an argument of the function used
  as a value or applied to a part of its arguments; a `linear` one is
  `FLICK-T107` there. An argument of type `Once` is consumed all the same.
- A host that consumes the value, keeps it or returns it takes it with
  `owned <index>`. A Go function that takes the `Lease` of a slot of bytes this
  way [returns the slot itself](../ffi/#bytes-in-place), and a JavaScript
  function that takes a [`Js.Buffer`](../ffi/#bytes-on-javascript) keeps its
  memory. A `@native` override takes every `linear` parameter that way: the
  function it replaces has consumed them (`FLICK-F002`).
- `retention owner` on a non-duplicable parameter requires `owned <index>`
  (`FLICK-F002`).
- Direct external non-`effect` bindings reject suspending `Async` callbacks
  (use `Js.promise_callback` or `foreign effect`) and `retention owner` on
  callbacks using `mut s` (`FLICK-F002`).
- `foreign pure` constants cannot have non-duplicable types, and `foreign pure`
  functions cannot mint mutable `Owned` storage (`FLICK-F001`); use
  `foreign effect` (`->{}`).
- External (non-`"flick:*"`) foreigns touching borrowed or non-duplicable
  storage require `reviewed "<fingerprint>"` (`FLICK-F002`). Unannotated
  opaque foreign handles never receive inferred `DeepImmutable`, `Share`, or
  `Send` capabilities (`FLICK-T122`, `FLICK-T121`, `FLICK-T120`).

## Migrating from `Ref` step by step

`Ref` stays supported, and nothing has to move. Its operations keep these
meanings: `Ref.same` compares cells, not contents; `Ref.compare_and_set`
compares contents with their `Eq` instance; `Ref.modify` calls its callback
once. Move one cell at a time, when another storage says more about how the
cell is used:

| Use of `Ref` | Move to | Condition | What changes |
| - | - | - | - |
| A cell that never leaves one function: an accumulator, a loop counter | A `Local` record in a `mut s { … }` block | No closure, task or result keeps the cell after the block | `State` leaves the function's type |
| A cell with one user at a time, passed from stage to stage | An `Owned` record that each stage takes and returns | No second handle is read after the transfer; the fields reach no `Ref`, mutable record or `Local` (`FLICK-T117`) | A use of the old handle is `FLICK-T106`; the owner may cross fibers when its contents are `Send` |
| A value replaced as a whole, while readers keep the version they read | `AtomicRef` | The contents are `DeepImmutable` | `AtomicRef.load` gives a `Snapshot`; an exchange compares publications, not values |
| A cell whose aliases are all meant to see each write in one fiber | Keep `Ref` | | |

```flick
import AtomicRef
import Ref

type alias Counter = { mut count : Int }

// before: a shared cell
sum_ref : List Int ->{State} Int
let sum_ref xs =
  let total = Ref.make 0
  for x <- xs do Ref.update total (+ x)
  Ref.get total

// confined: the cell never leaves the block, so the function is pure
sum_confined : List Int -> Int
let sum_confined xs = mut s {
  let total : Local s Counter = { count = 0 }
  for x <- xs do total.count = total.count + x
  total.count
}

// owner transfer: each stage takes the counter and gives it back
bump_owned : Owned Counter ->{State} Owned Counter
let bump_owned counter =
  counter.count = counter.count + 1
  counter

// snapshot: a reader keeps the pair it loaded while a writer replaces it
kept_snapshot : Unit ->{State} ((Int, Int), (Int, Int))
let kept_snapshot () =
  let cell = AtomicRef.make (1, 1)
  let kept = AtomicRef.load cell
  AtomicRef.store (2, 2) cell
  (AtomicRef.value kept, AtomicRef.get cell)
```

A second handle rules the owner transfer out:

```flick fail T106
# type alias Counter = { mut count : Int }
# bump_owned : Owned Counter ->{State} Owned Counter
# let bump_owned counter =
#   counter.count = counter.count + 1
#   counter
two_handles : Owned Counter ->{State} Int
let two_handles counter =
  let bumped = bump_owned counter
  bumped.count + counter.count
```

Some meanings of `Ref` have no mechanical replacement. Rewrite these uses by
hand, or keep `Ref`:

| `Ref` | Why a rewrite is not mechanical |
| - | - |
| `Ref.compare_and_set cell expected next` | It succeeds when the contents equal `expected` by `Eq`, even if `expected` was built separately or the cell was written in between. `AtomicRef.compare_and_set` takes a `Snapshot` and fails after any publication, also of an equal value. A caller that has only a value has no token to pass. |
| `Ref.modify cell f` | `f` runs once and may capture a `Ref`. `AtomicRef.modify_retry` runs `f` again after each conflict and takes only a callback without captures of mutable or one-shot values. `AtomicRef.try_modify` runs it at most once, but its caller must handle `Conflict`. |
| `Ref.same a b` | `Local` and `Owned` records have no such test. `AtomicRef.same_publication` compares snapshots, so it is false for two publications of one cell. |
| Contents that hold a function, a `Ref` or a mutable record | They are not `DeepImmutable`, so `AtomicRef` rejects them (`FLICK-T122`). |

`tests/run/runtime/ref_legacy.fl` and `ref_migration.fl` run these comparisons
on JS, Go, the VM and the reference model. `ref_callback_calls.fl` counts the
callback's calls on JS and Go, as the counter is a host function.

## Migration guide for generic code

Unrestricted code requires no changes because unannotated type variables
remain `Dup + Discard`. When migrating generic library functions to support
`affine` or `linear` values:

1. Add `forall (linear a).` to functions that move `a` through once without
   duplicating or discarding it.
2. Add `forall (affine a).` to functions that may drop `a` (such as
   `with_default`, `is_some`, or `length`) without duplicating it.
3. Keep unrestricted `a` (requiring `Dup a`) on functions that return shared
   aliases or read a value more than once (`Ref.get`, `Queue.peek`,
   `List.repeat`).
4. Replace callback parameters that are invoked at most once with `Once (...)`
   so callers can pass closures capturing `affine` or `linear` bindings.
