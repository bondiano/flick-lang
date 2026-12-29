---
title: "Collection type classes"
---

Flick shares collection operations across two layers while keeping every
qualified module API (`List.map`, `Chunk.at`, `HashMap.lookup`, `HashSet.member`,
`Trie.get`, `Bytes.at`, `Seq.take`, `NonEmpty.head`) intact:

- **The classes of the Prelude and `Std.Prelude`** ([classes](../classes/#classes))
  cover compatible mapping (`Functor`), left folding (`Foldable`), sequential
  effectful traversal (`Traversable`), applicative/monadic sequencing
  (`Applicative`, `Monad`, `Alternative`), closed `for` iteration
  (`Iterable`), tight indexing (`Index`, `IndexMut`), and associative
  combination (`Semigroup`, `Monoid`).
- **The `std` module `Collections`** defines five small capability classes shared
  by at least two collections under the same laws: `ToSeq`, `Sized`, `Indexed`,
  `Keyed`, and `Member`.

Every capability class uses functional dependencies on the concrete collection
type `c : Type`, so polymorphic collections (`List a`, `Chunk a`,
`HashMap w k v`), single-keyed maps (`Trie v`), and monomorphic packed
collections (`Bytes`, element type `Int`) all participate uniformly. Generic
consumers ask only for the capabilities they need.

## Class hierarchy and superclasses

```text
Prelude (over f : Type -> Type and values a : Type)
  Functor f
    ├── Traversable f
    └── Applicative f
          ├── Monad f
          └── Alternative f
  Foldable f
  Iterable f           (closed: List, Seq — powers native `for`)
  Index c k r v | c -> k r v
    └── IndexMut c k r e v | c -> k r e v
  Semigroup a => Monoid a

Collections (core module, open capability classes over c : Type)
  ToSeq c a | c -> a                  restartable lazy `Seq` traversal (includes `Seq`)
  Sized c                             finite non-negative count (excludes `Seq`)
    ├── Indexed c a | c -> a          zero-based access in 0 .. size - 1
    ├── Keyed c k v | c -> k v        keyed lookup under the collection's own witness
    └── Member c a | c -> a           finite membership under the collection's own equivalence
```

### Why the boundaries are drawn here

- **`ToSeq` versus closed `Iterable`.** `Iterable` is closed (`FLICK-C012`)
  because `for` lowers directly to native iteration over `List` and `Seq`
  without calling `iter`. `ToSeq` is open and converts any collection to a
  restartable, capture-preserving `Seq a`, which itself satisfies `Iterable`,
  so `for x <- Collections.to_seq coll do ...` works for every `ToSeq`
  collection.
- **`Sized` excludes `Seq`.** A `Seq` can be infinite (`Seq.from`,
  `Seq.iterate`, `Seq.repeat`, `Seq.cycle`). Keeping `Sized` (and its
  subclasses `Indexed`, `Keyed`, and `Member`) off `Seq` rejects operations
  that require finiteness — such as `Collections.size`, `Collections.to_list`,
  or `Collections.member` — at compile time.
- **`Functor` on maps only where keys and witness are preserved.**
  `HashMap w k`, `Trie`, and `OrderedMap k` implement `Functor`, `Foldable`,
  and `Traversable` over their values while keeping keys, witness identity
  `w`, and traversal order unchanged. `HashSet w` (and `OrderedSet`)
  intentionally omits `Functor` and `Traversable`: mapping set elements can
  change equality and collapse entries, and requires an explicit target
  witness (`HashSet.map`).
- **`Semigroup` versus `Monoid`.** Non-empty collections (`NonEmpty`,
  `NonEmptyChunk`) implement `Semigroup` without `Monoid`. Witness-carrying
  hash collections (`HashMap w k v`, `HashSet w a`) implement `Semigroup` for
  any witness `w` (combining values of the same witness), and `Monoid` only
  for `EqHash.Canonical` (where `Hash` provides the canonical empty witness).

## Signatures, defaults, and laws

### `Collections.ToSeq c a | c -> a`

```flick
# import Collections
#
check_to_seq : Collections.ToSeq c a => c^d -> (Seq a)^d
let check_to_seq = Collections.to_seq _
```

| Member | Signature | Default |
| - | - | - |
| `to_seq` | `forall d. c^d -> (Seq a)^d` | abstract |
| `first` | `forall d. c^d -> Option a` | `Seq.first (to_seq xs)` |

Superclasses: none.

Laws:

- `first xs == Seq.first (to_seq xs)`.
- **Restartability:** iterating `to_seq xs` more than once yields the same
  elements in the same order without mutating `xs`.
- **Prefix laziness:** `Seq.take n (to_seq xs)` pulls at most `n` elements and
  terminates on infinite `Seq`.
- **Capture preservation:** hidden captures `d` of `xs` remain tracked on the
  returned `(Seq a)^d`, so a scoped sequence cannot escape its `scope`.
- **Order agreement with `Foldable`:** when `f` has both `Foldable f` and
  `ToSeq (f a) a`, `fold step init xs == Seq.fold step init (to_seq xs)`; for
  value-mapped maps (`HashMap w k`, `Trie`, `OrderedMap k`),
  `fold step init m == Seq.fold (fun acc (_, v) -> step acc v) init (to_seq m)`.

### `Collections.Sized c`

| Member | Signature | Default |
| - | - | - |
| `size` | `c -> Int` | abstract |
| `is_empty` | `c -> Bool` | `size xs == 0` |

Superclasses: none.

Laws:

- `size xs >= 0`.
- `is_empty xs == (size xs == 0)`.
- When `ToSeq c a` holds: `to_seq xs` terminates with exactly `size xs` items.
- When `Monoid c` holds: `size empty == 0` and `is_empty empty == true`.

### `Sized c => Collections.Indexed c a | c -> a`

| Member | Signature | Default |
| - | - | - |
| `at` | `Int -> c -> Option a` | abstract |
| `last` | `c -> Option a` | `at (size xs - 1) xs` |

Superclass: `Sized c` (implies `size` and `is_empty`, excludes `Seq`).

Laws:

- **Bounds:** `Option.is_some (at i xs) == (i >= 0 && i < size xs)`.
- **Out-of-bounds:** `at (-1) xs == None` and `at (size xs) xs == None`.
- **Last:** `last xs == at (size xs - 1) xs`.
- **Order agreement with `ToSeq`:** for every `(i, x)` in
  `Seq.enumerate (to_seq xs)`, `at i xs == Some x`, and `at 0 xs == first xs`.

### `Sized c => Collections.Keyed c k v | c -> k v`

| Member | Signature | Default |
| - | - | - |
| `lookup` | `k -> c -> Option v` | abstract |
| `has_key` | `k -> c -> Bool` | `Option.is_some (lookup key m)` |

Superclass: `Sized c`.

Laws:

- `has_key key m == Option.is_some (lookup key m)`.
- **Empty map:** if `is_empty m`, then `lookup key m == None` and
  `has_key key m == false` for every `key`.
- **Witness consistency with `ToSeq`:** when `ToSeq c (k, v)` holds, every
  `(k, v)` yielded by `to_seq m` satisfies `lookup k m == Some v`, and `to_seq m`
  yields `size m` unique keys under `m`'s key equivalence.
- **Coherence with `Functor`:** on maps whose `Functor` preserves keys and
  witness, `lookup k (map f m) == Option.map f (lookup k m)` and
  `size (map f m) == size m`.

### `Sized c => Collections.Member c a | c -> a`

| Member | Signature | Default |
| - | - | - |
| `member` | `a -> c -> Bool` | default signature `(ToSeq c a, Eq a) =>`: `Seq.any (fun y -> eq value y) (to_seq xs)` |

Superclass: `Sized c` (excludes potentially infinite `Seq`).

Instances with their own equality or ordering witness (`HashSet w a`,
`OrderedSet a`) override `member` directly and need no canonical `Eq a`.
Finite sequence types with `ToSeq` and `Eq a` can either override with a
native search or inherit the short-circuiting default.

Laws:

- **Empty collection:** if `is_empty xs`, then `member value xs == false`.
- **Agreement with `ToSeq`:** when `ToSeq c a` holds, `member value xs` is
  `true` iff `to_seq xs` yields an element equivalent to `value` under `xs`'s
  equivalence.

### Prelude algebraic laws

- **`Functor`:** `map identity v == v` and
  `map (fun x -> g (h x)) v == map g (map h v)` (stated as `law` members in
  `Prelude`).
- **`Foldable`:** `fold_map f xs == fold (fun acc x -> combine acc (f x)) empty xs`,
  folding in traversal order.
- **`Traversable`:** `traverse (fun x -> x) xs` preserves `xs` with no effects;
  effects run sequentially in traversal order and short-circuit on the first
  typed failure (`Fail e`).
- **`Semigroup` / `Monoid`:** `combine (combine x y) z == combine x (combine y z)`,
  `combine empty x == x`, and `combine x empty == x` (stated as `law` members
  in `Prelude`).

### `Prelude.Index c k (r : ServiceRow) v | c -> k r v` and `IndexMut`

Tight indexing `c[k]` resolves through `Index` and defaults to `Option v` in
service row `r` (`none` for immutable collections, `{mut s}` for
`Local.Array.Array s a`). On concrete proof-capable collections (`List`,
`Bytes`, `Chunk`, `Buffer`, `HashMap`), `c[k]` is proof-adaptive: when the
path or enclosing loop invariant proves the read and context does not demand
`Option v`, `c[k]` infers `v` directly and lowers to the proven `get`;
otherwise it falls back to `Option v`. The functional dependency `c -> k r v` determines
key, service row, and element type from the container alone, preventing
ambiguity between positional and keyed collections under coherence
(`FLICK-C003`/`FLICK-C004`).

| Class / Member | Signature | Meaning |
| - | - | - |
| `Index.index_get` | `c -> k ->{r} Option v` | total read for `c[k]`, returning `None` when absent or out of bounds |
| `IndexMut.index_set` | `c -> k -> v ->{r; e} Unit` | checked write for `c[k] = v` |
| `IndexMut.index_read_slot` | `c -> k ->{r; e} v` | checked slot read used by compound updates `c[k] op= v` |

Shipped instances:

- `Index` (`r = none`): `List a` (`Int -> a`), `NonEmpty a` (`Int -> a`),
  `Chunk a` (`Int -> a`), `NonEmptyChunk a` (`Int -> a`), `Bytes`
  (`Int -> Int`), `Buffer m n a` (`Int -> a`), `HashMap w k v` (`k -> v`),
  `Ord k => OrderedMap k v` (`k -> v`), `Trie v` (`String -> v`).
- `Index` (`r = {mut s}`) and `IndexMut` (`r = {mut s}`, `e = {IndexError}`):
  `Local.Array.Array s a` (`Int -> a`).

`List` and `Local.Array` lower through direct fast paths without dynamic
dictionary dispatch on concrete types.

### Reads without an `Option`

Indexed collections expose three read shapes with distinct roles:

- `List.at i values` (or unproved `values[i]`) returns `Option a`: use it when
  the index is unchecked or an out-of-bounds read is an expected miss.
- `values[i]?` propagates `None` out of an `Option`-returning function: useful
  when absence is part of normal control flow, but it can hide a broken index
  invariant as an ordinary miss.
- Proved `values[i]` or explicit `List.get i values` returns the element `a`
  itself where the path or loop invariant proves `i >= 0` and
  `i < List.length values`, keeping an ordinary miss (such as an empty search
  interval) separate from an invalid index. When context expects `Option a`
  (`values[i] orelse d`, `match values[i] with | Some …`, `values[i]?`,
  `values[i].?field`), `values[i]` stays `Option a` even under a proof:

```flick
module App.Example exposing (..)

import List

pick : Int -> List Int -> Int -> Int
let pick i xs fallback =
  let n = List.length xs
  if i >= 0 && i < n then xs[i] else fallback
```

`List`, `Bytes`, `Chunk` and `Buffer` have proven `get`, each with its own
length: `List.length`, `Bytes.length`, `Chunk.size` and the visible
`Buffer.length`. Both `i >= 0` and `i < n` must hold on the path of the call,
for that exact index and that exact collection; otherwise the call fails with
`FLICK-T142`, naming the missing inequality. It must be applied to both
arguments where it is written. `HashMap.get key m` works the same way
under `HashMap.has key m`, for a map with the canonical witness; a map after
`insert` or `remove` needs its own test.

Inside structured `loop` and `while` loops over primitive signed 32-bit `Int`
locals and immutable collections, the checker also tracks:

- **Fallthrough past exiting branches:** after `if low >= high then break None`
  (or an analogous `continue` guard), the remaining path carries `low < high`.
- **Inductive loop invariants:** bounds on `let mut` `Int` locals proved at
  loop entry and preserved on every back-edge (normal body fallthrough and
  every reachable `continue`). Pass an immutable `let` binding (such as
  `let middle = …` or a snapshot `let idx = i`) to `get`; passing a
  `let mut` variable directly remains rejected with `FLICK-T142`.
- **Overflow-safe signed 32-bit `Int` arithmetic:** `+`, `-`, and `/` by a
  positive integer constant (`>= 1`) when every intermediate step is proved not
  to wrap in `[-2147483648, 2147483647]`:

```flick
module App.LoopSearch exposing (..)

import List

binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = values[middle]
    if value == target then break (Some middle)
    if value < target then low = middle + 1 else high = middle
  }
```

Wrapping expressions such as `(low + high) / 2`, division by variables or
non-positive constants, overloaded `Numeric`/`Ord` operators, shadowed or
different collections, unsupported loops (`for … do`), any back-edge that
breaks an invariant, or an exhausted analysis budget leave the obligation open
and report `FLICK-T142`; fall back to `List.at` / `values[i] orelse …` where no proof
holds.

Source proofs and runtime check elimination are distinct: `get` keeps
its runtime bounds check in both debug and release builds, so a proof changes
the result type from `Option a` to `a` rather than removing runtime checks in
general. Separately, a release build collapses a direct `List` guard of the
exact shape `i >= 0 && i < List.length xs` (or with a local name for the
length) into one check.

`List.map`, `List.reverse` and `List.sort` keep the length, so after
`let ys = List.map f xs` a check against `List.length xs` also proves a read
of `ys`. `List.filter` and `List.take` may shorten the list, and nothing is
assumed of a function of your own; check against the length of their result.

A release build also keeps a single sort of `Int`s in
`xs |> List.sort |> List.filter p |> List.take n |> List.sort`: the second
one would change nothing. A sort by another order, by a key or after a
`List.map` stays.

## Class-to-instance matrix

Shipped collections are implemented in `core` and `std`.

| Collection | Element / Entry (`ToSeq`) | `Functor` | `Foldable` | `Traversable` | `Semigroup` | `Monoid` | `Iterable` | `ToSeq` | `Sized` | `Indexed` | `Keyed` | `Member` |
| - | - | - | - | - | - | - | - | - | - | - | - | - |
| `List a` | `a` | Yes | Yes | Yes | Yes | Yes | Yes | Yes | Yes | Yes | No | `Eq a =>` |
| `Seq a` | `a` | Yes | Yes (finite) | No | Yes | Yes | Yes | Yes | **No** | No | No | No |
| `NonEmpty a` | `a` | Yes | Yes | Yes | Yes | No | No | Yes | Yes | Yes | No | `Eq a =>` |
| `Chunk a` | `a` | Yes | Yes | Yes | Yes | Yes | No | Yes | Yes | Yes | No | `Eq a =>` |
| `NonEmptyChunk a` | `a` | Yes | Yes | Yes | Yes | No | No | Yes | Yes | Yes | No | `Eq a =>` |
| `HashMap w k v` | `(k, v)` | `HashMap w k` | `HashMap w k` | `HashMap w k` | Yes | `Hash k =>` (`Canonical`) | No | Yes | Yes | No | `(k, v)` | No |
| `HashSet w a` | `a` | **No** | `HashSet w` | No | Yes | `Hash a =>` (`Canonical`) | No | Yes | Yes | No | No | Yes (witness) |
| `Trie v` | `(String, v)` | Yes | Yes | Yes | Yes | Yes | No | Yes | Yes | No | `(String, v)` | No |
| `Bytes` | `Int` (`0..255`) | No | No | No | Yes | Yes | No | Yes | Yes | Yes | No | Yes (`Int`) |
| `PriorityQueue p a` | `(p, a)` | No | No | No | `Ord p =>` | `Ord p =>` | No | `Ord p =>` | Yes | No | No | No |
| `OrderedMap k v` | `(k, v)` | `OrderedMap k` | `OrderedMap k` | `OrderedMap k` | No | No | No | Yes | Yes | No | `Ord k =>` | No |
| `OrderedSet a` | `a` | **No** | Yes | No | No | No | No | Yes | Yes | No | No | `Ord a =>` |

`List`, `Seq`, `NonEmpty`, and `Chunk` also implement `Applicative` and
`Monad` (and `List`, `Seq`, and `Chunk` implement `Alternative`).

## Traversal order, complexity, and effects

| Collection | Traversal order | `to_seq` setup + `k`-item prefix | `size` | `at` / `lookup` / `member` | `combine` | `map` / `fold` / `traverse` |
| - | - | - | - | - | - | - |
| `List a` | index `0 .. n-1` | `O(1) + O(k)` | `O(1)` | `at` `O(1)`, `member` `O(n)` | `O(n + m)` | `O(n)` |
| `Seq a` | producer order (lazy) | `O(1) + O(k)` | — | — | `O(1)` lazy | `map` `O(1)` lazy, `fold` `O(n)` |
| `NonEmpty a` | index `0 .. n-1` | `O(1) + O(k)` | `O(1)` | `at` `O(1)`, `member` `O(n)` | `O(n + m)` | `O(n)` |
| `Chunk a` / `NonEmptyChunk a` | index `0 .. n-1` | `O(1) + O(k log n)` | `O(1)` | `at` `O(log n)`, `member` `O(n)` | `O(1)` / `O(log n)` | `O(n)` |
| `HashMap w k v` | 5-bit HAMT hash order (low to high), insertion order on collisions | `O(1) + O(k)` | `O(1)` | `lookup`/`has_key` `O(1)` avg | `O(m)` right-biased | `O(n)` |
| `HashSet w a` | 5-bit HAMT hash order (low to high), insertion order on collisions | `O(1) + O(k)` | `O(1)` | `member` `O(1)` avg | `O(m)` | `fold` `O(n)` |
| `Trie v` | ascending UTF-16 key order | `O(1) + O(k * L)` | `O(1)` | `lookup` `O(L)` | `O(m * L)` right-biased | `O(n)` / `O(n * L)` |
| `Bytes` | byte index `0 .. n-1` | `O(1) + O(k)` | `O(1)` | `at` `O(1)`, `member` `O(n)` (`O(1)` outside `0..255`) | `O(n + m)` | — |
| `PriorityQueue p a` | ascending `Ord p`, insertion order on equal priorities | `O(1) + O(k log n)` | `O(1)` | — | `O(m + log n)` left-first | — |
| `OrderedMap k v` | ascending `Ord k` | `O(log n) + O(k)` | `O(1)` | `lookup` `O(log n)` | — | `O(n)` |
| `OrderedSet a` | ascending `Ord a` | `O(log n) + O(k)` | `O(1)` | `member` `O(log n)` | — | `fold` `O(n)` |

A lookup can compare every distinct key with the same full hash. When
building a collection from untrusted input, use
`HashMap.from_list_bounded limit entries` or `HashSet.from_list_bounded limit values`.
Both use the canonical instances. They return `Err EqHash.InvalidLimit` for
a nonpositive limit and `Err EqHash.CollisionLimit` before inserting the
first distinct key over the limit for any one hash. Duplicates keep their
position, and the last value for a map key wins. Successful construction
preserves the usual traversal order.

The bound applies only during construction. Later insertions are unrestricted.
The counter table uses space proportional to the number of different hashes.
Limit the input size and the cost of hashing and comparing individual keys
separately.

`PriorityQueue` gives `peek` in `O(1)`, and `push` and `pop` in `O(log n)` in
the worst case, also on old versions. `combine q1 q2` renumbers the `m` pairs
of `q2` after those of `q1`, so on equal priorities the pairs of `q1` leave
first. Two queues are equal by `Eq` when they give the same pairs in the same
order.

`OrderedMap` and `OrderedSet` are weight-balanced trees: `insert`, `remove`,
`min` and `max` take `O(log n)`, also on old versions, which an update leaves
as they were. Keys are equivalent when `compare` gives `EQ`, and a later
binding replaces an earlier one, key and value. `range { minimum; maximum }`
gives the bindings with keys from `minimum` to `maximum`, both included, in
ascending order: it reaches `minimum` in `O(log n)` without reading the keys
before it, so `m` bindings take `O(log n + m)`, and a range whose `minimum`
comes after its `maximum` is empty. `valid` checks the representation, for
tests and debugging.

### Effects, short-circuiting, and captures

- Pure class operations (`to_seq`, `first`, `size`, `is_empty`, `at`, `last`,
  `lookup`, `has_key`, `member`, `Functor.map`, `Foldable.fold`, `combine`,
  `empty`) remain pure and allocate no fibers; `Traversable.traverse` sequences
  effectful steps across any traversable container.
- Concrete collection traversals (`List.map`, `List.filter`, `List.filter_map`,
  `List.flat_map`, `List.fold_left`, `List.each`, `Seq.fold`, `Seq.each`,
  `Collections.fold`, `Collections.each`, `Chunk.each`) accept both pure and
  effectful callbacks. When ownership permits, a pure call uses a
  [specialization](../syntax/#effect-specialization) without runtime wrappers.
  Effectful calls run in traversal order, preserve `{r; e}`, and stop on the
  first typed failure. Deprecated `*_effect` aliases remain for migration.
- Search helpers (`Collections.find`, `Collections.any`, `Collections.all`,
  `Collections.all_in`, and default `Member.member`) short-circuit at the
  first deciding element and work on lazy prefixes.
- Scoped callbacks (`(a ->{r; e} b)^c`, `(b -> a -> b)^c`, `(a -> Bool)^f`)
  and region-holding values (`a^v`, `c^d`) stay bound to their `scope`
  ([qualifiers](../regions/#qualifiers)).

## Generic consumers and examples

`Collections` provides generic consumers constrained only by the minimal
capabilities they need:

- `ToSeq`: `take`, `find`, `any`, `all`, `each`, `fold` (with deprecated
  `each_effect`, `fold_effect` aliases)
- `(Sized, ToSeq)`: `to_list`, `count`
- `Keyed`: `lookup_or`, `lookup_all` (with `ToSeq` over keys)
- `(ToSeq, Member)`: `filter_members`, `all_in`
- `Indexed`: `endpoints`, `nth_from_end`

```flick
import Collections exposing (Keyed(..), Member(..), Sized(..), ToSeq(..))

// Works on any Keyed collection (HashMap with any witness, Trie, OrderedMap).
present_values : Keyed c String Int => List String -> c -> List (String, Int)
let present_values keys m = Seq.to_list (Collections.lookup_all keys m)

// Works on any ToSeq source (including infinite Seq) and any Member filter.
first_three_allowed : (ToSeq c a, Member s a) => s -> c -> List a
let first_three_allowed allowed source =
  Seq.to_list (Seq.take 3 (Collections.filter_members allowed source))

// Works on any ToSeq via `for` because `to_seq` yields a `Seq`.
sum_prefix : ToSeq c Int => Int -> c -> Int
let sum_prefix limit xs =
  let mut total = 0
  let mut seen = 0
  for n <- to_seq xs do {
    if seen >= limit then break
    total = total + n
    seen = seen + 1
  }
  total
```

A custom finite collection inherits `first`, `is_empty`, `last`, and
short-circuiting `member` from defaults:

```flick
import Collections exposing (Indexed(..), Member(..), Sized(..), ToSeq(..))

type Bag a = Bag (List a)

instance ToSeq (Bag a) a =
  let to_seq (Bag xs) = to_seq xs

instance Sized (Bag a) =
  let size (Bag xs) = size xs

instance Indexed (Bag a) a =
  let at index (Bag xs) = at index xs

instance Eq a => Member (Bag a) a

sample : (Bool, Option Int, Option Int, Bool)
let sample =
  let b = Bag [4, 5, 6]
  (is_empty b, first b, last b, member 5 b)
```

Potentially infinite `Seq` refuses `Sized`, and `HashSet` refuses `Functor`:

```flick fail C001
import Collections

let n = Collections.size (Seq.from 0)
```

```flick fail C001
import EqHash
import HashSet

let bad = map (+ 1) (HashSet.from_list EqHash.canonical [1, 2])
```
