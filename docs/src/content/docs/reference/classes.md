---
title: "Classes and instances"
---

Classes are resolved by the checker after types are inferred: every
constraint gets exactly one dictionary, chosen by the instances the module
can see. Service operations are not class methods ([services](../services/#services)).

## Classes

```flick
class Show a =
  show : a -> String

class Eq a => Hash a =
  hash : a -> Int

class Collection c a | c -> a =
  empty : c
  insert : a -> c -> c

class Functor (f : Type -> Type) =
  map : (a -> b) -> f a -> f b

class (forall m. Monad m => Monad (t m)) =>
  MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall m a. Monad m => m a -> t m a
```

A class has one or more parameters of any kind, superclasses before `=>`
and functional dependencies after `|`: `c -> a` says the types at `c`
determine the types at `a`. A superclass may be a plain constraint `C τ̄`
or a parenthesized quantified constraint `(forall ᾱ. P̄ => H)` (for example,
`MonadTrans` guaranteeing `Monad (t m)` for every `Monad m`). Quantified
constraints are allowed in class superclasses (`class` declarations and
`type module` classes), `instance` contexts, function or method signatures
and GADT constructor contexts ([dictionaries in values](#dictionaries-in-values)).
A premise may itself be quantified once, as `forall b. Eq b => Eq (f b)` in
`forall f a. (forall b. Eq b => Eq (f b), Eq a) => Eq (t f a)`: the
premise's own premises and head are plain constraints (`FLICK-T116` for a
deeper `forall`). A `forall` nested in a quantified constraint's head is
`FLICK-T002`; its safe fix writes `forall a. P => forall b. Q => H` as
`forall a b. (P, Q) => H`. A quantified constraint's head `H` must be a
concrete non-sealed class application: a constraint variable such as
`c (f a)` is `FLICK-T002`, a compiler-owned class `FLICK-C012`. Its premises must
shrink under the termination rules (`FLICK-C007`), and in a class superclass
its head participates in superclass acyclicity (`FLICK-C008`). An instance
or signature discharges a required quantified constraint by treating `ᾱ` as
rigid and assuming `P̄` alongside the enclosing context (`FLICK-C001` when
the obligation is missing; self-cycles and mutual instance superclass cycles
are rejected with `FLICK-C001`/`FLICK-C008`). A method's type is
`forall params own. C params => …`. The superclasses must not lead back to
the class (`FLICK-C008`). A class without methods only relates its
parameters and has no `=`. A class may also state laws, `law` members that
every instance should satisfy and that a bundle proves of an instance
([proofs](../proofs/#laws-and-bundles)).

`Prelude` declares `Eq`, `Ord` (`compare : a -> a -> Ordering`, with
`type Ordering = LT | EQ | GT`), `Hash`, `Show`, and `Default` (`default : a`),
with instances for the built-in types, `List`, `Option` and `Result` (`Default`
gives `()`, `false`, `0`/`0.0`/`0n`, `""`, `[]`, and `None`, plus structural
instances for tuples and closed immutable records); `Ref` has `Eq` (the same
cell) but no `Hash`. `Display` (`display : a -> String`) is what a hole
`\{e}` of a string inserts, with instances for `String`, `Int`, `Float` and
`Bool`. `std` declares `Into a b` (`into : a -> b`), which its `Std.Prelude`
brings, for a conversion that loses nothing:
`Into Int Float` and `Into Int BigInt`. It has no functional dependency, so
the type `into` gives is the one its place expects; without one it is
`FLICK-C002`. A program declares `Into` for its own types like any class.
The tour has examples of [`Display`](../../tour/display/) and
[`Into`](../../tour/into/).

Over type constructors `Prelude` declares `Functor` (`map`),
`Applicative` (`pure`, `map2`), `Monad` (`flat_map`), `Alternative`
(`nothing`, `or_else`) and `Iterable` (`iter`, the sources of `x <- source`
in `for`, a closed class), and `std`'s `Std.Prelude` brings `Foldable`
(`fold`, `fold_map`), `Traversable` (`traverse`, a runtime function mapped
in order), and over values `Semigroup` (`combine`) and `Monoid` (`empty`).
`do` goes through `Monad`, `Applicative` and `Alternative`, and `for` through
`Iterable` (see [expressions](../syntax/#expressions)). For step-by-step
walkthroughs of `Monad`, `Alternative`, standard monads and monad transformers
in Flick, see [The Monadic Way](../../handbook/the-monadic-way/) and
[All about monads](../../handbook/all-about-monads/). What their callbacks
hold is in [qualifiers](../regions/#qualifiers). The `std` module `Collections` adds open
collection capability classes (`ToSeq`, `Sized`, `Indexed`, `Keyed`, `Member`)
over concrete collection types; see [collection type classes](../collections/).

## Explicit conversions

`Std.Prelude` brings `Into`, `From` and `TryInto` and their methods into scope.
You can also use `import Std.Base exposing (Into(..), From(..), TryInto(..))`.
`From target source` puts the destination first. Declare it once to call
the same implementation in two ways.

```flick
unboxed type Minutes = Minutes Int
unboxed type Seconds = Seconds Int

instance From Seconds Minutes =
  let from_value (Minutes n) = Seconds (60 * n)

timeout : Into a Seconds => a -> Int
let timeout x =
  let (Seconds n) = into x
  n

let direct : Seconds = from_value (Minutes 2)
let converted = timeout (Minutes 2)   // 120
let unchanged = timeout (Seconds 3)   // 3

same : a -> a
let same = into
```

Each `From b a` instance generates an `Into a b` instance with the same
constraints. Importers see both. There is no reverse rule, chaining or
automatic `@implicit` opt-in. When migrating to `From b a`, remove any
existing `Into a b`. Even partial overlap with a generic head is `FLICK-C003`.

When the checker selects a dictionary, it expands aliases first. If the
types already agree, `Into t t` returns its argument unchanged. This includes type variables and `Box t`, even if a
generic container method would change the value. The generic instance still
works for different element types. A decision made inside a generic
function stands when it is called. A direct `from_value` call always uses
the declared `From` method. Remove manual `Into t t` or `From t t`
instances (`FLICK-C003`). For a value-changing operation, name the function
or introduce a distinct nominal target. Identity never selects an unknown
destination (`FLICK-C002`).

### Checked conversions

`TryInto a b e | a b -> e` has one method, `try_into : a -> Result e b`.
Source and target together determine the error. A second error for the
same pair is `FLICK-C004`. Specify a destination even if only one instance
looks applicable.

```flick
import UInt8

checked : TryInto a b e => a -> Result e b
let checked = try_into

byte : Int -> Result UInt8.NarrowError UInt8
let byte = checked

decimal : String -> Result Int.ParseError Int
let decimal = try_into

type Port = Port Int
type PortError = InvalidPort Int

instance TryInto Int Port PortError =
  let try_into n =
    if n > 0 && n <= 65535 then Ok (Port n) else Err (InvalidPort n)

let port : Result PortError Port = checked 80
```

`byte` returns `Ok` for 0 and 255. For −1 and 256 it returns
`Err (UInt8.OutOfRange n)` with the original integer. `decimal "12"` gives
`Ok 12`. Text rejected by `Int.parse`, such as `"12x"`, produces
`Err (Int.InvalidInt "12x")`. These instances come from `UInt8` and `Int`.
The default prelude already imports `Int`. Call `try_into` explicitly.
Neither `into` nor implicit insertion bypasses the check.

### Where an instance belongs

For these three classes the package of the class, source or target may
declare the instance. Only the outer nominal constructor counts. The
package of `Local` can declare `Into a (Local a)`. Owning just a nested
argument in `Into String (List Local)`, an alias of a foreign type, or the
error of `TryInto` does not qualify (`FLICK-C006`). Other classes still
consider only their first argument. If both endpoint packages provide
overlapping instances, keep just one. The checker includes indirect
imports and rejects conflicts in either import order.

## Implicit conversions

`@implicit` before an instance opts it into automatic conversion: where a
value of ground nominal type `A` meets a place expecting ground nominal type
`B`, exactly one visible implicit instance must convert `A` to `B`.

```flick
unboxed type Meters = Meters Float
type Feet = Feet Float

@implicit
instance Into Meters Feet =
  let into (Meters n) = Feet (n * 3.0)

feet : Feet
let feet = Meters 2.0

read : Feet -> Float
let read (Feet n) = n

let length = read (Meters 3.0)
```

The class must have exactly two parameters and one pure method `a -> b`
with no extra constraints. A context-free instance for two distinct ground
types qualifies. One generic shape also qualifies, `C a b => C (F a) (F b)`,
where `F` is the same unary nominal constructor and `a` and `b` are distinct
variables. Other shapes give `FLICK-C014`. `@implicit` takes no argument
and belongs only before an instance (`FLICK-S014`). The class need not be `Into`.

```flick
type Box a = Box a

@implicit
instance Into a b => Into (Box a) (Box b) =
  let into (Box x) = Box (into x)

let one : Box Float = Box (7 : Int)
let two : Box (Box Float) = Box (Box (7 : Int))
```

Only the outer instance needs the annotation. The element constraint uses
ordinary resolution, so even the explicit `Into Int Float` works here.
Each step removes one layer on both sides, guaranteeing termination.
Only instances with all constraints satisfied count as matches.

Conversion takes one step, never a chain. It does not infer an unknown type,
convert functions, records, tuples, rows or captured/bounded types, or change
ordinary successful type checking. Nominal applications must themselves have
ground nominal arguments. Two matching instances, even of different classes,
leave the type mismatch unresolved. Arguments, annotated bindings, return
positions, branches and list elements can receive a conversion when their
expected type is known. Explicit method calls such as `into x` still work.
The core's numeric `Into` instances are **not** implicit.
The tour has a runnable [example](../../tour/implicit/).

## Instances

```flick
# class Show a =
#   show : a -> String
# show_items : Show a => List a -> String
# let show_items items = String.join ", " (List.map show items)
#
instance Show a => Show (List a) =
  let show items = "[\{show_items items}]"
```

Each method of the class is defined once with the class signature, the
instance's types in place of the class parameters. Its own signature is
optional: without one the method has exactly that type; a written one may be
more polymorphic, but may not require a constraint the class signature does
not (`FLICK-C010`). A missing or unknown method is `FLICK-C011`. The superclasses
must hold for the instance's types, given its context (`FLICK-C001`).

A method may have a default: its signature and a `let` right below it in
the class body. An instance that does not define the method takes the
default, which sees the instance's dictionary like any function constrained
by the class; an instance's own definition replaces it. A method without a
default is abstract, and an instance without it is `FLICK-C011`, as is a
`let` in a class body whose name is not a method of the class.

```flick
class Pretty a =
  pretty : a -> String
  verbose : a -> String
  let verbose x = "<\{pretty x}>"

instance Pretty Float =
  pretty : Float -> String
  let pretty n = show n
```

A default may need more than the class: the class body then repeats the
method's signature with those constraints before it, a default signature,
and the default is checked against it. An instance that takes the default
must satisfy them, for its types (`FLICK-C001` on the instance names the one
it lacks); one that defines the method needs none of them. The default
signature has the method's type exactly and constrains only the class's
parameters and variables of its own, as `rep` in
`(Generic a rep, GDefault rep) => a`: the method itself may have no
constraints of its own, and a method has at most one (`FLICK-C010`). A
default signature without its `let` is `FLICK-C011`.

```flick
class Describe a =
  describe : a -> String
  describe : Show a => a -> String
  let describe x = "<\{show x}>"

instance Describe Float   // takes the default: `Show Float` holds
```

Instances are canonical. The checker rejects an instance when:

| Rule | Code |
| - | - |
| its head can serve a common constraint with another instance under the class's parameter variances (after aliases are expanded), regardless of declaration order; the context does not choose | `FLICK-C003` |
| determining arguments unify but the determined arguments disagree, or a non-overlapping pair needs further output bindings to agree | `FLICK-C004` |
| a determined variable is not covered by the determining head arguments and the context's dependencies | `FLICK-C005` |
| the package owns neither the class nor the outer nominal type of the first argument (either endpoint for standard conversions) | `FLICK-C006` |
| a context variable is not in the head, or a context constraint is not smaller than the head or repeats a variable more often | `FLICK-C007` |
| it is for a row primitive, for `Eq`, `Ord`, `Hash`, `Show` of a record or tuple, or for the closed `Numeric` or `Iterable` | `FLICK-C012` |
| it has `@implicit`, but its class or instance head does not meet the conversion rules | `FLICK-C014` |

Coverage starts with the variables in a dependency's determining head
arguments. The checker repeatedly adds variables determined by the instance
context and its instantiated superclasses, only when all inputs of that
dependency are covered. Each dependency of the instance head is checked
independently; unrelated constraints and unseeded cycles add nothing.
Aliases are expanded first. This admits ordinary capability lifting:

```flick
# class MonadState (m : Type -> Type) s | m -> s
# type ReaderT r (m : Type -> Type) a = ReaderT (r -> m a)
#
instance MonadState m s => MonadState (ReaderT r m) s
```

The head determines `m`, and the context's `m -> s` determines `s`.
Context-assisted coverage does not allow context-based instance selection.
Heads alone must be coherent: for non-overlapping heads whose determining
arguments unify, their outputs must be equal under that substitution alone.

Ownership goes by package: a project's source and test modules are one
package, each dependency another, the built-in modules a third. A transparent
alias or a record does not give ownership; a nominal wrapper does:

```flick
# import Sdk exposing (ExternalId, hash_external)
#
unboxed type LocalExternalId = LocalExternalId ExternalId

instance Hash LocalExternalId =
  let hash = fun
    | LocalExternalId raw -> hash_external raw
#
# instance Eq LocalExternalId =
#   let eq (LocalExternalId a) (LocalExternalId b) = hash_external a == hash_external b
```

`unboxed` keeps the `ExternalId` itself at run time: the wrapper costs
nothing and passes to the SDK as it is, while the instances belong to the
nominal type.

A module sees the instances of every module it depends on, directly or not,
however it imports them; the order and form of `import` change nothing.
Two modules that do not depend on each other cannot see each other's
instances: a module that sees both reports an overlap between them
(`FLICK-C003`, `FLICK-C004`) at its `module` line.

## Quantified constraints

A parenthesized quantified constraint `(forall ᾱ. P̄ => H)` expresses that a
type constructor or transformer preserves a class property — for example,
that a container `f` preserves equality whenever its element type has `Eq`,
allowing recursive structures parameterized by an abstract child container
such as rose trees:

```flick
type Tree (f : Type -> Type) a =
  Node a (f (Tree f a))

instance (forall x. Eq x => Eq (f x), Eq a) => Eq (Tree f a) =
  let eq (Node a1 c1) (Node a2 c2) = a1 == a2 && c1 == c2

same_nested :
  forall (f : Type -> Type) a.
    (forall x. Eq x => Eq (f x), Eq a) =>
    f (Option a) -> f (Option a) -> Bool
let same_nested = (==)

trees_equal : Bool
let trees_equal = Node 1 [Node 2 [], Node 3 []] == Node 1 [Node 2 [], Node 3 []]
```

A premise may itself be quantified once (rank 2). `same_lists` asks for
equality on `t f Int` for every container `f` that preserves equality and
uses it at `List`, whose instance discharges the premise; the caller proves
the constraint for `Wrap` from the instance above:

```flick
type Wrap (f : Type -> Type) a = Wrap (f a)

instance (forall b. Eq b => Eq (f b), Eq a) => Eq (Wrap f a) =
  let eq (Wrap x) (Wrap y) = x == y

same_lists :
  (forall f. (forall b. Eq b => Eq (f b)) => Eq (t f Int)) => t List Int -> t List Int -> Bool
let same_lists = (==)

wrapped : Bool
let wrapped = same_lists (Wrap [1]) (Wrap [1])
```

Across `Prelude` and `std`, property-preserving instances support these
quantified constraints uniformly over containers and transformers:

| Quantified constraint | Property preserved |
| - | - |
| `forall a. Eq a => Eq (f a)` | Structural equality (`Option`, `Result e`, `Validation e`, `List`, `NonEmpty`, `Chunk`, `NonEmptyChunk`, `OrderedMap k`, `OrderedSet`, `Trie`, `PriorityQueue p`, `HashMap w k`, `HashSet w`, `Monoids.*`) |
| `forall a. Ord a => Ord (f a)` | Total ordering (`Option`, `Result e`, `Validation e`, `List`, `NonEmpty`, `Chunk`, `NonEmptyChunk`, `OrderedMap k`, `OrderedSet`, `Trie`, `PriorityQueue p`, `Monoids.*`) |
| `forall a. Hash a => Hash (f a)` | Canonical hashing (same ordered/sequential containers as `Ord`) |
| `forall a. Show a => Show (f a)` | Debugging display (all containers above, including `HashMap w k` and `HashSet w`) |
| `forall a. Schema.Serializable a => Schema.Serializable (f a)` | Structural `Schema` witness for JSON/FLN codecs (see [Serializable type class](../schema/#serializable-type-class) for explicit scope limits) |
| `forall m. Monad m => Monad (t m)` | Monad transformer preservation (for example `MonadTrans`) |
| `forall f. Functor f => Functor (t f)` | Functor transformer preservation |

Several `std` containers intentionally omit instances that would break their
invariants: unordered hash collections (`HashMap`, `HashSet`) omit `Ord` and
`Hash` because their layout depends on a custom `EqHash` witness rather than
a canonical order; lazy sequences (`Seq`) omit eager `Eq`/`Ord`/`Hash`/`Show`
and `Schema.Serializable` because they may be infinite; and `Redacted` masks
`Show` and omits `Schema.Serializable` to avoid leaking secrets. Value sendability across task/actor boundaries is a compiler-owned boundary check
rather than a user-implementable class, so `std` does not declare a `Sendable`
type class.

### Composing transformers

Quantified superclasses also close over higher-order transformer composition.
`ComposeT t u` stacks two `MonadTrans` layers into a single transformer whose
`Functor`, `Applicative`, `Monad`, and `MonadTrans` instances derive every
intermediate dictionary from `MonadTrans t`, `MonadTrans u`, and `Monad m`
alone:

```flick
# class (forall m. Monad m => Monad (t m)) =>
#   MonadTrans (t : (Type -> Type) -> Type -> Type) =
#   lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
#
type ComposeT
  (t : (Type -> Type) -> Type -> Type)
  (u : (Type -> Type) -> Type -> Type)
  (m : Type -> Type)
  a = ComposeT (t (u m) a)

run_compose : (ComposeT t u m a)^c -> (t (u m) a)^c
let run_compose (ComposeT action) = action

instance (MonadTrans t, MonadTrans u, Monad m) => Functor (ComposeT t u m) =
  let map f (ComposeT action) = ComposeT (map f action)

instance (MonadTrans t, MonadTrans u, Monad m) => Applicative (ComposeT t u m) =
  let pure value = ComposeT (pure value)
  let map2 f (ComposeT left) (ComposeT right) = ComposeT (map2 f left right)

instance (MonadTrans t, MonadTrans u, Monad m) => Monad (ComposeT t u m) =
  let flat_map f (ComposeT action) =
    ComposeT (flat_map (fun value -> run_compose (f value)) action)

instance (MonadTrans t, MonadTrans u) => MonadTrans (ComposeT t u) =
  let lift action = ComposeT (lift (lift action))

add_fee : (MonadTrans tr, Monad m) => Int -> (m Int)^c -> (tr m Int)^c
let add_fee fee base = do {
  subtotal <- lift base
  pure (subtotal + fee)
}

compose_left :
  (MonadTrans t, MonadTrans u, MonadTrans v, Monad m) =>
  Int -> (m Int)^c -> (ComposeT (ComposeT t u) v m Int)^c
let compose_left fee base = add_fee fee base

compose_right :
  (MonadTrans t, MonadTrans u, MonadTrans v, Monad m) =>
  Int -> (m Int)^c -> (ComposeT t (ComposeT u v) m Int)^c
let compose_right fee base = add_fee fee base
```

Both parenthesizations (`ComposeT (ComposeT t u) v` and
`ComposeT t (ComposeT u v)`) resolve `MonadTrans`, `Monad`, `Applicative`, and
`Functor` without explicit intermediate `Monad` constraints, including repeated
transformer constructors and transformers with contexts such as `Monoid w`.
Evidence resolution guarantees well-typed, coherent dictionaries; algebraic
`Functor`, `Applicative`, `Monad`, and `MonadTrans` laws remain separate from
dictionary existence and are verified by tests on concrete composed stacks
rather than universally proved by the checker.

## Resolution

The checker infers a variance sign for every parameter of a class from its
methods and superclasses (see [Data and class variance](../regions/#data-variance)):

- `+` (`covariant`): producer-only parameters (such as a `Default` method `default : a`, or `b` in `Into a b`). An instance head `H` serves `C T` when `H σ <= T` — for example, `Default (Box (Unit -> Unit))` serves `Default (Box ((Unit -> Unit)^{s}))` and `Default (Box (Unit ->{Async} Unit))`.
- `-` (`contravariant`): consumer-only parameters (such as `Eq`, `Ord`, `Hash`, `Show`, `Display`, or `a` in `Into a b`). An instance head `H` serves `C T` when `T <= H σ` while preserving what `H σ` reaches, so a capture-free instance such as `Show (Unit ->{Async} Unit)` serves `Show (Unit -> Unit)` without ever accepting a scoped closure `(Unit -> Unit)^{s}`.
- `inv` (`invariant`): mixed-use parameters (such as `Semigroup` or `Monoid`), parameters below a double flip where reach preservation forbids `+`, and all non-`Type` or higher-kinded parameters (such as `f : Type -> Type` in `Functor`, `Applicative` and `Monad`). Matching is exact equality.
- `bi` (`bivariant`): parameters unused in the class's methods and superclasses. Matching stays exact equality so marker classes cannot coerce unrelated types.

Inferred class signs are serialized in [`.iface`](../iface/#types-and-kinds)
(missing metadata stays conservatively invariant) and displayed in hover,
`flick doc` and `flick inspect <M> --emit variance`.

A constraint is solved, in order, by an assumption of the enclosing signature,
instance or higher-rank `forall` (or one of their plain superclasses, compared in
the class's variance direction), by a row primitive, or by a unique matching
quantified assumption (from an enclosing signature, instance context, matched
constructor, or superclass — including transitive superclasses of its head, such as
`Applicative (t m)` and `Functor (t m)` from `forall m. Monad m => Monad (t m)`),
structural instance of a record or tuple, or global instance whose head serves it
in the class's variance direction. Coherent quantified diamonds with the same
canonical logical obligation collapse into one assumption, and a coherent direct
quantified assumption (such as `forall a. Eq a => Eq (f a)`) subsumes coherent
derived superclass projections of another quantified assumption (such as
`Eq (f a)` projected from `forall a. Ord a => Ord (f a)`) whenever the derived
assumption's instantiated premises entail the direct assumption's premises.

Canonicalization of quantified assumptions is capture-avoiding and separates
logical obligation identity from executable evidence identity:

- **Canonical form**: outer bound variables are alpha-normalized head-first
  without ever capturing free variables (including variables in row or capture
  qualifiers and nested `forall` types). Binder kinds, ownership and capture
  qualifiers, distinct free variables, unused binders, and duplicate premise
  multiplicity are all preserved.
- **Premise order and runtime ABI**: premises are sorted canonically as a
  multiset (so `forall a. (P a, Q a) => R (t a)` and
  `forall b. (Q b, P b) => R (t b)` share one canonical obligation, whereas
  duplicate-arity mismatches such as `(P a, P a)` vs `(P a)` remain distinct
  and reject with `FLICK-C003`). Each quantified assumption keeps an explicit
  permutation mapping between canonical premise positions and the callee's
  declared dictionary slot order, so runtime applications and synthesized
  cross-ABI lambdas always pass premise dictionaries in the callee's ABI order.
- **Coherence precondition for merging**: distinct executable evidence paths
  for the same logical obligation collapse only when every participating path is
  governed by K1'/K7 coherence (compiler-checked givens, instances, and
  superclasses). Explicit first-class dictionaries (`C.dictionary` values
  exposed through `Module` contracts or static module arguments) are outside
  global coherence: two distinct explicit dictionary paths — or an explicit
  dictionary alongside a coherent given — are never merged and fail with
  `FLICK-C003` regardless of traversal, declaration, or `unpack` order (including
  for transitive superclasses). Dictionaries a matched constructor holds are
  outside it as well: a held path is never merged with another path, and the
  two together fail with `FLICK-T115`.
- **Semantic identity**: `flick:type:v1` erases `forall` binder spellings while
  preserving declared constraint/ABI order, binder kinds, ownership, captures,
  and unused binders; `flick:evidence:v1` erases `Dict::Lambda` parameter names
  via De Bruijn indices while remaining sensitive to argument ABI order,
  superclass path selection, and explicit vs. coherent dictionary provenance.

Two distinct matching quantified assumptions (or distinct explicit-dictionary
paths) — or a quantified assumption that overlaps a matching global or
structural instance — are rejected with `FLICK-C003`, or with `FLICK-T115` when
one of them is held by a matched constructor. A wanted
quantified constraint `forall ᾱ. P̄ => H` is discharged by skolemizing `ᾱ`,
assuming `P̄`, and solving `H`. A quantified premise is a quantified wanted
where its assumption serves a constraint, and a quantified assumption where
the constraint that has it as a premise is solved. When unknown types leave another instance or
quantified assumption possibly matching — including when a structural record or
tuple instance could otherwise solve the constraint — the solver waits rather
than committing early, rechecking after refinement (`FLICK-C003` on confirmed
overlap, `FLICK-C002` if left unresolved). Functional-dependency improvement stays strictly equality-based and
order-independent: with `Collection UserSet User`, `empty : UserSet` needs no
annotation for the element, while strict subtyping does not trigger
improvement. Before committing any functional-dependency refinement, the solver
collects every quantified assumption and global instance matching the
determining arguments (and every matching atomic assumption separately): if
distinct non-subsumed rules determine conflicting outputs for the same
determining arguments — across quantified assumptions, across a quantified
assumption and a global instance, across conflicting atomic assumptions, or
across multiple dependencies targeting the same parameter — the constraint is
rejected with `FLICK-C003` regardless of given, declaration, or import order,
whether or not premises are satisfied or the output argument is annotated. If
unresolved metavariables leave another potentially conflicting candidate open
on the determining arguments, improvement defers (`FLICK-C002` if left
unresolved), and failed, conflicting, or unsatisfied improvement trials roll
back without mutating type variables. Two instances whose heads can serve any common
constraint under the class's variances — including comparable heads or
incomparable product heads such as `(Unit ->{Async} Unit, Unit -> Unit)` and
`(Unit -> Unit, Unit ->{Async} Unit)` — are rejected with `FLICK-C003` in
either declaration or import order. Constraints are solved when the definition
is checked; a value that is generalized keeps the variables of unsolved
constraints monomorphic. Compiler-owned `Record.Overlay` constraints are the
exception: eligible local bindings generalize them with their input and result
types; the constraint carries no runtime dictionary.

| Failure | Code |
| - | - |
| no instance applies, or the signature does not assume the constraint; the message lists the instances of the class | `FLICK-C001` |
| a type in the constraint is not known, so no instance can be chosen | `FLICK-C002` |
| resolution exceeds its budget; the message shows the chain of constraints | `FLICK-C009` |

The budget is per definition: `solver-steps` (100 000) and `solver-depth`
(256 nested constraints) in `[build]` of `flick.toml`. Structural context
restrictions still apply, but context-assisted FD improvement is not a proof
of unbounded termination. Every resolution and improvement retry consumes
the budget; running out is never a success.

For deep quantified transformer stacks under the default limits:

| Stack shape (depth `d`) | Solver steps | Solver max depth | Observed guard under default limits |
| - | - | - | - |
| Direct abstract stack `t1 (… (td m) …)` with `d` lifts | `3d + 3` with canonical cache (99 at `d = 32`; `O(d²)` dict nodes) | `d + 1` (33 at `d = 32`) | Parser nesting stops raw syntax at `200` (`FLICK-S007`); tight budgets emit `FLICK-C009` |
| Linear `ComposeT` chain (left or right, distinct leaves) | `2d + 6` (70 at `d = 32`; `2d + 11` dict nodes) | `d` (32 at `d = 32`) | Via type aliases: passes at `d = 256`, emits `FLICK-C009` at `d = 257` |
| Balanced binary `ComposeT` tree (distinct leaves) | `2d + 6` (70 at `d = 32`; `2d + 11` dict nodes) | `⌈log₂ d⌉ + 1` (6 at `d = 32`) | Repeated-leaf doubling aliases reuse cached subtrees (1 024 leaves in 36 steps, depth 11); exceeding `solver-steps` emits `FLICK-C009` |

All three failure boundaries emit structured diagnostics (`FLICK-S007` or
`FLICK-C009`) without stack overflow. The reference model (`flick-model`)
enforces an independent entailment depth guard of `64` (`ElabError::DepthLimit`).

## Records and tuples

Immutable records and tuples have compiler-owned `Eq`, `Ord`, `Hash`, `Show`
and `Default` when each field has the instance; two transparent aliases of one
form share them and cannot have their own (`FLICK-C012`). An open record needs
the constraint on the whole record as an assumption. Records with `mut` or
`atomic` fields, and storage handles (`Local s a`, `Owned a`), do not receive
structural `Eq`, `Ord`, `Hash`, `Show`, `Default`, or structural `==` because
their slots can change.

```flick
type alias Options = { host : String; port : Int; tls : Bool; label? : String }

local_options : Options
let local_options = { ...default; host = "localhost"; port = 8080 }
```

## Row primitives

The module `Record` declares classes the compiler solves from the fields of
known records; a program cannot declare instances of them. A label at the
type level is a string: `"name"`, of kind `Symbol`.

| Primitive | Holds when |
| - | - |
| `HasField l r a` | `r` has immutable field `l` of type `a` (`l r -> a`) |
| `HasMutableField l r a` | `r` has `mut` field `l` of type `a` (`l r -> a`) |
| `HasAtomicField l r a` | `r` has `atomic` field `l` of type `a` (`l r -> a`) |
| `Lacks l r` | `r` has no field `l` |
| `Remove l r out` | `out` is `r` without field `l` (`l r -> out`) |
| `Project r out` | every field of `out` is a field of `r` of the same type |
| `UnionDisjoint a b out` | no label is in both, `out` has the fields of both (`a b -> out`) |
| `Overlay a b out` | `out` combines both records; right fields replace left fields, including types (`a b -> out`) |
| `Map f r out` | `out` has the labels of `r`, each field type `t` becoming `f t` (`f r -> out`) |
| `Labels r` | the labels of `r` are known |
| `AllFields p r` | every field of `r` is immutable and has an instance of `p` |

`HasField`, `HasMutableField` and `HasAtomicField` solve over closed rows, open
rows, transparent aliases and storage handles (`Local s T`, `Owned T`), checking
each field's own storage mode:

```flick
type alias Slots = { name : String; mut count : Int; atomic seq : Int }

get_name : Record.HasField "name" r String => r -> String
let get_name = Record.get (Record.label : Record.Label "name") _

needs_mut : Record.HasMutableField "count" r Int => r -> Unit
let needs_mut _ = ()

needs_atomic : Record.HasAtomicField "seq" r Int => r -> Unit
let needs_atomic _ = ()

checked_modes : Slots -> (String, Unit, Unit)
let checked_modes = (get_name _1, needs_mut _1, needs_atomic _1)
```

`Record.Field "x" T` is `{ x : T }`. Functions: `Record.label : Label l`
(used as `(Record.label : Record.Label "x")`), `Record.get`, `Record.extend`
(needs `Lacks`), `Record.remove`, `Record.project`, `Record.merge_disjoint`
(needs `UnionDisjoint`) and `Record.labels` (in canonical, sorted order).
Extending an open record needs `Lacks` for its row in the signature:

```flick
tag : Record.Lacks "tag" { id : Float | r } => { id : Float | r } -> { id : Float; tag : String | r }
let tag = Record.extend (Record.label : Record.Label "tag") "t" _
```

### Computing a record type

`Row` operates on the visible shape of a structural record of kind `Type`.
Transparent aliases expose their fields. An opaque alias protects its fields
outside its defining module.

| Operation | Result |
| - | - |
| `Row.Labels r` | Field names as a type-level list of symbols, in the order of `Record.labels`. |
| `Row.Lookup key r` | `Row.Some t` for a field of type `t`, or `Row.None` for an absent field. |
| `Row.HasKey key r` | `Row.Yes` or `Row.No`, with the same presence rules as `Lookup`. |
| `Row.MapTypes f r` | Applies `f` to each field type and keeps its label. |
| `Row.FilterKeys keep r` | Keeps the labels for which `keep` returns `Row.Yes`. |
| `Row.RenameKeys rename r` | Computes each new label. Each must be a valid, distinct field name. |
| `Row.Overlay left right` | Combines both shapes. The right-hand field supplies the type of a shared label. |

Use partial application to build a schema for an ordinary record value.

```flick
type Patch : Type -> Type
type let Patch = Row.MapTypes Option

type Prefixed : Type -> Type
type let Prefixed = Row.RenameKeys (Symbol.Append "api_")

patch : Patch (Prefixed { id : Int; display : String })
let patch = { api_id = Some 7; api_display = Some "Ada" }
```

Both fields are required. A nested callback such as `fun t -> Option (List t)`
also works. On an open row, lookup can resolve a known field immediately.
A closed row or a `Record.Lacks` constraint proves absence. Operations that
need the whole set of labels wait for the caller to close the row.

### Visiting field values

`Record.map_fields` calls its visitor once per field, ordering labels by UTF-16
code units just like `Record.labels`.
The witness selects the class. For each call the compiler supplies that
field's instance, label and value. An empty record produces an empty list.

```flick
class CsvCell a =
  csv_cell : a -> String

instance CsvCell Int =
  let csv_cell amount = show amount

instance CsvCell Bool =
  let csv_cell paid = if paid then "yes" else "no"

cells : Record.AllFields CsvCell r => r -> List (String, String)
let cells record =
  Record.map_fields (Record.ForFields : Record.ForFields CsvCell)
    (fun name value -> (name, csv_cell value)) record

invoice : List (String, String)
let invoice = cells { total_cents = 1250; paid = true }
```

Here `invoice` is `[("paid", "yes"), ("total_cents", "1250")]`. A caller
can add a field of any type with a `CsvCell` instance. An open-record
exporter carries `AllFields` in its signature, and each concrete caller
supplies the evidence for its own record.

## Call sites

The core class `CallSite` of the module `CallSite` is the place of a use:
`CallSite.place` is `Module:line` and `CallSite.definition` the
`Module.name` of the top-level definition around it, or `Module`. The
checker gives it, never an instance: a function with `CallSite =>` in its
signature passes on its caller's, and any other use gets its own place.
`Atom.set` names the place of the write in a debug log, a serializable
atom takes its key from the definition, and `todo`, `echo` and `let
assert` name their place this way.

```flick
# import CallSite exposing (CallSite)
#
/// The place of the caller of `traced`.
traced : CallSite => String -> String
let traced label = "\{label} at \{CallSite.place}"
```

A program declares no instance of it (`FLICK-C012`). In the context of an
instance or the signature of a default method, it is only a given.

## Deriving

```flick
type Tree a = Leaf | Node (Tree a) a (Tree a)
  deriving Eq, Show
```

`deriving` makes instances of `Eq`, `Ord`, `Hash`, `Show` and `Default` for an
ADT, an error, a refined type or an opaque alias, requiring the class of each
type parameter of kind `Type`. Every field needs an instance; `Hash` and `Ord`
are derived only together with `Eq`, so all of them use the same fields.
`deriving Default` requires a single-constructor ADT, error, refined type or
opaque alias and rejects zero-constructor or multi-constructor ADTs with
`FLICK-C013`. A transparent alias already has its form's instances. Failures
are `FLICK-C013`.

A class marked `@derive` is derived by the plugin of its package, or of the
package the attribute names, `@derive std` (see
[plugins](../plugins/#derives)). `deriving C { … }` passes the derive its
arguments, and `deriving instance C (M.T a)` derives for a type of another
module of the package. `Cli.Value` is such a class. Any other class is
`FLICK-C013`: the class has no derive.

```flick
@derive
class Arbitrary a =
  arbitrary : a

type Point = Point Float Float
  deriving Arbitrary

deriving instance Arbitrary (Shapes.Shape)
```

`deriving Generic` (module `Generic`) gives a type its representation, so a
class can be written once for every type over it. The instance is
`Generic T rep`, with `to_rep : T -> rep` and `from_rep : rep -> T`:

| `T` | `rep` |
| - | - |
| `type Shape = Circle Float \| Dot` | `Sum (Con "Circle" (Field "_0" Float, Unit)) (Con "Dot" Unit)` |
| `type Named = Named { width : Float; label : String }` | `Con "Named" (Field "label" String, (Field "width" Float, Unit))` |

Each constructor is a `Con` of its name holding its fields in pairs ended by
`Unit`: numbered `_0`, `_1`, … or, when its one field is a record, labelled
with the record's labels in sorted order, as `Named` shows; several
are nested `Sum`s (`Inl`, `Inr`) in declaration order. `Con` and `Field` are
unboxed: the representation costs one `Sum` per constructor but the last
and a pair per field. A type without constructors has none (`FLICK-C013`).

```flick
# import Generic exposing (Generic(..), Field(..))
#
class GCount rep =
  gcount : rep -> Int

instance GCount Unit =
  let gcount _ = 0

instance GCount rest => GCount (Field l a, rest) =
  let gcount (_, rest) = 1 + gcount rest

count : (Generic a rep, GCount rep) => a -> Int
let count x = gcount (to_rep x)
```

A class of one parameter with a default for each method is derived too: the
instance takes every default, requiring the class of each type parameter of
kind `Type`. A default signature that needs `Generic` gives the type its
`Generic` instance as well, so a class written once over the representation
derives for every type:

```flick
# import Generic exposing (Generic(..), Sum(..), Con(..), Field(..))
#
# class GBlank rep =
#   gblank : rep
#
# instance GBlank Unit =
#   let gblank = ()
#
# instance (Blank a, GBlank rest) => GBlank (Field l a, rest) =
#   let gblank = (Field blank, gblank)
#
# instance GBlank fields => GBlank (Con n fields) =
#   let gblank = Con gblank
#
class Blank a =
  blank : a
  blank : (Generic a rep, GBlank rep) => a
  let blank = from_rep gblank

type Pair a = Pair a a
  deriving Blank    // instance Blank a => Blank (Pair a)
```

Where a type lacks what a default needs, as a `GBlank` of one of its
fields, the clause is `FLICK-C013`, as is a class with a method without a
default or with more than one parameter.


A constructor of a GADT that hides no type and holds no dictionary is
derived like any other, with each field at the type the constructor builds:
`IntLit Int : Expr Int` shows its `Int` with `Show Int`. One that hides the
type of a field or holds a dictionary has no derived instance (`FLICK-C013`),
nor does a GADT have `Generic`; `Schema`, `Url` and `Form` refuse one with
their own codes.

### Deriving via a strategy

`deriving C1, C2 via Strategy` derives instances of single-parameter classes
(of kind `Type -> Constraint`, excluding sealed classes) for a single-constructor
`unboxed type` by forwarding every method through an in-scope, unique instance
for `Strategy`. A type declaration may stack multiple `deriving` clauses to
combine structural derives with one or more `via` strategies; `via` is a
contextual keyword only inside a `deriving` clause and remains an ordinary
identifier elsewhere.

```flick
import Monoids exposing (Last(..))

unboxed type CountSum = CountSum Int

instance Semigroup CountSum =
  let combine (CountSum a) (CountSum b) = CountSum (a + b)

instance Monoid CountSum =
  let empty = CountSum 0

unboxed type RequestCount = RequestCount Int
  deriving Eq, Show
  deriving Semigroup, Monoid via CountSum

unboxed type LatestStatus = LatestStatus (Option String)
  deriving Semigroup, Monoid via (Last String)
```

Representation compatibility peels the target by one or more visible `unboxed`
constructor layers and the strategy by zero or more visible `unboxed` layers
(expanding transparent aliases only) until their underlying types are identical.
Peeling stops at `opaque` types across modules, non-opaque wrappers whose
constructor is not exported, `refined type` sealed constructors, `@native when`
types, and any multi-constructor, multi-field, GADT, or existential type; a
wrapper never peels beneath another nominal type constructor.

Each class method is transported structurally by type position: positions
independent of the class parameter pass unchanged; exact occurrences wrap and
unwrap; function arrows preserve their stage and captures; tuples, closed
immutable records, transparent aliases, and pure `Prelude` `Option` and `Result`
transport componentwise. Mentioning the class parameter inside any other nominal
type constructor (such as `OrderedSet a`), inside a higher-kinded type variable
`f a`, in a method's own constraints, or in an effect row is rejected at the
`deriving` clause (`FLICK-C013`). Superclasses, ownership (`FLICK-C006`),
overlap (`FLICK-C003`), termination (`FLICK-C007`), and sealed-class rules
(`FLICK-C012`) apply as for handwritten instances, and `lawful` proof bundles
certify the derived methods and superclass dictionaries directly.

## Dictionaries

Each solved constraint records its dictionary at the place that required it:
an instance applied to the dictionaries of its context, an assumption, a
superclass of another dictionary, a structural instance by field, or a
primitive. Code generation passes them as arguments.

### Dictionaries in values

A constructor of a GADT may hold dictionaries: the constraints before it,
`C =>`, are solved where a value is built (`FLICK-C001` there), and the value
keeps their dictionaries after its fields. Matching the constructor in a function clause or a `match` arm brings
its constraints into that branch, including constraints on hidden types.

```flick
type Showable =
  | Show b => Showable b : Showable

describe : Showable -> String
let describe = fun
  | Showable x -> show x

shown : List String
let shown = List.map describe [Showable 1, Showable "two", Showable [3.5]]
```

A `match` arm or a function clause can use the stored dictionaries. The
pattern of a `let` or an ordinary parameter produces `FLICK-T058` here. `==` compares the fields of such values, not their
dictionaries; in a `.d.ts` file a held dictionary is no field.

A constructor may also hold a quantified constraint. Building the value
turns it into a dictionary function from the instances and assumptions in
scope there, and a branch on the constructor assumes it, here for whatever
container `f` hides:

```flick
type Pair (f : Type -> Type) =
  | (forall a. Eq a => Eq (f a)) => Pair (f Int) (f Int) : Pair f

same : Pair f -> Bool
let same = fun
  | Pair x y -> x == y

agree : Bool
let agree = same (Pair [1, 2] [1, 2])
```

A held dictionary was built where the branch cannot see, so it is never
merged with other evidence, nor is a quantified superclass of a held plain
constraint. When it and an assumption or an instance both serve one
constraint, the branch reports `FLICK-T115`; keep only one of them, for
example by dropping the assumption from the function's signature.

The formal model proves that the choice of evidence cannot change what a
program computes ([`docs/formal/elaboration.md`
§4.3](https://github.com/bondiano/flick-lang/blob/main/docs/formal/elaboration.md#43-held-and-rank-2-quantified-constraints)).
It takes a held dictionary to be the value its construction site built, and
shows that two elaborations of the same constraints give related
dictionaries: both evaluate to the same instance with related arguments,
and dictionary functions agree on every argument. Code that treats related
dictionaries alike gives the same result with either. Dictionaries without
dictionary functions are equal outright. The proof assumes that every
dictionary evaluates to an instance, structural or primitive dictionary;
superclass acyclicity (`FLICK-C008`) and the termination rules
(`FLICK-C007`) are meant to ensure that, but it is not proved. The model
has no explicit dictionaries, which `FLICK-T115` guards against. These are
proofs about the model, not about the checker.
