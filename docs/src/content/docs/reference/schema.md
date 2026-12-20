---
title: "Schemas and codecs"
---

A schema is a runtime witness of the values of a type; a codec adds a wire
form and turns it into values and back (see [Schema and standard data types](../../spec/07-schema/)). Both are values of the program
built from declarations, a DSL and library combinators. Decoding fails with
`SchemaError`, a list of issues `{ message; path }` that names paths and
never holds the input.

## Refined types

```flick
import Checks

refined type Port = Float where fun n -> n > 0 && n < 65536
  deriving Eq, Schema

refined type Email = String where Checks.email
  deriving Eq, Hash, Schema
```

A refined type is nominal: its values are those of the base type that pass
the predicate, a pure `Bool` function. It has no constructor a program can
name; its companions are `T.parse : U -> Result SchemaError T`,
`T.value : T -> U` and the predicate itself, `T.check : U -> Bool`, and with
`deriving Schema` also `T.json`, its JSON codec. The value is represented as
the base value, and another module sees the type as an opaque one.

`refined type` is a declaration of the plugin of `std`, which writes the
type and its companions as code of the language; `flick expand` shows it.
`refined` is no reserved word.

`T.parse` of a constant is checked when the program compiles if the
compiler knows the check — a `Checks` function (`Checks.email`,
`Checks.non_empty`, `Checks.positive`) or a `fun` whose body folds to a
literal with the constant in place of its parameter. A constant that fails
it is `FLICK-D006`.

### Proving a refinement

`T.prove v` makes a `T` where the compiler proves the check holds for `v`:
no `Result`, and the check does not run again. It is the type's constructor
when the program runs, so `v` is evaluated once.

```flick
refined type Port = Float where fun n -> n > 0 && n < 65536

refined type Positive = Float where fun n -> n > 0

as_port : Float -> Option Port
let as_port n = if n > 0 && n < 65536 then Some (Port.prove n) else None

positive_port : Port -> Positive
let positive_port p = Positive.prove (Port.value p)
```

The compiler proves the check from the facts of the path to `T.prove`:

- the condition of an `if` around it, true in `then` and false in `else`,
  and the left of `&&` (true) or `||` (false) before it;
- a `T.check v` that gave `true`, or a call of the same function the check
  names, such as `Checks.email v`: the compiler does not run it, it reuses
  the result;
- the invariant of another refined value: `Port.value p` is above 0 and
  below 65536;
- comparisons `<`, `<=`, `>`, `>=` of an `Int` or a `Float` with a literal,
  and `==` with a literal.

A fact is about one value: a name bound once with `let` or as a parameter,
or another name `let` binds to it. A shadowing name is another value, a
`let mut` variable has no facts, and the body of a `fun` or a `task`
starts with none. Arithmetic is not read: `x > 0` says nothing of
`x + 1`, which may wrap. NaN compares false with every number, so
`not (x <= 0)` does not prove `x > 0`.

```flick fail T077
refined type Port = Float where fun n -> n > 0 && n < 65536

incomplete : Float -> Option Port
let incomplete n = if n > 0 then Some (Port.prove n) else None
```

`FLICK-T077` says what is not established, here `n < 65536`; the value
may still pass the check, and `Port.parse n` checks it when the program
runs. `FLICK-T078` is a check the facts prove fails. `T.prove` is no
function: named alone, passed or kept, it is `FLICK-T079`. A type with
parameters, or over a base other than `Int`, `Float`, `String` or `Bool`,
has no `T.prove`. The guarantee holds within Flick's own code: a `foreign`
function or an `unsafe` schema can still make a value that fails the
check.

A module that imports `T` proves `T.prove` the same way: the interface of
the module of `T` carries the check, so an edit of the check is checked
again wherever `T` is proved.

## Deriving

`deriving Schema` defines the witness `T.schema`. The plugin of `std` writes
it in Flick, with the combinators of `Schema` below, which `flick expand`
shows:

| Declaration | Witness |
| - | - |
| `type Shape = …`, an alias of a record or tuple, a `type error` | `Schema Shape` |
| `type Tree a = …` | `Schema a -> Schema (Tree a)` |
| `type alias PairOf f = { count : f Float }` | `(forall a. Schema a -> Schema (f a)) -> Schema (PairOf f)` |
| a phantom parameter, which the representation does not use | a witness all the same |
| an enum, `untagged type Method = Get = "GET" \| …` | `Schema Method`, on the wire its literals |

```flick
# type Tree a = Leaf | Node (Tree a) a (Tree a)
#   deriving Schema
#
tree_schema : Schema a -> Schema (Tree a)
let tree_schema = Tree.schema
```

Every field needs a witness: a primitive, `List`, `Option`, `Result`,
`Redacted`, a tuple or a closed record of them, a type parameter, or a type
that derives `Schema` itself. An alias of the module is written out; a type
of another module, an alias among them, names its own witness, so it
derives `Schema` too. A reference to a type of the same module is lazy, so
recursive and mutually recursive types work. A function, a `Ref`, a scoped
resource or a runtime description (`Eff`, `Layer`, a codec) has no witness:
`std/D001` names the path of the field, as `Session.handler`. `T.schema` of
a type that does not derive `Schema` is `FLICK-D001`.

An enum's wire form is its literal, `"GET"`, which JSON Schema lists as
`{ "enum": ["GET", …] }`; `deriving Schema { wire = "tag" }` keeps the form
of a variant type, `{ "_tag": "Get" }`. A literal the enum does not know
fails to decode. `Open t b` of the module `Open` keeps it instead:
`Open.parse` gives `Known` a value of the enum or `Unknown` the literal,
`Open.value` the literal of either, and `Open.schema Schema.string` decodes
any literal.

```flick
# import Open exposing (Open)
# untagged type Method = Get = "GET" | Post = "POST"
#   deriving Show, Schema
#
methods : Schema (Open Method String)
let methods = Open.schema Schema.string
```

The combinators the derive writes are values of `Schema` a program may use:

| Combinator | Witness |
| - | - |
| `Schema.int`, `Schema.number`, `Schema.string`, … | a primitive |
| `Schema.unsafe_record [Schema.field "x" s, …]` | a record, its fields in label order |
| `Schema.unsafe_tuple [Schema.item s, …]` | a tuple |
| `Schema.unsafe_adt "Shape" [Schema.unsafe_case Circle [Schema.item s], …]` | a variant type, its constructors given as values |
| `Schema.suspend "T" (fun _ -> s)` | a reference named `T` in JSON Schema, made on first use |
| `Schema.recursive "T" (fun self -> s)` | a recursive type, `self` the reference to it |
| `Schema.unsafe_unboxed s`, `Schema.unsafe_refined "T" known s T.parse` | an `unboxed type`, a refined one |
| `Schema.enum Schema.string`, `Schema.unsafe_enum_tags Schema.string [("Get", Get), …]` | an enum, on the wire its literals or `{ "_tag" }` |

Nothing checks that an `unsafe_` combinator's parts are those of its type:
the derive writes them under the witness's signature.

## Serializable type class

`Schema.Serializable a` associates a canonical structural `Schema a` witness
with a type via `schema_of : Schema a`. `std` provides instances for scalar
types (`Unit`, `Bool`, `Int`, `Float`, `BigInt`, fixed-width integers and
`Float32`, `String`, `Duration`, `BigDecimal`) and standard containers
(`List`, `Option`, `Result`, `Chunk`, `NonEmptyChunk`, `NonEmpty`,
`Validation`, `OrderedMap`, `OrderedSet`, `Trie`, and the wrappers of
`Monoids`), so generic code can require property-preserving containers with
quantified constraints:

```flick
import Schema exposing (Serializable)
import Codec
import Json

round_trip_json :
  forall (f : Type -> Type) a.
    (forall x. Serializable x => Serializable (f x), Serializable a) =>
    f a -> Result SchemaError (f a)
let round_trip_json value =
  let codec = Codec.json Schema.schema_of
  do {
    wire <- Codec.encode_result codec value
    parsed <- Json.parse (Json.stringify wire)
    Codec.decode_result codec parsed
  }
```

`Serializable` only guarantees that a structural `Schema` witness exists for
codecs such as `Codec.json` and `Codec.fln`. By itself, this contract does
not guarantee binary wire-format stability across versions, serializability
of closures or functions, or cross-runtime portability; `Redacted`,
functions, `Ref`, lazy `Seq`, and scoped resources intentionally have no
`Serializable` instance.

## The codec DSL

A `codec` block is the plugin `codec` of `std`, which a file imports from
`Codec`. A type's witness is `T.schema`.

```flick
import Codec
import Checks
# refined type Email = String where Checks.non_empty
#   deriving Schema
# type alias Profile = { email : Email; nickname : Option String }
#   deriving Schema

profile_json : PureCodec Json Profile
let profile_json =
  codec Profile.schema {
    email = field "email_address" Email.json;
    nickname = field "nickname" (option_as_null String.json);
  }
```

A `codec` block over the schema of a record gives every field exactly once:
a missing field is `std/D002`, one given twice `std/D003`, one the record
does not have `std/D004`, and two fields with the same wire name
`std/D005`. A block over a schema that is not of a record is `std/D007`, and
a field whose codec decodes another type than the record's is `std/D012`.
The block is a `PureCodec` (`Codec none none`) when all fields are pure, or a
`Codec rd none` carrying the services needed by any effectful `field` codec or
`on_missing` factory (`field_effect` and `on_missing_effect` remain as
deprecated aliases).
Keys the block does not name are refused unless the codec goes through
`ignore_extra_fields`.

| Field | Encode `None` | Decode |
| - | - | - |
| `field "x" codec` | by the codec | the key is required |
| `field "x" (option_as_null codec)` | `null` | `null` is `None`; a missing key is an error |
| `optional_field "x" codec` | the key is left out | a missing key is `None`; a present value goes through the codec |
| `field "x" (option_as_nullish codec)` | `null` | a missing key and `null` are `None` |
| `field "x" (Codec.tagged_option codec)` | `{"_tag": "None"}` | `{"_tag": "None"}` or `{"_tag": "Some", "value": …}` |

`field … |> on_missing (fun () -> v)` gives a missing key the default `v`,
calling the factory once per decode; `null` or a wrong value is still an
error. `on_missing` accepts both pure and effectful factories (`Unit -> a` keeps
`PureCodec`, while `Unit ->{r; SchemaError} a` adds `r` to decoding services;
`on_missing_effect` remains as a deprecated alias). A block is a `PureCodec Json R`
(`Codec none none Json R`) when no field needs services to decode, and a
`Codec rd none Json R` otherwise: an effectful codec is never a `PureCodec`, and
using one as such is a type error.

## Codecs

| Function | |
| - | - |
| `Codec.decode`, `Codec.encode` | runtime, failing with `SchemaError` |
| `Codec.decode_result`, `Codec.encode_result` | pure, for a `PureCodec` |
| `Codec.json schema` | the canonical JSON form: records as objects, variants as `{"_tag": "Name", "_0": …}`, `Option` as the value or `null`, `Unit` as `null`, `BigInt` as a string |
| `Codec.fln schema` | the canonical FLN form (`Fln.Value`): records, tuples, lists, tagged variants, enums, fixed-width suffixes, `BigInt`, and `()` without JSON lossiness |
| `String.json`, `Float.json_finite`, `Float.json`, `BigInt.json`, `Codec.bool`, `Codec.list` | primitives; `Float.json_finite` refuses `NaN` and the infinities both ways, `Float.json` writes them as strings |
| `Codec.transform`, `Codec.transform_result` | unified pure/effectful and `Result`-based transformations (`Codec.transform_effect` is a deprecated alias) |
| `Codec.transform_as schema decode encode codec` | `transform` whose values are those of `schema`: a union or the errors of an `HttpApi` endpoint tell them from others by their constructors, which a plain `transform` cannot |
| `Codec.check predicate message` | pure or effectful check of the whole decoded value (2-argument `Codec.check_effect` stays separate when omitting the message) |
| `Redacted.json_reveal codec`, `Redacted.json_masked` | the explicit policies of a `Redacted` value: its content, or `"<redacted>"` one way |

A `Redacted` value has no JSON form without one of those policies:
`Codec.json` of a schema with a `Redacted` field fails to encode and decode
it rather than reveal it. Decoding reads only own data properties of its
input; a value met again on the path being decoded is a cycle and an error,
while a value shared by two paths is fine. `Json.parse` turns JSON text into
an `Unknown` to decode.

## FLN codecs and runtime entities

`Fln.Codec` builds direct `.fln` decoding and canonical serialization on top of
`Codec.fln` without an intermediate JSON step. Decode errors keep both the
schema path and the exact `.fln` source span (`Fln.Span`). `Fln.Codec.decode_with`
enforces configurable `Fln.Limits` (`max_depth`, `max_nodes`, `max_collection_len`,
`max_input_size`), optional record field defaults (`decode_with_defaults`),
unknown-field policies (`Strict`, `Ignore`, `Preserve`), and chained version
migrations (`apply_migrations`).

`Fln.Entity` adds open, extensible registries (`Registry`, `ComponentDef`,
`ComponentBag`, `Entity`, `Scene`) for heterogeneous runtime entities and
component trees resolved by constructor tag against registered `Schema` witnesses,
with per-component defaults, version migrations, forward-compatible unknown-component
policies (`RejectUnknown`, `IgnoreUnknown`, `PreserveUnknown`), and deterministic
canonical `.fln` formatting.

```flick
import Fln.Codec
import Fln.Entity as Entity

type alias Transform = { x : Float; y : Float; layer : UInt8 }
  deriving Schema

transform_def : Entity.ComponentDef Transform
let transform_def =
  Entity.component "Transform" Transform.schema
    |> Entity.with_default_value { x = 0.0; y = 0.0; layer = 0u8 }

registry : Entity.Registry
let registry = Entity.empty_registry |> Entity.register transform_def
```

## Exporters and adapters

`Codec.json_schema root codec` writes the JSON Schema 2020-12 of the wire
form exactly, or returns an `ExportError` naming the path of the node it
cannot state: `Profile.session -> JSON Schema: scoped resource has no wire
codec`. A check without an exact JSON Schema form, a check of a value
after a transformation, a fallible or runtime transformation or decoding
fallback, a `Redacted` value without a policy, an opaque witness
(`Schema.opaque`) and `Unknown` are refused; nothing is written as `{}` or
`true`. The checks of refined types it knows are `Checks.email`,
`Checks.non_empty` and `Checks.positive`; a check of the `Check`
module is written with its JSON Schema keywords when they are exact
(`Check.min_items 1` is `minItems`, `Check.lowercased` is refused because
its pattern is looser than the check). A recursive type becomes a `$ref`
into `$defs`; `Codec.annotate` adds a `title` and `description`.

From the command line, `flick schema export <Module.value> --target json-schema-2020-12|openapi-3.1 --out <file>`
(a contributed command of `std`, also invocable as `flick std:schema export`)
runs `Codec.json_schema` or `HttpApi.openapi` through the project's selected
backend (`flick/js` on `rt` or `effect`, or `flick/go` with
`[tools] "flick/go" = ["go"]` and no Node). An `ExportError` writes nothing and
reports `FLICK-D008` anchored to the exported declaration.

`Codec.standard codec` is a Standard Schema V1 object that validates
synchronously. `Codec.standard_async codec` is made at run time: its
`validate` returns a promise run with the services and under the scope of
where it was made, and once that scope has closed it reports an issue.

`Schema.arbitrary schema` generates values for property tests; a refined
type needs `Schema.with_generator`.

## Ready-made checks and codecs

`Check.apply check codec` restricts what a codec decodes and encodes with
a check: lengths and code points, patterns, string
forms (`Check.uuid`, `Check.base64`), number, `BigInt`, `BigDecimal` and
`Ord` bounds, list items and uniqueness, set sizes, and the keys of a
`Codec.entries` dictionary. `Codec` adds ready transformations
(`Codec.trim`, `Codec.number_from_string`, `Codec.base64_string`,
`Codec.json_string`, `Codec.split`), literals, dictionaries, decoding and
encoding fallbacks, runtime checks and XML encoding; `Duration`,
`BigDecimal`, `Chunk`, `HashSet` and `HashMap` have JSON codecs, and
`Arbitrary`, `JsonSchema` and `Differ` provide generators, dialect
conversions and JSON patches.

## Running decoders

Schemas and codecs are Effect Schema values: a `Schema a` is an Effect
Schema of the program's values of `a`, and a codec an Effect Schema codec
from its wire form, so JS code can use them with Effect directly, and
`--declarations` projects them as `Schema.Codec<A, I, RD, RE>`. The Effect Schema
interpreter is the baseline. `flick build --schema-aot` (or
`[target.js] schema-aot = true`) loads the app's modules once on Node, hands the codecs
they make while loading to the `SchemaAOTCompiler` of Effect and writes the
static module `schemas.aot.js`; the runner collects the same codecs and
installs it before `main` starts. A codec made later, or a node the
compiler does not handle, keeps the interpreter, and a module that no
longer matches the program is skipped with a warning. Both give the same
outcome on every input; a test compares them on random inputs.
