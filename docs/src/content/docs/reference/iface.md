---
title: "`.iface` — native module interface"
---

An `.iface` file describes what one module exposes, in the form the checker
needs. Ordinary imports use those checked types directly. Static parameterized modules also
carry a checked template that is instantiated for its module arguments. A saved
native package can instantiate it without the original checkout (see
[Compiler architecture](../../contributing/implementation-decisions/#compiler-architecture)).
It is versioned JSON, written on one line. `.d.ts` is only a projection for TypeScript; `.iface` is the source of truth for Flick importers.

The schema has the version `IFACE_VERSION` of `flick-core/src/iface.rs`.
The current schema includes module visibility,
`type module` contracts, nested static modules, higher-order signatures, the
`exists` type form, implicit conversion instances, inferred parameter variance,
the invariants of refined types and the companions of re-exported types. Every schema change
bumps the version; a compiler rejects any other version with `FLICK-P010`,
naming the version it found and the one it reads. The simplified example below
shows the envelope, with the two versions a real file holds as placeholders;
use the current compiler to write an interface for a new package.

## Example

```text
{
  "iface-version": <IFACE_VERSION>,
  "compiler": "<version of flick>",
  "module": "App.Shapes",
  "exports": [
    { "module": "App.Shapes", "namespace": "type", "name": "Shape", "decl": "adt" },
    { "module": "App.Shapes", "namespace": "constructor", "name": "Circle", "decl": "constructor", "parent": "Shape" },
    { "module": "App.Shapes", "namespace": "type", "name": "Id", "decl": "opaque" },
    { "module": "App.Domain", "namespace": "type", "name": "User", "decl": "alias" },
    { "module": "App.Shapes", "namespace": "value", "name": "area", "decl": "let" }
  ],
  "hidden": [
    { "name": "Square", "parent": "Shape" }
  ]
}
```

Rebuild dependencies written with an older schema; changing the version
number by hand cannot recover missing capture information. A template's
`capture.scopes` records each defining module and source-prefix boundary,
with the counts of bindings and inherited imports in scope there. Offline
instantiation checks the saved prefix and keeps its original entity owners;
later arguments do not enter that lexical environment.

| Field | Meaning |
| - | - |
| `iface-version` | schema version; must equal the compiler's |
| `compiler` | version of the compiler that wrote the file; must equal the reader's |
| `module` | full name of the described module |
| `package` | the source package the module belongs to, as the run that wrote the file found it, such as `std` for `Monoids`; omitted for a module of the project and for a built-in one |
| `modules` | exported static module members, each with its own interface; omitted when empty |
| `parameterized` | checked higher-order signature of a static parameterized module; arrows retain scoped binder identities, parameter signatures, result signatures and atomic group sizes; omitted for structures |
| `signature_explicit` | `true` when the parameterized module result comes from an explicit declaration or ascription; public aliases cannot inherit a private inferred result |
| `member_of` | owner namespace and member name for a generated static member; external access uses the checked parent view |
| `template` | checked static body (`source`) and its lexical `capture`: module bindings, signature origins, partial arguments with the caller's namespace access, lexical namespaces, inherited-import count and definition package; omitted for ordinary structures |
| `private` | `true` for a module importable only within its package; omitted otherwise |
| `when` | optional environment condition string from `@when "<cond>"` on the module header; omitted when unconstrained |
| `incomplete` | `true` when the module's source did not parse in full; importers take on trust names they do not find, while finished exports stay typed and checked; omitted when false |
| `exports` | the module's interface, in the order of its `exposing` list |
| `qualifiers` | the imported modules its `exposing` list names as `module M`, which an importer reaches by their paths as if it imported them; omitted when empty |
| `hidden` | constructors of exported types that are not exported, so an import of one gets a precise `FLICK-R005`; omitted when empty |
| `docs` | the `///` comment of each export the module declares, by name, which its `.d.ts` carries as JSDoc; omitted when empty |
| `passes` | the service rows each exported value passes through: it takes no runtime step of its own beyond calls at those rows and raises, so a `mut` block of a pure function may call it with local callbacks; omitted when empty |
| `instances` | the instances of the module and of every module it depends on, except built-in ones; omitted when empty |
| `invariants` | the invariant of each exported type with one the compiler proves, such as a refined type, of the module and of every module it depends on: the type, its hidden constructor, its `check` and `value`, the member that proves one, the base and the check as a formula; an importer checks it against the exports before `T.prove` reads it; omitted when empty |
| `proofs` | the names of the proofs the module declares, which a proof of an importer may use as `M.name`: the importer replays each one before it relies on it, so no success is read from the interface; omitted when empty |
| `lemmas` | the type of each of `proofs` as a lemma: the types of its parameters, a `proof` of each premise, and the `proof` of its goal as the result. A proof of an importer that gives it a value of another type is refused with `FLICK-T003`; omitted when empty |
| `certificates` | each proof among `proofs` that certifies a named dictionary, `lawful C T from value`: its name, the constraint `C T` and the module and name of the value. A module contract's `proof` requirement matches it, and where the contract is used the proof is replayed against the module's definitions, so no success is read from the interface; omitted when empty |
| `machines` | the [state machines](../machine/#reading-the-rules) of the module: each with its `name`, the version `semantics`, a `digest` of its code, its `graph` and, with `publish model`, its `model`. A name the module does not export appears as `_1`. Not part of the fingerprint: an importer checks the same whatever a rule says; omitted when empty |
| `abi` | how the compiled code represents what the module defines, see [ABI](#abi); written by `flick build`, absent from `flick check` |
| `dependencies` | the fingerprint of each imported module's interface the module was built against; omitted when empty |
| `source` | the module's source, relative to the root of its package, so editors find declarations in a published package; written by `flick build` |
| `targets` | the targets `flick build` compiled the module for, `["js"]` today; environment compatibility is checked via module `@when` and package `when` conditions (`FLICK-P064`); omitted when no build wrote the file |

A native saved package keeps both these templates and the portable IR of their
ordinary dependencies. It can instantiate a factory for a new argument and build
JS or Go with `--offline` after the original `.fl` files have been removed. The
package manifest, lock and saved artifacts must still be available. Path
packages remain keyed by their current source files; an immutable fetched
package is keyed by its locked checksum. A changed original file is reported
as `FLICK-P034` during a build instead of mixing it with saved code.

Compiler-only builds without `native-project` or `build-artifacts` omit persistent
templates from serialization. They still elaborate static module expressions
from available source; disk package caches and published template metadata belong
to those capabilities.

Captures retain access to the definition package's private implementation
modules. That access belongs to the stored body; importing its public factory
does not grant clients access to those private paths. A template body change
invalidates its fingerprint, while API comparison uses the public signature and
nested members rather than the implementation body.

Each export names an **entity** by `module`, `namespace` and `name`. `module`
is where the entity is *defined*: a re-export keeps the defining module, which
is how importers see that two names are the same entity (above, `User` is
re-exported from `App.Domain`).

| `namespace` | Entities |
| - | - |
| `value` | `let`, `foreign`, class methods |
| `type` | types, `error`, `kind` and its members, services, classes |
| `constructor` | ADT constructors, the constructor of an `error` |

| `decl` | Declaration | `parent` |
| - | - | - |
| `let` | `let`, or a signature whose definition is checked later | — |
| `foreign` | `foreign` | — |
| `method` | a method signature of a class | the class |
| `adt` | `type T = A \| B` | — |
| `alias` | `type alias T = …` | — |
| `opaque` | `opaque type` | — |
| `refined` | `refined type` | — |
| `abstract` | `type T` without a definition | — |
| `error` | `type error E …` | — |
| `kind` | `kind K = …` | — |
| `kind-member` | a member of a `kind` | the kind |
| `type-let` | `type let F … = …` | — |
| `service` | `service` | — |
| `class` | `class` | — |
| `constructor` | a constructor | its type |

`T(..)` in an import exposes the exports whose `parent` is `T`.

An exported type also exports its companion values as `value` entities named
`T$member`, which no source name can spell (`T$table` of a `sql table`): `T$schema` of a type deriving
`Schema`, `T$parse` and `T$value` of a refined type, and `T$json` of a
refined type with a schema. `T.schema` and `T.parse` name them. An export
of a declaration of the module has `at`, the UTF-8 byte range of its name in
`source`. A class's
`definition` lists in `defaults` the methods with a default definition.

### Types and kinds

An importer's checker takes the types of a dependency from its interface
only, never from its source. A module with syntax errors is not type-checked;
its exports carry no types, and importers accept any use of them.

| Field | On | Contents |
| - | - | - |
| `type` | values, constructors | the full type: `forall` with the kinds of its variables, constraints, effect arrows and rows |
| `definition` | types, errors, services, classes, kinds | `kind`, `form` and optional `variance`, `native`, `stores`, `waits`, `ownership` and `capabilities`, see below |

```json
{ "module": "App.Shapes", "namespace": "value", "name": "wrap", "decl": "let",
  "type": { "forall": {
    "vars": [ { "name": "f", "kind": { "arrow": ["type", "type"] } }, { "name": "a", "kind": "type" } ],
    "body": { "fun": {
      "param": { "app": { "head": { "var": "f" }, "arg": { "var": "a" } } },
      "result": { "record": { "entries": [ ["value", { "app": { "head": { "var": "f" }, "arg": { "var": "a" } } }] ] } }
    } }
  } } }
```

Types are tagged objects; a row lists `entries` sorted by label and an
optional `tail`. Entries of a record row are labeled with field names, those
of a service or error row with the element's `Module.Name`, those of a
capture row with `^` and the region variable.

| Type | JSON |
| - | - |
| `Float` | `{ "con": { "module": "Prelude", "name": "Float" } }` |
| type variable `a` | `{ "var": "a" }` |
| `F a` | `{ "app": { "head": F, "arg": a } }` |
| `a -> b` | `{ "fun": { "param": a, "result": b } }` |
| `a ->{r; e} b` | `{ "fun": { "param": a, "effects": { "services": r, "errors": e }, "result": b } }` |
| `(a, b)` | `{ "tuple": [a, b] }` |
| `{ x : T \| r }` | `{ "record": { "entries": [["x", T]], "tail": r } }` |
| `{Users \| r}`, `none` | `{ "row": { "entries": [["App.Users.Users", …]], "tail": r } }`, `{ "row": { "entries": [] } }` |
| `r1 + r2` | `{ "union": [r1, r2] }` |
| hidden qualifier `T^{s}` | `{ "captured": { "ty": T, "captures": { "row": { "entries": [["^owner-local", { "tuple": [] }], ["^s", { "var": "s" }]] } }, "value": false } }` |
| whole generic bound `a^c` | `{ "bounded": { "ty": { "var": "a" }, "captures": { "row": { "entries": [["^owner-local", { "tuple": [] }]], "tail": { "var": "c" } } } } }` |
| `forall a. C a => T` | `{ "forall": { "vars": [{ "name": "a", "kind": K }], "constraints": [C a], "body": T } }` |

`bounded` refines a complete generic value's capture bound while preserving
the underlying type and its qualifications. `captured` retains a hidden or
stored qualifier. Its required `value` flag is `false` for an explicit or
stored qualification and `true` when classification is deferred to a value
boundary, for example while a higher-kinded head is unresolved. Importers
must preserve both tags and the flag: replacing them with one qualifier or
dropping a zero row can lose capture soundness. See [Regions and captures](../regions/).

Kinds are `"type"`, `"service-row"`, `"error-row"`, `"capture-row"`,
`"symbol"`, `"region"`, `"constraint"`, `"service"` (an element of a service
row), `{ "row": K }`, `{ "named": { "module": …, "name": … } }` for a `kind`
declaration and `{ "arrow": [K1, K2] }`.

| `form` | Fields | Declaration |
| - | - | - |
| `nominal` | — | built-in, `type T`, `opaque type`, `refined type`; also an opaque ADT, whose constructors stay hidden |
| `adt` | `constructors` | variants, every constructor including unexported ones (for exhaustiveness) |
| `error` | — | `type error E …`; its constructor is `E` |
| `alias` | `params`, `body` | transparent alias |
| `service` | `params`, `operations` (`name`, `type`) | `service`; `operations` hold the types as declared, without the service itself, and an importer derives `S.Impl` from them |
| `class` | `params`, optional `param_ownership`, `supers`, `fundeps` (`from`, `to`: parameter positions), `methods` | `class`; `supers` holds plain constraints and quantified superclasses (`forall`), methods are `value` exports whose type starts with the class constraint |
| `kind` | `params`, `members`, optional `member` | declared kind parameters with their positivity flags, constructor names and the kind of a constructor sharing the declaration's name |
| `kind-member` | — | a member of a `kind` |
| `type-let` | `params`, optional `recursive` and `body` | a type-level function |

Schema 38 stores the checked body of each reducible type-level function.
If the body uses a private callback, its checked definition travels in
`support_types`. Importers can then compute a record shape using the
interface alone. Rebuild packages that supply version 37 or older interfaces.

Schema 44 adds an optional `waits` to the definition of a data type, an
error type or an opaque alias: the type-level calls its fields or its body
wait on, over the positional parameters `$0`, `$1`, …. Each is one more,
hidden, type parameter of the type in the IR, so an importer of an abstract
type still passes the answer of each call where it uses the type. Rebuild
packages that supply version 43 or older interfaces.

Schema 51 adds an optional `stores` boolean on `definition` (`true` when a
native `type` with `@native when` is marked `@stores`, omitted when `false`),
so importers preserve hidden storage for `@stores` native types on every target
whether exported opaque or with constructors. Rebuild packages that supply
version 50 or older interfaces.

Schema 52 records memory requirements and preferences, including those of helpers in the optional
`memory` list of a value summary. Each entry carries a version, the storage
operation with its owner, and the range it addresses. A reader rejects stale
versions and malformed requests. A mandatory property affects the dependency
fingerprint. The backend still checks reached instructions, and the host
checks the actual address and permissions at use time. Rebuild packages that
supply version 51 or earlier interfaces.

Schema 53 adds the optional `inline` of a value summary: `prefer`, `always` or
`never` when the definition carries `@inline`, `@inline always` or
`@inline never`, omitted when it carries none. Only exported values have a
summary, so the hint of a private function is never written, and a selected
`@native` binding has none. An importer that has only the interface has no body
to expand and keeps the call. Rebuild packages that supply version 52 or earlier
interfaces.

Schema 54 adds the optional `param_name` field on `fun` type nodes for
documentation-only named parameters `(name : T) -> R`, omitted when unnamed.
Parameter names are stripped before computing `.iface` fingerprints, so adding
or renaming a parameter name preserves downstream compilation caches. Rebuild
packages that supply version 53 or earlier interfaces.

Schema 56 adds the optional `capabilities` list on the `definition` of an
opaque type: the [storage capabilities](../ownership/#storage-capabilities-send-share-deepimmutable)
its representation has. Each entry names the class (`send`, `share` or
`deep_immutable`) and, in `when`, what each type parameter must have,
by position. The list is omitted when empty; an importer gives an opaque type
only the capabilities it lists. Rebuild packages that supply version 55 or
earlier interfaces.

Schema 57 writes the owner element, `["^owner-local", { "tuple": [] }]`, into
capture rows: [storage only its owner may use](../regions/#storage-only-its-owner-may-use).
Every written qualifier but `^{}` admits it, so `T^{s}` and `a^c` carry it
and `T^{}` does not. A version 56 reader would read `^{s}` as ruling that
storage out. Rebuild packages that supply version 56 or earlier interfaces.

### Storage effects, field modes, and ownership contracts

An `.iface` file publishes every storage and ownership contract an importer
needs to check calls identically to whole-source compilation:

- **Field modes:** mutable and atomic record fields travel in exported schemes,
  aliases, constructors, and `type module` requirements as `$storage.Mutable`
  and `$storage.Atomic` applications. Changing a public field between
  immutable, `mut`, and `atomic` changes the interface fingerprint (`MAJOR` in
  `api_diff`) and invalidates dependent caches.
- **Local storage regions and borrows:** `mut s` (`$storage.State s`),
  `Local s`, `Owned`, `Once`, `^c` capture rows (with `^owner-local` where
  admitted), and `passes` travel in exported schemes and top-level interface
  fields so imported borrows, escape checks (`FLICK-G001`), and move checks
  (`FLICK-T106`) agree with whole-source builds.
- **Consumption and capability contracts:** `linear` and `affine` qualifiers
  travel on `TypeDef.ownership`, class `param_ownership`, `forall` binders, and
  `ModuleRequirement::Type`. Opaque, error, and `@native` types publish their
  derived or declared storage capabilities (`send`, `share`, `deep_immutable`)
  in `definition.capabilities`, while `abi.values[].ownership` carries checked
  per-value ownership summaries (`OwnershipSummary`).
- **Module ascription projection:** sealing a module through a `type module`
  signature enforces exact field modes, local effects, and ownership modes.
  Abstract `type T` projections clear underlying `capabilities`, `stores`, and
  `native` metadata so an implementation never leaks unadvertised storage
  guarantees through an abstract boundary, while keeping exported service tags
  (`@owner`, `@sync`, `@sync-reader`).
- **Private edits vs. public changes:** edits confined to private function
  bodies or private mutable helpers keep the module's `.iface` fingerprint
  unchanged (`PATCH` in `api_diff`) and allow dependent modules in `ModuleStore`
  to reuse cached checks.
- **Malformed, incomplete, or older interfaces:** on read (`iface::read`),
  older `iface-version` files fail closed with `FLICK-P010` instructing a
  rebuild; malformed `capabilities` entries (unknown or duplicate class,
  contract on a non-opaque/non-error/non-`@native` form, out-of-range or
  duplicate parameter index, non-capability parameter kind such as `Region`, or
  unknown `when` class) and stale or malformed `abi.values[].ownership`
  summaries are rejected with an actionable error naming the offending module,
  declaration, and field; corrupt on-disk `ModuleStore` cache files are ignored
  safely and rebuilt cleanly from source.

A reader trusts the bodies of type-level functions only once they could
have come from the checker. Every binder a body names is in scope, and every
constructor pattern has as many fields as its constructor. A parameter's
pattern fits the kind the declaration gives it. What a body names in a
module the interface describes travels with it, and operators carry the
markers the checker writes. A `recursive` body still calls itself on a
smaller argument (`FLICK-T103`). Otherwise the interface is refused before
any body is evaluated. The provider makes sure that an exposed `type let`
names, in its kind and in what it reduces to, only what its module exposes,
and that it reduces outside the module as inside (`FLICK-T105`); a private
helper it calls travels in `support_types`.

Transparent aliases are expanded in every exported type, so an importer never
needs the alias of a module it does not import. An opaque type is `nominal`
outside its module: importers cannot see its representation.

A parameterized data type (`nominal`, `adt` or `error`) or class (`class`)
carries `variance` as an array of `"covariant"`, `"contravariant"`,
`"invariant"` or `"bivariant"` in parameter order (omitted when empty or
unknown). Non-`Type` and higher-kinded parameters are always `"invariant"`.
Importers validate the arity and parameter kinds before trusting serialized
variance and keep missing or unknown metadata conservatively invariant (as for
abstract types, opaque type aliases and classes without variance metadata);
changing exported variance changes the module's fingerprint and is a breaking
API change.

### Instances

```json
{ "module": "App.Shapes", "name": "Show (List a)",
  "vars": [ { "name": "a", "kind": "type" } ],
  "context": [ { "app": { "head": { "con": { "module": "App.Shapes", "name": "Show" } }, "arg": { "var": "a" } } } ],
  "head": { "app": { "head": { "con": { "module": "App.Shapes", "name": "Show" } },
                     "arg": { "app": { "head": { "con": { "module": "Prelude", "name": "List" } }, "arg": { "var": "a" } } } } } }
```

`module` declares the instance and `name` is its head as written; `head` and
`context` are over `vars`, with transparent aliases expanded. An importer
checks its own instances against these for overlap and functional
dependencies, and resolves constraints with them.

`implicit: true` marks an `@implicit` conversion instance. The field defaults
to `false` and is omitted when false. Importers use it when choosing a unique
one-step conversion between ground nominal types.

### ABI

```json
"abi": {
  "data": [ { "type": "Shape", "constructors": [
    { "name": "Circle", "tag": "@acme/shapes/App.Shapes.Shape.Circle", "arity": 1 } ] } ],
  "dictionaries": [ { "instance": "Show (List a)", "export": "$i_Show_List_a_19082212",
    "context": 1, "methods": ["show"], "supers": [] } ],
  "values": [ { "name": "area", "stages": ".", "dicts": 0, "partial": false } ]
}
```

| Field | Contents |
| - | - |
| `data` | each type and error the module declares, with its constructors: `id` is the qualified id (package, module, type, constructor), `tag` the `_tag` of their values, the name and a hash of the id (none for an `unboxed` or `untagged` type, whose values are their field), `arity` the fields `_0` … |
| `dictionaries` | each instance the module declares: the JS `export` of its dictionary, how many context dictionaries it takes, its `methods` and the superclasses it has a `$Class` getter for |
| `values` | each exported value: `stages` has one character per parameter of its definition, `.` for a pure and `!` for a runtime arrow; `dicts` counts the dictionaries it takes first; `partial` is `false` only when applying it to all its parameters certainly neither throws nor diverges; `inline` is the hint of its definition, if any |

The optional `optimize` field in an exported function's summary holds
`speed`, `size` or `none`. An absent field leaves the backend's usual
policy in effect. Readers reject unknown modes.

[codegen.md](../codegen/) describes the representation these fields name.

### Fingerprints

The fingerprint of an interface is a 64-bit FNV-1a hash, as 16 hex digits,
of its JSON without `dependencies`, `source`, `docs`, `targets`, the `at` of
exports, and documentation-only `param_name` fields on function arrows, and then
of the list of its `targets`: moving, documenting, or renaming parameter labels
changes nothing for importers. Equal fingerprints mean that code
compiled against one interface is valid against the other. `dependencies`
records the fingerprint of every imported module's interface at build time.

### Quantified superclass compatibility and caching

Quantified superclasses (`forall ᾱ. P̄ => H`) are stored as `forall` entries
in a `class` definition's `supers` list, preserving binder kinds, ownership
qualifiers, and capture qualifiers (`captured`/`bounded`). Class instances
record their superclass slots in `abi.dictionaries[].supers`, and `type module`
class contracts match quantified superclasses up to class-parameter and binder
alpha-renaming while checking exact class-parameter ownership.

Persistent `.iface` files, `ModuleCache`/`ModuleStore`, and `PackageCache` are
keyed by compiler and schema versions (`IFACE_VERSION = 62`, IR `0.38.0`) and
are independent of per-run local solver memoization:

- Comment or documentation edits preserve `iface::fingerprint` and reuse
  downstream modules across incremental checks and fresh-process store hits.
- Alpha-renaming a quantified superclass binder (`m` -> `n`) is a `PATCH` API
  change and preserves canonical semantic identity (`TypeHash`, `InterfaceHash`,
  `EvidenceHash`, `SemanticSidecar`), while changing the exact `.iface`
  fingerprint because source binder spellings stay in `.iface` for diagnostics
  and re-exports; warm rechecks match clean builds.
- Changing a quantified premise, head, kind, ownership, or capture contract, or
  adding a competing instance (`FLICK-C003`), invalidates affected consumers
  and produces the same diagnostics and IR as a clean build. Editing an
  instance method body re-lowers the defining module and propagates into both
  debug and release outputs.

The verified cross-version compatibility matrix (pinned under
`tests/compat/quantified/`) is:

| Artifact | Producer revision / version | Current reader (`v62` / IR `0.38.0`) |
| - | - | - |
| `.iface` v51 (plain pre-quantified or initial quantified) | Pre-v52 compilers (`iface-version: 51`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v52 (value summaries without inline hints) | Pre-v53 compilers (`iface-version: 52`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v53 (before optional `param_name` on `fun`) | Pre-v54 compilers (`iface-version: 53`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v54 (before unified pure/empty-row arrows and sealed `Alloc`/`State`/`IO`) | Pre-v55 compilers (`iface-version: 54`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v55 (before storage capability contracts) | Pre-v56 compilers (`iface-version: 55`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v56 (before the owner element in capture rows) | Pre-v57 compilers (`iface-version: 56`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v57 (before canonical pure arrows with `stage`) | Pre-v58 compilers (`iface-version: 57`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v58 (before the borrowed arguments of foreign functions) | Pre-v59 compilers (`iface-version: 58`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v59 (before the state machines of a module) | Pre-v60 compilers (`iface-version: 59`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v60 (before the states inside others of a machine) | Pre-v61 compilers (`iface-version: 60`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v61 (before the types of lemmas) | Pre-v62 compilers (`iface-version: 61`) | Rejected by version (`FLICK-P010`); rebuild package |
| `.iface` v62 (types of lemmas + statecharts + borrowed foreign arguments + canonical pure arrows with `stage` + owner element + storage capability contracts + unified arrows + sealed `Alloc`/`State`/`IO` + quantified superclasses + ABI with inline hints + `type module` + optional `param_name`) | Current compiler (`iface-version: 62`) | Accepted; round-trips losslessly and checks importers from `.iface` alone |
| `.iface` v63+ (future unknown `form`) | Future compilers (`iface-version > 62`) | Rejected by `iface-version` before full payload decode |
| Portable IR `0.24.0` to `0.37.0` / `0.39.0+` | Older or future IR minor versions | Rejected with `Error::Version` in JSON and CBOR, and rejected by backend handshake (`Descriptor.ir`) before code generation |
| Portable IR `0.38.0` (`Dict::Lambda`, `Dict::Apply`, quantified `Constraint`, inline hints, `Pat::As`, contravariant `Lift::Stage.param`, budgeted arena intrinsics, buffer pool intrinsics, storage requirements per reached item, the static area intrinsic, the `@no_alloc` demands, host stack buffers, bytes and loans of a foreign call, operations of a record) | Current compiler (`0.38.0`) | Accepted in JSON and CBOR and validated; unknown `Dict` variants under `0.38.0` fail with `Error::Format` |
| Corrupt or unreadable module store entry | Interrupted or damaged cache file | Ignored safely and rebuilt cleanly from source |

Compatibility outside this matrix (for example mixing pre-v62 `.iface` files or
pre-`0.38.0` backend components without rebuilding) is unsupported and fails
closed at version gates rather than silently reusing stale evidence.

## Location in a package

`flick build` writes `A/B.iface` next to `A/B.js` in the output directory.
Dependents compile a Flick library from its sources or restore its saved
checked package, including static templates (see
[project.md](../project/#flick-dependencies)).
