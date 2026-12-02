# Executable code identities

The native compiler can project a checked value into a local body and close the
runtime references between supported values. A caller supplies the resolved,
locked origin of each module, including the standard library. The projection
uses those logical origins across checkouts. Local workspace IDs must distinguish
independent packages that have the same module names.

The local payload is a three-element array containing the number of type
parameters, the optional declared layout type and the expression. Each expression
contains its optional layout type and a tagged node. Lambda and pattern binders
introduce slots in left-to-right order. A reference records how many binders
separate it from its binder, with zero denoting the innermost. Globals identify
their origin, module and name. Arguments, fields, application stages, evaluation
direction and strictness remain ordered. Source spans live in the ordinary IR.
The core calculus uses the same binder convention. [Term syntax](../../formal/Formal/SyntaxTm.lean)

Only the variants with assigned tags in the encoder can produce a body. For
example, static evidence and foreign definitions currently require the enclosing
compiler's ordinary conservative path. Checker-only requirements such as error
rows are validated through the semantic interface. A closed code reference can
be shared between independent executions, each with its own mutable state and
initializers. [Body schema](../../flick-core/src/ir/identity/body.rs)
[Checker dependencies](checker-dependencies.md)

The closure algorithm computes strongly connected components of runtime value
references. Members are sorted by the UTF-8 bytes of the origin, module and name.
Each member records its ID, body digest and the targets of the body's global
references in the same logical-ID order. Each internal target is encoded as
`[0, member]`, each external target as `[1, group_digest, member]`. The local
body preserves the occurrence and order of each use. A rename can change the
member's ID, index and group digest. Reordering source declarations preserves
all three. A missing target prevents publication of every closure that depends
on it. [Group schema](../../flick-core/src/ir/identity/closed.rs)

## Reproducing the vectors

Hash the deterministic CBOR encoding of `[domain, 1, payload]` with BLAKE3-256.
Arrays and strings have definite lengths. Integers and lengths use their shortest
CBOR heads. Strings are UTF-8. Digests are 32-byte strings. Floating literals
carry big-endian IEEE bit strings with separate width tags. Positive and negative
zero keep their bits, and NaNs of the same width share a quiet NaN encoding.

The published inputs are independent Flick compilations of `Vectors.answer : Int`
with literal values 7 and 8. The following diagnostic notation specifies their
CBOR values. Substitute each literal for `n` and encode the digests as CBOR byte
strings, without a hex-text conversion.

```text
int = [0, ["std", "Prelude", "Int"], []]
body = ["flick:body:v1", 1, [0, int, [int, [0, [0, n]]]]]
member = [["workspace:vectors", "Vectors", "answer"], BLAKE3(CBOR(body)), []]
group = ["flick:code-group:v1", 1, [member]]
```

The expected bytes were framed independently using CBOR's definite-length
array, text, unsigned-integer and byte-string rules. The reference digests were
computed with the upstream BLAKE3 portable C implementation. Compare both bytes
and digests for every vector in a fresh process on each host. When reviewing a
format change, derive the expected bytes from the schema first, verify the digest
independently, and change the schema or domain version before an incompatible
encoding ships. [Published vectors](../../tests/semantic-identity/v1.json)

```sh
cargo test --locked -p flick-core --lib published_semantic_hash_vectors
```

## Typed addresses

The native Rust API distinguishes the logical name of a declaration (`DefId`),
the name of a nominal type (`TypeId`), a query, a fully specified action and
its results. `DefId::from_export` looks up the export's **defining** module
in the resolver's provenance map. The entry supplies its locked package and
canonical module name and, for an instance, the applying package and stable
application name. The ID also includes the declaration's name, namespace and
form. A facade can re-export the same ID across packages. Different sites
and different applying packages generate distinct IDs. A named source module
retains its declared name, including a name such as `Parent.HomExpression1`.
For a materialized application the loader's name only selects the template
and stable site from the map. Renumbering it leaves the ID unchanged. The
producer must omit anonymous or ambiguous applications for which it cannot
supply a unique stable site. A missing entry, mismatched source name or
incomplete package/module identity yields no ID and keeps the enclosing
compiler result as the reuse boundary. `TypeId` accepts a resolved ADT, opaque or abstract type, error or
service. A transparent alias refers to its underlying type. These logical names are independent of their
structural semantic hashes and executable layouts. [Logical IDs](../../flick-core/src/ir/identity/logical.rs)

Each content address carries four one-byte tags, followed by its 32 digest
bytes in standard BLAKE3 order. The first byte identifies the envelope protocol
(currently 1). The second identifies the hash algorithm (1 for BLAKE3-256).
The third is the domain in the table below. The fourth identifies the domain
schema (currently 1 for every entry). Decoders require exactly 36 bytes and
reject any unknown or mismatched tag. Successful decoding identifies a
candidate object. Upon retrieval a store must verify the expected address
against that object's canonical bytes. The older v1 body and group schemas
embed raw digests at positions that already specify their domain, schema and
algorithm. Use the full envelope for standalone addresses.

| Domain tag | Rust type | Domain name | Input whose change affects this identity |
| --- | --- | --- | --- |
| 1 | `SourceHash` | `source` | Exact file bytes |
| 2 | `TypeHash` | `type` | Canonical semantic type and the semantics it consumes |
| 3 | `InterfaceHash` | `interface` | Exposed checked contract, including checker-only facts |
| 4 | `BodyHash` | `body` | Canonical local executable body |
| 5 | `CodeHash` | `code-group` | Local bodies, logical references and external closed code |
| 6 | `InstanceHash` | `instance` | Instance declaration and implementation |
| 7 | `EvidenceHash` | `evidence` | Selected evidence and its dependencies |
| 8 | `FactHash` | `fact` | Canonical analysis result |
| 9 | `ProofHash` | `proof` | Proof object and its kernel contract |
| 10 | `LayoutHash` | `layout` | Representation and layout contract |
| 11 | `SpecializationKey` | `specialization` | Specialization request, relevant evidence and policy |
| 12 | `QueryKey` | `query` | Logical query and arguments |
| 13 | `ActionKey` | `action` | Provider, input objects and consumed compatibility versions |
| 14 | `ArtifactHash` | `artifact` | Result bytes |
| 15 | `ManifestHash` | `manifest` | Canonical snapshot manifest |

The hash preimage is the deterministic CBOR array
`["flick:<domain>:v1", 1, payload]`. Bodies and groups use the structured
payloads above. Every other domain accepts the producing layer's canonical
octets as a definite-length CBOR byte string. Distinct types prevent a local
body from being passed to an API expecting closed code or an action. Source
and artifact producers supply the actual file or artifact bytes. A semantic
producer owns its projection, stable ordering and dependency coverage. A
typed digest alone cannot establish that the producer included all inputs.
[Address API](../../flick-core/src/ir/identity/address.rs)

`project::cache::Key::action_key(provider)` encodes a labeled action's
canonical octets as CBOR `[provider, pin, [[label, digest], ...]]`, with text
labels and unkeyed 32-byte BLAKE3 digests of the exact input bytes. Entries
are sorted by UTF-8 label then original input bytes and retain duplicates.
The generic action encodes `pin` as null. `Key::backend_action_key(provider,
selected_backend)` requires the selected `LockedBackend` and encodes its
`[id, version, sha256]` text fields in that slot. Changing a download mirror
preserves the emission key for the same verified component. Providers must
supply their action kind, version and all other observed inputs.
The typed API is additive. Existing on-disk CLI and package caches retain their
own key algorithms, formats and trust rules. [Labeled action inputs](../../flick-core/src/project/cache.rs)

The protocol and algorithm describe how to compute and transport an address.
The domain schema describes the canonical object shape. An incompatible
change to this shape requires a new schema and domain string. Language
semantics, IR schema, backend ABI, specialization, optimization, runtime ABI,
FFI, memory model and proof kernel are independent versions included by
providers that consume them. A backend upgrade can change an emission action
while retaining identical source, body and closed code IDs. Digest equality
assumes collision resistance of BLAKE3-256. It supplies neither provenance
nor authorization to accept an action result. For v1 (RFC Q6), these IDs
belong to compiler tooling. Flick source has no hash literals or reflection API.

For payload `00 ff 42` use the CBOR byte string `43 00 ff 42`. The table
pins the complete digest after the four-byte wire header. These values were
obtained with the upstream portable BLAKE3 C implementation over independently
assembled deterministic CBOR. [Executable cases](../../flick-core/src/ir/identity/address_tests.rs)

| Header (hex) | Digest (hex) |
| --- | --- |
| `01 01 02 01` | `686cd24d4e9f438725b68a4d7820f569de1eea0751881b2edfcfe798402f440c` |
| `01 01 03 01` | `0785187b35b71eebf1520ef0b007144209fd4b6a6c1ef6a40b1105423ac50ff2` |
| `01 01 0e 01` | `a15225030ece718f2441f0cd0918803c8c6440d5face87aeb264c07e46bc1773` |
| `01 01 0d 01` | `47c813c24a23462c8f540d3afedfbcbb6c3a681125a0c50d7c3962ceec054b70` |

```sh
cargo test --locked -p flick-core --lib ir::identity::
cargo test --locked -p flick-core --doc ir::identity
```
