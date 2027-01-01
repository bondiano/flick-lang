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

Only the variants with assigned tags in the encoder can produce a body. Top-level
value definitions carrying static class-dictionary parameters and foreign
definitions currently require the enclosing compiler's ordinary conservative
path; local expressions, patterns, statements, handlers, control loops, owner
evidence and checked storage operations are encoded under schema `1`. Checker-only
requirements such as error rows are validated through the semantic interface. A
closed code reference can be shared between independent executions, each with
its own mutable state and initializers. [Body schema](../../flick-core/src/ir/identity/body.rs)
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
computed with the upstream BLAKE3 portable C implementation and independently
reproduced by [`tools/semantic-identity/verify_vectors.py`](../../tools/semantic-identity/verify_vectors.py).
Compare both bytes and digests for every vector in a fresh process on each host.
See [Cross-platform golden vector corpus and review procedure](#cross-platform-golden-vector-corpus-and-review-procedure-caci-0111-v1)
for the complete Track 6 corpus, compatibility boundaries, and golden-update
review procedure. [Published v1 vectors](../../tests/semantic-identity/v1.json)
[Track 6 golden corpus directory](../../tests/semantic-identity/)

```sh
cargo test --locked -p flick-core --lib published_semantic_hash_vectors
python3 tools/semantic-identity/verify_vectors.py
```

## Typed addresses

The native Rust API distinguishes the logical name of a declaration (`DefId`),
the name of a nominal type (`TypeId`), a query, a fully specified action and
its results. `DefId::from_export` looks up the export's **defining** module
in the resolver's provenance map (`Compilation::module_provenance` /
`extract_provenance`). The entry supplies its locked logical package and
canonical module name and, for an instance, the applying package and stable
application name. Logical package origins are validated by
`is_valid_logical_package` and never admit filesystem paths, checkout roots,
relative path segments or `file:` URIs. The ID also includes the declaration's
name, namespace and form. A facade can re-export the same ID across packages.
Different sites and different applying packages generate distinct IDs. A named
source module retains its declared name, including a name such as
`Parent.HomExpression1`. For a materialized application the loader's name only
selects the template and stable site from the map. Renumbering it leaves the ID
unchanged. The producer conservatively omits anonymous or ambiguous applications
(`HomExpressionN` intermediates without an explicit named site, or sites whose
enclosing chain or template is anonymous) rather than hashing process-local
serials. A missing entry, mismatched source name or incomplete package/module
identity yields no ID and keeps the enclosing compiler result as the reuse
boundary. `TypeId` accepts a resolved ADT, opaque or abstract type, error or
service. A transparent alias refers to its underlying type. These logical names
are independent of their structural semantic hashes and executable layouts.
[Logical IDs](../../flick-core/src/ir/identity/logical.rs)
[Logical provenance](../../flick-core/src/ir/identity/provenance.rs)
[Logical identity tests](../../flick-core/src/ir/identity/logical_tests.rs)

### Nominal and module-application identity (Q3, v1)

Logical identities serialize with the D04 deterministic CBOR profile and derive
stable BLAKE3-256 digests and typed `address.rs` keys (`TypeHash`, `QueryKey`):

- `ModuleId`: `["flick:module-id:v1", 1, [package, name]]`
- `ModuleIdentity`: `["flick:module-identity:v1", 1, [0, [package, name]]]` for
  `Source`, or `[1, [template_package, template_name], [site_package, site_name]]`
  for `Application`
- `DefId`: `["flick:def-id:v1", 1, [origin, module, namespace_tag, name, decl_tag, application_or_null]]`,
  where `namespace_tag` is `0` (`Value`), `1` (`Type`) or `2` (`Constructor`),
  `decl_tag` is the fixed wire tag `0..=15` for `iface::Decl`, and
  `application_or_null` is `null` for source declarations or
  `[site_package, site_name]` for generative module applications
- `TypeId`: `["flick:type-id:v1", 1, <DefId payload>]`, validating
  `Namespace::Type` and a nominal `Decl` (`Adt`, `Opaque`, `Abstract`, `Error`
  or `Service`). `TypeId::type_hash` hashes the framed `TypeId` bytes under
  `TypeHash::from_payload` (`01 01 02 01`); `DefId::query_key` and
  `TypeId::query_key` hash `[query, payload]` under `QueryKey::from_payload`
  (`01 01 0c 01`).

#### Identity inputs by declaration and site form

| Declaration / site form | `DefId` | `TypeId` | Identity inputs | Excluded (invariant) inputs |
| --- | --- | --- | --- | --- |
| Nominal ADT (`type T = …`, `Decl::Adt`) | Yes | Yes | Defining logical package, defining module name, `Namespace::Type`, declaration name, `Decl::Adt`, `application = None` | Checkout root, file path, spans, traversal order, constructor layout |
| Opaque declaration (`opaque type alias T = …`, `Decl::Opaque`) | Yes | Yes | Defining logical package, defining module name, `Namespace::Type`, declaration name, `Decl::Opaque`, `application = None` | Underlying representation/layout (two opaque wrappers of `Int` keep distinct `TypeId`s), checkout path |
| Nominal error / service (`type error E`, `service S`, `Decl::Error` / `Decl::Service`) | Yes | Yes | Defining logical package, defining module name, `Namespace::Type`, declaration name, `Decl::Error` or `Decl::Service`, `application` (`None` in source module, `Some(site)` inside generative application) | Checkout path, member ordering, traversal order |
| Transparent alias (`type alias A = …`, `Decl::Alias`) | Yes | No (`None`) | Defining logical package, defining module name, `Namespace::Type`, alias name, `Decl::Alias`, `application` | Aliased target type (transparent aliases refer to their underlying type rather than introducing a nominal `TypeId`) |
| Values, constructors, classes, kinds, contracts (`Decl::Let`, `Constructor`, `Class`, `Kind`, `ModuleType`, `TypeLet`, …) | Yes | No (`None`) | Defining logical package, defining module name, `Namespace`, declaration name, `Decl`, `application` | Checkout path, source order, traversal order |
| Re-export through a facade (`import Defs exposing (T)` + `exposing (T)`) | Defining `DefId` | Defining `TypeId` | Same inputs as the **defining** declaration (`export.entity.module` selects the defining provenance entry) | Re-exporting facade's package name, facade module name, import aliases |
| Named generative module application (`module SiteA = Make(Arg)`) | Yes | Yes (for nominal/sealed types such as `Token` or `service Store`) | Template's logical package (`origin`), canonical template module name (`entity.module`), `Namespace`, declaration name, `Decl`, plus `application = Some(ModuleId { package: applying_package, name: site_module })` | Checkout root, file path, loader `expression_serial`, module traversal order; re-querying the same site reproduces identical `DefId`/`TypeId`/`TypeHash`/`QueryKey` |
| Annotated / sealed named application (`module Sealed : Sig = Make(Arg)`) | Yes | Yes (for sealed abstract/nominal types) | Resolves the underlying named template through `materialized_body` with `application = Some(ModuleId { package: applying_package, name: Sealed })` | Internal anonymous intermediate `HomExpressionN` (omitted from provenance map) |
| Anonymous / untracked application (`HomExpressionN` without explicit named site, or nested inside / templating from an anonymous intermediate) | Omitted (`None`) | Omitted (`None`) | None (conservatively withheld so process-local serials never enter persistent identities) | Process-local `expression_serial` |
| Named source file literally named `Parent.HomExpression1` | Yes | Yes (if nominal) | Treated as `ModuleIdentity::Source(ModuleId { package, name: "Parent.HomExpression1" })` because it has no `virtual_of` capture | Checkout path, traversal order |

#### Q3 v1 rename, move, package, and namespace policy

In v1 (RFC Q3), logical declaration identity is determined directly by the
resolved logical tuple above with no side-channel rename map or persistent
UUID table:

- **Renaming a declaration** in the same module changes its `DefId` and (if
  nominal) its `TypeId` and `TypeHash`.
- **Moving a declaration** to a different defining module changes its `DefId`
  and nominal `TypeId`.
- **Changing the defining or applying package origin** (for example publishing
  under a different package name or applying a functor from another package)
  changes `DefId` and nominal `TypeId`.
- **Changing namespace or declaration kind** (for example `Namespace::Type` vs
  `Namespace::Constructor`, or `Decl::Adt` vs `Decl::Opaque` vs `Decl::Alias`)
  changes `DefId` and whether a nominal `TypeId` exists.
- **Renaming or moving a generative application site** (`SiteA` to `SiteB`, or
  moving `module SiteA = Make(Arg)` to another module or package) changes
  `application` and produces a distinct abstract `TypeId`.
- **Re-exporting** a declaration or generative application member through a
  facade module (within the same package or across packages) **preserves** the
  exact defining `DefId` and `TypeId`.
- **Relocating a locked checkout** to another directory path or **varying
  module traversal / map insertion order** **preserves** byte-identical
  `DefId`, `TypeId`, canonical CBOR bytes, BLAKE3 digests, `TypeHash`, and
  `QueryKey`.

Any future rename-preserving continuity policy beyond Q3 v1 must introduce an
explicit provenance input and bump the domain or schema version rather than
silently changing v1 logical IDs.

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
[Address API](../../flick-core/src/canonical/address.rs)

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

## Canonical CBOR profile (D04, v1)

Semantic objects use a strict RFC 8949 §4.2.1 deterministic CBOR codec with no
external CBOR decoder quirks, bounded decoding before allocation, and
byte-for-byte round-trip invariance (`encode_canonical(&decode_canonical(bytes,
limits)?) == bytes`). Map insertion order and `TypeInterner` entry order do not
change emitted bytes or BLAKE3 digests. [Canonical CBOR codec](../../flick-core/src/canonical/cbor.rs)

### Major types and head encoding

| Major type | Kind | D04 v1 rule |
| --- | --- | --- |
| `0` | Unsigned integer | Shortest head only: `0..=23` inline, `24..=255` (`ai=24`), `256..=65535` (`ai=25`), `65536..=2^32-1` (`ai=26`), `2^32..=2^64-1` (`ai=27`). |
| `1` | Negative integer | Encodes `-1 - n` (`-1` through `-2^64`) using the same shortest-head thresholds on `n`. |
| `2` | Byte string | Definite shortest-head length followed by exact octets. |
| `3` | Text string | Definite shortest-head length followed by valid UTF-8 octets preserved verbatim (no implicit Unicode NFC/NFD normalization). |
| `4` | Array | Definite shortest-head item count followed by positional items. |
| `5` | Map | Definite shortest-head pair count; unique keys strictly sorted in ascending bytewise order of their canonical CBOR encodings (RFC 8949 §4.2.1). |
| `6` | Semantic tag | Forbidden (`CborError::UnsupportedItem`). Domain tags are explicit array head elements. |
| `7` | Simple / float | Only `false` (`0xf4`), `true` (`0xf5`), and `null` (`0xf6`) are allowed. Raw CBOR floats (`ai=25..=27`), `undefined` (`0xf7`), unassigned simples (`ai=0..=19, 24`), reserved `ai=28..=30`, and break (`0xff`) are rejected. |

### Numeric tags, floats, `BigInt`, and typed references

| Semantic value | Canonical CBOR form | Canonicalization and validation rules |
| --- | --- | --- |
| Fixed-width integers | `[0..=7, int]` in `body.rs` | Literal tags `0` (`Int`), `1` (`Int8`), `2` (`Int16`), `3` (`Int64`), `4` (`UInt8`), `5` (`UInt16`), `6` (`UInt32`), `7` (`UInt64`); integer encoded in major `0` or `1`. |
| `Float` (`f64`) | `[8, bstr(8)]` | Big-endian IEEE 754 binary64 bits. `+0.0` (`00..00`) and `-0.0` (`80..00`) remain distinct. Every `NaN` bit pattern canonicalizes to `0x7ff8_0000_0000_0000`; non-canonical `NaN` payloads are rejected by `decode_float64`. |
| `Float32` (`f32`) | `[9, bstr(4)]` | Big-endian IEEE 754 binary32 bits. `+0.0` (`00000000`) and `-0.0` (`80000000`) remain distinct. Every `NaN` bit pattern canonicalizes to `0x7fc0_0000`; non-canonical `NaN` payloads are rejected by `decode_float32`. |
| `String`, `Bool`, `Unit` | `[10, text]`, `[11, bool]`, `[12]` | Literal tags `10`, `11`, and `12` in `body.rs`. |
| `BigInt` | `[13, neg: bool, bstr]` | Minimal big-endian unsigned magnitude with no leading `0x00` bytes. Zero is always `[13, false, b""]` (`83 0d f4 40`). Negative zero (`[13, true, b""]`) and leading-zero magnitudes are rejected by `decode_bigint`. |
| Nested typed reference (wire) | `bstr(36)` | Full 36-byte address envelope `[protocol=1, algo=1, domain=1..=15, schema=1, digest_32]`, validated via `decode_semantic_ref` (`SemanticRef::from_wire`) and narrowed with `TryFrom<SemanticRef>`. |
| Nested typed reference (tuple) | `[domain_tag, schema, bstr(32)]` | Compact structured reference for schemas with an explicit reference slot, validated via `decode_semantic_ref_tuple` (`SemanticRef::from_parts`). |

### Framing and `DecodeLimits`

Every standalone semantic object is framed as the 3-element canonical CBOR array
`[domain, schema, payload]`, where `domain` is a non-empty UTF-8 string and
`schema` is a positive unsigned integer (`schema >= 1`). `encode_frame` rejects
empty domains and `schema == 0`. `decode_frame` validates the canonical CBOR,
the exact 3-element envelope, `domain == expected_domain`, and
`1 <= schema <= max_supported_schema` before admitting the payload.

`decode_canonical` enforces `DecodeLimits { max_bytes, max_depth, max_items }`
(`DecodeLimits::DEFAULT`: 16 MiB, depth 64, 1,000,000 items) before allocating
strings, vectors, or map nodes. Container length headers (arrays, maps, byte
strings, text strings) are checked against the remaining item or byte budget
before pre-allocation so adversarial headers such as `0x9b ff..ff` fail
immediately with `CborError::LimitExceeded`.

### Rejection matrix

| Wire condition | Example | Rejection before admission |
| --- | --- | --- |
| Non-minimal integer or length head | `18 05`, `19 00 18`, `98 01 00` | `CborError::NonCanonicalHead` |
| Indefinite length or break stop code | `9f ff`, `bf ff`, `7f ff`, `5f ff`, `ff` | `CborError::IndefiniteLength` |
| Reserved additional info (`28..=30`, or `31` on ints/tags) | `1c`, `1f`, `fc` | `CborError::InvalidAdditionalInfo` |
| Raw CBOR float, semantic tag, or disallowed simple | `f9 3c 00`, `fb ...`, `c2 41 01`, `f7` | `CborError::UnsupportedItem` |
| Invalid UTF-8 in text string | `62 ff fe`, `63 ed a0 80` | `CborError::InvalidUtf8` |
| Duplicate map key (builder or wire) | `a2 00 01 00 02` | `CborError::DuplicateKey` |
| Out-of-order map keys | `a2 62 61 61 01 61 7a 02` | `CborError::UnsortedMapKey` |
| Truncated input | `44 01 02`, `82 01` | `CborError::UnexpectedEof` |
| Trailing bytes or concatenated frames | `00 00`, `<frame><frame>` | `CborError::TrailingBytes` |
| Exceeds `max_bytes`, `max_depth`, or `max_items` | `9b ff..ff`, `bb ff..ff`, `5b ff..ff` | `CborError::LimitExceeded` |
| Non-canonical `NaN`, `BigInt`, or invalid reference envelope | `83 0d f5 40`, wrong length/protocol/domain | `CborError::InvalidSemanticValue` / `CborError::InvalidReference` |
| Wrong frame shape | `[domain, schema]` or non-array root | `FrameError::InvalidStructure` |
| Wrong frame domain | `"flick:body:v2"` for `"flick:body:v1"` | `FrameError::UnknownDomain` |
| `schema == 0` or `schema > max_supported_schema` | `["flick:fact:v1", 2, ...]` with max `1` | `FrameError::UnknownSchema` |

### Pinned D04 vectors

Positive and negative wire vectors live in
[`cbor-d04-v1.json`](../../tests/semantic-identity/cbor-d04-v1.json) and were
derived independently from RFC 8949 §4.2.1 with BLAKE3-256 digests cross-checked
against the `v1.json` C-reference digests. [Executable codec tests](../../flick-core/src/ir/identity/cbor_tests.rs)

| Vector | Canonical CBOR (hex) | BLAKE3-256 |
| --- | --- | --- |
| `u64::MAX` | `1bffffffffffffffff` | `d4497f705e0f66684f1ab9c851cc480967085304cd4d6673b894c4d9c7560d37` |
| `i64::MIN` | `3b7fffffffffffffff` | `7c082d75d68bececfcab8067b1c0d3e701064bddb3bef5b830fa1e69663f4012` |
| `BigInt(0)` | `830df440` | `e7d4e9a14312b879864306965102303c93d10fde6e6154c3122bbd4f6dde2da6` |
| `BigInt(+2^128)` | `830df4510100000000000000000000000000000000` | `64aad47b0b550e80f143d64ea08396289e8e88fc7a9d73002b7904d78915b633` |
| `BigInt(-2^128)` | `830df5510100000000000000000000000000000000` | `2b85c2080fe8ebae12080fdc7103f2a8c473cf12fa145715174c7dd29105d39e` |
| `f64(+0.0)` | `8208480000000000000000` | `b942dad02bb04edd46ac87610c56414ee2e4be8e88376dab6358fd0ebbeddece` |
| `f64(-0.0)` | `8208488000000000000000` | `dfc796a23a2d3530cf7d9065be608fd42d27d5adac3247d7ba49cc9afab78288` |
| `f64(NaN)` | `8208487ff8000000000000` | `52ebcb117f7da940b425ab8851fae4a9c71cec034e80a2a8f90b5585b62aaf9f` |
| `f32(+0.0)` | `82094400000000` | `bdd20d1024d2ad57e5ce6e5ca7f910163d31872156056f2cb322209a448e5742` |
| `f32(-0.0)` | `82094480000000` | `e469a44797173b2087f823ad469f2e8686f989b050ae07cc2b033ed2b0d00e17` |
| `f32(NaN)` | `8209447fc00000` | `1f75353c755ce822476e37c5f0bfd2ac9a489390cccb34137e738a6ce5897eaf` |
| `TypeHash` 36-byte wire ref | `582401010201686cd24d4e9f438725b68a4d7820f569de1eea0751881b2edfcfe798402f440c` | `b445da357265ec14e81ca57bda12434a525fba998f514ad1e4423592e4e758f9` |
| RFC 8949 §4.2.1 map order | `a80a011864022003617a046261610581186406812007f408` | `b8c47631e8df38f498a2d5301712d3e048cd4edaaf237a9ce7e28b2a34944efe` |

### Unknown-schema rejection and migration adapter

A consumer supporting only `schema = 1` passes `max_supported_schema = 1` to
`decode_frame`. Any future `schema = 2` frame fails with
`FrameError::UnknownSchema` before admission rather than silently ignoring extra
fields. When a reader introduces `schema = 2` within the same domain, it raises
`max_supported_schema` to `2` and maps `schema = 1` payloads explicitly:

```rust
let frame = decode_frame(bytes, "flick:fact:v1", 2, DecodeLimits::DEFAULT)?;
let items = frame.payload.as_array().ok_or(FrameError::InvalidStructure)?;
let record = match frame.schema {
    1 => {
        let [name, score] = items else { return Err(FrameError::InvalidStructure); };
        FactRecordV2 { name: text(name)?, score: uint(score)?, tier: "legacy".into() }
    }
    2 => {
        let [name, score, tier] = items else { return Err(FrameError::InvalidStructure); };
        FactRecordV2 { name: text(name)?, score: uint(score)?, tier: text(tier)? }
    }
    found => return Err(FrameError::UnknownSchema {
        domain: frame.domain,
        found: u64::from(found),
        max_supported: 2,
    }),
};
```

An incompatible change that alters the identity domain itself bumps the domain
string (for example `"flick:fact:v2"`), which older readers reject with
`FrameError::UnknownDomain`.

## Local binder canonicalization (D05, v1)

Every local binder is encoded by its lexical De Bruijn index (`0` = innermost)
in a dedicated index space, preserving exact v1 wire compatibility for
[`v1.json`](../../tests/semantic-identity/v1.json) (`ExprKind` tags `0..=19`,
`Lit` tags `0..=12`, `IrType` tags `0..=5`, `Pat` tags `0..=5`, `Stmt` tags
`0..=3`) while adding full IR coverage under new tags. The binder convention
matches the core calculus mechanization in
[`formal/Formal/SyntaxTm.lean`](../../formal/Formal/SyntaxTm.lean), which owns
the modeled De Bruijn binder equivalence obligation (note that a model proof
covers the modeled core fragment and is not a proof of the Rust encoder or
runtimes). Paired alpha-equivalence, capture-avoidance, evaluation-order,
boundary, and export-separation checks live in
[`body_tests.rs`](../../flick-core/src/ir/identity/body_tests.rs).

### Lexical De Bruijn index spaces

| Index space | Introduced by | Referenced by |
| --- | --- | --- |
| `locals` | `Pat::Bind`, canonicalized `Pat::Or` slots, `Stmt::Var`, `Stmt::Fun` (`name`: before `value` when `rec = true`, after `value` when `rec = false`), `Param`, `Arm`, `ExprKind::Each` | `ExprKind::Local`, `ExprKind::Var`, `Stmt::Assign`, `ExprKind::Within` (owner local), `Dict::Field`, `Dict::Opened`, `binder_types` |
| `type_vars` | Top-level `ItemKind::Value.type_params`, `Stmt::Fun.type_params`, `IrType::Forall.vars` | `IrType::Var` (tag `1`), open `IrType::Record` tail (tag `6`), `StorageOp::RegionParam` link |
| `givens` | `ExprKind::Abstract`, `Stmt::Fun.dicts` | `Dict::Given` |
| `loop_labels` | `ExprKind::ControlLoop` (across both `condition` and `body`) | `ExprKind::LoopExit` |
| `regions` | `StorageOp::Region`, `StorageOp::RegionParam`, `StorageOp::Borrow` (scoped to callback operand `1` only) | `StorageOwner::Local`, `IrType::Var` when bound more recently in `regions` than `type_vars` (tag `8`) |
| `existentials` | `IrType::Exists` (scoped to `body`, not `contract`) | `IrType::Named` with `$exists:<binder>[.<suffix>]` module (tag `11`) |

An unbound reference in any index space, a `Dict::Error` node, or an origin
missing from the caller's module-origin map returns `None` so malformed or
unresolved IR is never admitted as a `BodyHash`.

### `Pat::Or` canonicalization

Before encoding `Pat::Or(alts)`, the encoder verifies that:

1. `alts` is non-empty;
2. every non-or branch is linear (no duplicate binder within a single branch);
3. every alternative binds the exact same set of logical binder names.

The first alternative's left-to-right binder order defines the canonical slots
`0..k`. Each alternative is encoded with every `Pat::Bind` replaced by
`Pat::BindSlot` (`[8, slot]`), so alpha-renaming across alternatives yields
identical bytes while permuting which value enters which slot in a later
alternative yields distinct bytes. After all alternatives are encoded, the
top-level `Pat::Or` pushes the `k` canonical binders onto `locals` once in slot
order (`0..k`) and emits `[7, k, [alt...]]`.

### Additive v1 body tags

Existing tags (`ExprKind` `0..=19`, `Lit` `0..=12`, `IrType` `0..=5`, `Pat`
`0..=5`, `Stmt` `0..=3`) are unchanged. The following additive tags extend v1
bodies without altering existing payloads:

| Construct | Tag | Canonical CBOR shape | Notes |
| --- | --- | --- | --- |
| `Lit::BigInt` | `13` | `[13, neg, minimal_be_magnitude]` | Canonical D04 `BigInt` (`cbor.rs`) |
| `IrType::Record` (open) | `6` | `[6, [[label, ty]...], tail_type_var_idx]` | Closed records stay on tag `5` |
| `IrType::Forall` | `7` | `[7, var_count, [constraint...], body_ty]` | Pushes `vars` onto `type_vars` for constraints and body |
| `IrType::Var` (storage region) | `8` | `[8, region_idx]` | Lexical storage-region variable from `regions` |
| `IrType::Named` (`$storage`) | `9` | `[9, name, [arg_ty...]]` | Built-in storage layout wrapper (`Local`, `Confined`, `Exclusive`, `Shared`, slot modes, `Publication`) |
| `IrType::Exists` | `10` | `[10, contract_ty, body_ty]` | Pushes `binder` onto `existentials` for `body_ty` |
| `IrType::Named` (`$exists:*`) | `11` | `[11, existential_idx, suffix, name, [arg_ty...]]` | Existential witness projection |
| `Pat::Con` | `6` | `[6, ctor_ref, [subpat...]]` | Subpatterns bind left-to-right (including GADT dict binders) |
| `Pat::Or` | `7` | `[7, binder_count, [alt...]]` | Alternatives use `Pat::BindSlot` (`[8, slot]`) |
| `Pat::BindSlot` | `8` | `[8, slot]` | Canonical binder slot inside a `Pat::Or` alternative |
| `Stmt::Fun` | `4` | `[4, rec, tp_count, dict_count, constraints, opt_ty, value]` | Binds `name` before `value` if `rec`, after `value` otherwise |
| `ExprKind::Method` | `20` | `[20, dict, name, [type_arg...]]` | `Dict` tags `0..=8`; `Dict::Value` adds a runtime reference |
| `ExprKind::Con` | `21` | `[21, ctor_ref]` | `[origin, module, ty, name]`, arity, rep, dicts, fields, type args |
| `ExprKind::Perform` | `22` | `[22, service_symbol, op, [stage...]]` | Service key split via `rsplit_once('.')` and origin-resolved |
| `ExprKind::ServiceTag` | `23` | `[23, service_symbol]` | Origin-resolved service identity |
| `ExprKind::Label` | `24` | `[24, label]` | Known record label literal |
| `ExprKind::Each` | `25` | `[25, opt_stop, source, pat, bindings, body]` | `stop` and `source` precede `pat` binders |
| `ExprKind::Loop` | `26` | `[26, condition, body]` | Sequential loop |
| `ExprKind::ControlLoop` | `27` | `[27, opt_condition, body, iterable]` | Pushes `id` onto `loop_labels` across `condition` and `body` |
| `ExprKind::LoopExit` | `28` | `[28, loop_label_idx, opt_value]` | `null` = `continue`, `Some(v)` = `break v` |
| `ExprKind::Dicts` | `29` | `[29, inner, [dict...]]` | Dictionary application |
| `ExprKind::Abstract` | `30` | `[30, dict_count, inner]` | Pushes dictionary binders onto `givens` |
| `ExprKind::Dictionary` | `31` | `[31, [[label, expr]...]]` | Explicit class dictionary in evaluation order |
| `ExprKind::Update` | `32` | `[32, base, [[label, expr]...]]` | Base then field updates in evaluation order |
| `ExprKind::RecordOverlay` | `33` | `[33, left, right]` | Left evaluated before right |
| `ExprKind::Field` (specialized) | `34` | `[34, receiver, label, slot]` | Portable `slot: None` stays on tag `17` |
| `ExprKind::Unwrap` | `35` | `[35, inner]` | Option `?` unwrap |
| `ExprKind::Neg` | `36` | `[36, num_name, inner]` | Typed numeric negation |
| `ExprKind::Within` | `37` | `[37, owner_local_idx, inner]` | References owner local in `locals` |
| `ExprKind::ReadOwnerEvidence` | `38` | `[38]` | Contextual lexical owner evidence read |
| `ExprKind::WithOwnerEvidence` | `39` | `[39, owner, invocation]` | Brackets immediate non-pure call or await |
| `ExprKind::Handle` | `40` | `[40, [handled...], body, opt_ret, [error_arm...]]` | Operation arm functions canonicalize params, dicts and `resume` |
| `ExprKind::Lift` | `41` | `[41, inner, lift]` | Stage/effect lift (`Stage = 0`, `Eff = 1`) |
| `ExprKind::Storage` | `42` | `[42, storage_op, [operand...]]` | `StorageOp` tags `0..=14`; `Region`/`RegionParam`/`Borrow` bind in `regions` |

Observable evaluation order and runtime boundaries remain intact: strict
operand order, `App.arg_first`, statement order, record field order, `Task` /
`lazy` / `~` suspension boundaries, `Handle` boundaries, mutable storage
operations, owner evidence, and free/global references all contribute to the
canonical encoding. Exported declaration identities (`DefId`) remain separate
from `BodyHash`, so two exports with distinct `DefId`s and alpha-equivalent
bodies keep distinct exported names and `CodeHash`es while sharing one
`BodyHash`.

## Separate source metadata and text observations

Source spans, `///` documentation comments, expansion origins, and filesystem
paths are stored separately from semantic identities. None of these fields
enter `BodyHash`, `InterfaceHash`, or `CodeHash`. Formatting edits and leading
comments update `SourceMetadata` and path-bearing debug artifacts while keeping
semantic objects reusable. [Source metadata](../../flick-core/src/ir/identity/metadata.rs)
[Metadata tests](../../flick-core/src/ir/identity/metadata_tests.rs)

### `SourceMetadataKey` and checkout-independent paths

Every `SourceMetadata` object is keyed by `SourceMetadataKey(relative_path,
source_hash)` rather than a process-local `FileId` or an absolute checkout
directory. Both `SourceMetadataKey` and `SourceLocation` validate
`relative_path` as a non-empty, forward-slash-separated logical relative path
and reject leading or trailing slashes, empty segments, `.`, `..`, backslashes,
NUL bytes, and Windows drive prefixes. `SourceMetadataKey::from_checkout_path`
strips the caller's checkout root and hashes the exact source bytes with
`SourceHash`. `SourceMetadataKey::query_key` derives the canonical `QueryKey`
for retrieving metadata by `(relative_path, SourceHash)`.

### Canonical `SourceMetadata` schema (`"flick:source-metadata:v1"`, schema `1`)

`SourceMetadata` is framed under the D04 canonical CBOR profile as
`["flick:source-metadata:v1", 1, payload]`:

```text
payload = [
  key,               // [relative_path: text, source_hash: bstr(36) (domain 1)]
  decl_spans,        // [[def_id, source_location], ...] sorted by DefId
  node_spans,        // [[node_path, source_location], ...] sorted by NodePath
  docs,              // [[def_id, text], ...] sorted by DefId
  expansions,        // [expansion_provenance, ...] sorted by ExpansionProvenance
  text_observations, // [text_observation, ...] sorted by TextObservation
]

def_id = [origin, module, namespace_tag(0..=2), name, decl_tag(0..=15), null | [pkg, site]]
node_path = [owner: def_id, steps: [u32, ...]]  // child indices along Expr::each_child
source_location = [relative_path, start_u32, end_u32, null | [line_u32, utf16_col_u32]]
expansion_provenance = [plugin_id, [gen_start, gen_end], origin: source_location, [kind_tag, ...]]
text_observation = [plugin_id, target, [kind_tag, ...], null | source_hash(36), null | text]
```

`encode_canonical` validates every entry and sorts/deduplicates `expansions`
and `text_observations` so insertion order never alters the emitted bytes or
`ArtifactHash`. `decode_canonical` enforces `DecodeLimits`, validates nested
36-byte `SourceHash` envelopes (rejecting foreign address domains), and rejects
unsorted or duplicate entries with `MetadataError::NonCanonicalOrder`,
preserving byte-for-byte round-trip invariance.

Because `NodePath` addresses expressions by `(DefId, child_indices)` along
`Expr::each_child` rather than by byte spans or local binder names, a cached IR
item whose `BodyHash` still matches after a formatting edit can re-attach fresh
locations via `SourceMetadata::rehydrate_item_spans` so diagnostics and
generated source maps point at the exact shifted tokens.

### Checkout-root remapping

Relocated checkouts of identical sources produce identical `BodyHash`,
`InterfaceHash`, `CodeHash`, `SourceMetadataKey`, and canonical
`SourceMetadata` bytes with zero checkout-root strings embedded on the wire.
`SourceMetadata::remap_checkout_root(&self, new_root: &Path)` materializes
`RemappedDebugLocations` under `new_root` for declarations, executable nodes,
expansion origins (`resolve_generated_offset`), human-readable diagnostic
labels, and relative version-3 source-map paths (`source_map_path(map_dir)`).
Debug and source-map actions key on both semantic inputs and
`SourceMetadataKey` via `debug_output_action_key`.

### Text-observing extension input contract

| Input channel (`TextInputKind`) | Wire tag | Observed source data |
| --- | --- | --- |
| `RawNames` | `0` | Written source names before alpha-canonicalization |
| `Comments` | `1` | `///` doc comments or raw source comments |
| `SourceBytes` | `2` | Exact source file or block bytes (bound via `SourceHash`) |

- Semantic-only queries (`semantic_query_key`) and semantic-only expansions
  (`expansion_action_key` with empty `observations`) depend solely on semantic
  references and reject `SourceHash` (`MetadataError::NonSemanticInput`).
- Any extension or plugin that reads raw written names, comments, or verbatim
  source bytes must record explicit `TextObservation` entries (and matching
  `observed_text_kinds` on `ExpansionProvenance`). `expansion_action_key`
  hashes the canonically sorted observations into the extension's `ActionKey`.
- Absent (`None`, CBOR `null`) and present-but-empty (`Some("")`, CBOR `""`)
  observed text are distinct inputs so adding or removing an empty comment
  never aliases a cached expansion.

```sh
cargo test --locked -p flick-core --lib ir::identity::
cargo test --locked -p flick-core --doc ir::identity
```

## Canonical type schemes, rows and qualifiers (v1)

Closed checker types, quantified schemes, rows, qualifiers, constraints, and
checked declaration contracts serialize under the D04 deterministic CBOR profile
and hash into typed [`TypeHash`](../../flick-core/src/canonical/address.rs)
and `InterfaceHash` addresses. This captures checker-only facts that
executable `IrType` lowering erases (service, error, capture and region rows,
`Effects.direct`, `Effects.provides`, `Ownership`, static constraints such as
`TypeEq`, hidden storage `@stores`, variance, and `@native` conditions).
[Type encoder](../../flick-core/src/ir/identity/types.rs)
[Type tests](../../flick-core/src/ir/identity/types_tests.rs)
[Erasure fixture](../../flick-core/src/ir/identity/types_tests/erasure.rs)

### Framing and domain separation

| Object | Framed D04 CBOR | Typed address |
| --- | --- | --- |
| Closed `Type` or scheme (`CanonicalType`) | `["flick:type:v1", 1, type_node]` | `TypeHash::from_payload(bytes)` (domain-separated from nominal `TypeId`, which frames `"flick:type-id:v1"`) |
| Scheme contract (`CanonicalType::to_interface`) | `["flick:interface:v1", 1, [0, type_node]]` | `InterfaceHash::from_payload(bytes)` |
| `TypeDef` contract (`canonical_type_def`) | `["flick:interface:v1", 1, [1, type_def_node]]` | `InterfaceHash::from_payload(bytes)` |
| `Export` contract (`canonical_export`) | `["flick:interface:v1", 1, [2, export_node]]` | `InterfaceHash::from_payload(bytes)` |
| `Instance` contract (`canonical_instance`) | `["flick:interface:v1", 1, [3, instance_node]]` | `InterfaceHash::from_payload(bytes)` |
| `ModuleSignature` contract (`canonical_module_signature`) | `["flick:interface:v1", 1, [4, sig_node]]` | `InterfaceHash::from_payload(bytes)` |

Module references (`module_ref`) encode bare module names as `[0, module]`,
provenance-resolved `ModuleIdentity` entries as `[1, identity_cbor]`
(preserving generative application identity across `HomExpressionN`
renumbering), bound/free `$exists:` witnesses as `[2, idx, suffix]` /
`[3, root, suffix]`, bound/free `$module:` binders as `[4, idx, suffix]` /
`[5, root, suffix]`, and compiler-internal `$`-prefixed namespaces such as
`$storage` and `$proof` as `[6, module]`.

### De Bruijn binder canonicalization and wire tags

Quantified variables use lexical De Bruijn indices (`0` = innermost) in
dedicated binder stacks so alpha-renaming yields byte-identical CBOR:

| Binder space | Introduced by | Encoded metadata |
| --- | --- | --- |
| `type_vars` | `Type::Forall.vars`, `Form::{Alias,Service,Class}.params`, `TypeDef.waits` (`$0..$n`), `Instance.vars`, `ModuleRequirement::{Type,Nominal}` params; `Term::Ty` holes | Each `Binder` encodes `[kind_node, ownership_tag]` (`0` = `Unrestricted`, `1` = `Affine`, `2` = `Linear`); `C$Dict` companions track their class binder `C` |
| `bound_kind_vars` / implicit `Kind::Var` | `Form::Kind.params` (explicit De Bruijn, tag `19`) and implicitly quantified `Kind::Var` (first-appearance index, tag `20`) | Strict-positivity booleans recorded on `Form::Kind` |
| `existentials` | `Type::Exists.binder` (scopes `body`, not `contract`) | Referenced by `$exists:<binder>[.<suffix>]` in `Type::Con`, `Kind::Named`, and non-field `Elem::Named` |
| `module_binders` | `ModuleSignature::Parameterized.binder` (scopes `result`, not `parameter`) and non-empty `ModuleRequirement::Module.binder` | Referenced by `$module:<binder>[.<suffix>]` |

Top-level `Type` node tags are fixed positional arrays: `0` (`Con`), `1..=5`
(`Var`: bound, bound `$Dict`, `Term::Ty` hole, hole `$Dict`, free), `6`
(`Symbol`), `7` (`Index`), `8` (`App`), `9` (`Fun`), `10` (`Tuple`), `11`
(`Record`), `12` (`Row`), `13` (`Union`), `14` (`Without`), `15` (`Captured`),
`16` (`Bounded`), `17` (`Forall`), and `18` (`Exists`). `Effects` encodes as
`[services, errors, sync, direct, provides_or_null]`, preserving calling
convention (`direct`) and `Layer.run` provider rows (`provides`) even though
Rust `Effects::eq` omits them. `Kind` uses tags `0..=20`, `Atom` tags `0..=2`,
`Elem` tags `0..=7`, and `Form` tags `0..=10` (with `TypeDef` recording
`[kind, form, variance, native_or_null, waits, ownership]`, normalizing empty
`Form::Class.param_ownership` to `Unrestricted` per parameter).

### UTF-16 field ordering and unordered normalization

- **Record fields (`Type::Record`):** Nested `Type::Row` tails flatten into one
  field list and optional tail. Field labels are sorted strictly by ECMAScript
  UTF-16 code units via `flick_ir::cmp_utf16` (matching `Record.labels`), so
  numeric-looking labels sort lexicographically (`"02" < "10" < "2"`) and
  supplementary scalars precede high BMP scalars (`U+10000 < U+E000`). Record
  field labels are never interpreted as `$exists:` or module paths.
- **Unordered rows, `Without.gone`, and `Union`:** Service, error, capture,
  `Live`, and `Provided` entries are sorted canonically **after** De Bruijn
  indexing (tie-breaking parameterized services by canonical value CBOR) and
  deduplicated. Nested `Type::Without` nodes flatten and sort/deduplicate
  `gone`. Commutative, associative, idempotent `Type::Union` nodes flatten,
  drop empty-row identities, and sort members after De Bruijn indexing while
  retaining open row tail indices.
- **Order-preserving constructs:** Function parameter order, `Type::App`
  argument order, `Type::Tuple` order, evaluation stages (`Pure` / `Sync` /
  `Runtime`), higher-rank `Forall` scopes and binder order, `Exists` contracts,
  class constraint order, functional dependencies, `TypeEq` witness argument
  order, GADT indices, `Type::Index`/`Term` structures, and `TypeDef`/`Form`
  member lists remain strictly ordered.

### Excluded presentation fields and non-shareable policy

Presentation-only and checker-local bookkeeping fields are excluded so
formatting, spans, diagnostic hints, and process-local scope counters never
affect `TypeHash` or `InterfaceHash`: `Effects.written`, `Row.written`,
`Captured.elided`, `Type::Exists.scope`, `Body.at`, `Body.branches`,
`Export.at`, `Export.via`, and `Instance.name`.

Unresolved or checker-local nodes are **never** hashed and always return
`Err(NonCanonical)`:

| Encountered construct | Error variant |
| --- | --- |
| `Type::Meta`, `Kind::Meta`, `Atom::Meta`, or unresolved `Term::Op` subtraction (`"?n"`) | `NonCanonical::UnresolvedMeta` |
| `Type::Skolem` or `Atom::Skolem` | `NonCanonical::Skolem` |
| `Type::Error` | `NonCanonical::Error` |
| `Dict::Error` (top-level or nested) | `NonCanonical::ErrorDict` |
| Unbound dictionary (`Given`) or local (`Field` / `Opened`) binder | `NonCanonical::UnboundBinder(name)` |
| Module absent from a supplied provenance map (`*_with_provenance`) | `NonCanonical::MissingProvenance(module)` |

## Dictionary evidence and concrete instance identities (v1)

Selected class dictionaries are encoded under the D04 canonical CBOR profile
independently of `TypeInterner` allocation order, binder spelling, and checkout
paths. Three identity levels are separated explicitly in both Rust types and
wire schemas so consumers observe only the granularity they depend on.
[Evidence encoder](../../flick-core/src/ir/identity/evidence.rs)
[Evidence tests](../../flick-core/src/ir/identity/evidence_tests.rs)

### Three identity levels

1. **Dynamic dictionary parameter (`DynamicDictRef`):** Runtime-supplied
   `Dict::Given`, `Dict::Field`, and `Dict::Opened` references encoded by
   lexical De Bruijn index (`0` = innermost) in `givens` or `locals`. Dynamic
   parameters remain strictly distinct from statically resolved dictionaries
   even when both satisfy the same constraint shape.
2. **Declaration / lookup evidence (`"flick:evidence:v1"`, schema `1` ->
   `EvidenceHash`, wire header `01 01 07 01`):** Encodes the selected instance
   `InstanceId` or value `DefId`, positional constraint type arguments and
   instance substitutions, explicit type-relation witnesses (`TypeEq`,
   functional dependencies, compiler relations), and nested evidence trees.
   Method implementation bodies are excluded so editing an instance body while
   preserving its declaration keeps `EvidenceHash` stable.
3. **Concrete implementation fingerprint (`"flick:instance:v1"`, schema `1` ->
   `InstanceHash`, wire header `01 01 06 01`):** Encodes the instance or
   explicit dictionary's logical identity, context parameter arity, applied
   nested `EvidenceRef` dependencies, canonical superclass evidence, and
   canonical method `BodyHash`es (36-byte `SemanticRef` envelopes). Two
   explicit dictionaries for the same constraint and type arguments with
   distinct method implementations always produce distinct `InstanceHash`es,
   and editing a nested instance's implementation propagates to its parent.

`body.rs` shares the canonical dictionary encoder (`encode_dict_for_body`) for
`ExprKind::Method` and `ExprKind::Dicts`, preserving `tests/semantic-identity/v1.json`
byte-for-byte while normalizing `Dict::Primitive.labels` in ECMAScript UTF-16
order and rejecting `Dict::Error`.

### `"flick:evidence:v1"` canonical CBOR schema

Framed as `["flick:evidence:v1", 1, node]` with `EvidenceHash::from_payload(bytes)`:

| Tag | Variant | Canonical CBOR shape | Mode / Normalization |
| --- | --- | --- | --- |
| `0` | `Instance` | `[0, [module_identity, name], class_def_id_or_null, [type_arg...], [subst...], [witness...], [nested_node...]]` | `Static` if all nested nodes are `Static`, else `Parameterized`; positional args/substitutions |
| `1` | `Given` | `[1, given_idx]` | `Dynamic` (De Bruijn index in `givens`, `0` = innermost) |
| `2` | `Value` | `[2, def_id, [type_arg...], [witness...]]` | `Static` (`DefId` resolved from logical provenance) |
| `3` | `Opened` | `[3, local_idx, field]` | `Dynamic` (De Bruijn index in `locals`, non-empty `field`) |
| `4` | `Field` | `[4, local_idx]` | `Dynamic` (De Bruijn index in `locals`, GADT constructor dict) |
| `5` | `Super` | `[5, inner_node, class]` | `Static` if inner is `Static`, else `Parameterized` |
| `6` | `Structural` | `[6, class, [field_node...]]` | Positional tuple / pre-ordered IR structural evidence |
| `7` | `Primitive` | `[7, constraint, [label...]]` | `Static`; `labels` unique and sorted by `flick_ir::cmp_utf16` |
| `8` | `Site` | `[8, place, definition]` | `Static`; runtime `CallSite` evidence |
| `9` | `StructuralRecord` | `[9, class, [[label, field_node]...]]` | Labeled record evidence; unique labels sorted strictly by `flick_ir::cmp_utf16` |

Explicit type-relation witnesses (`CanonicalWitness`):
- `TypeEq`: `[0, lhs_type, rhs_type]` (argument order preserved)
- `Fundep`: `[1, class_def_id, [determining...], [determined...]]`
- `Relation`: `[2, constraint_type, [utf16_sorted_unique_labels...]]`

`Dict::Error` has no wire tag and always returns `Err(NonCanonical::ErrorDict)`.
Decoders reject unsorted or duplicate `Primitive.labels`, `Relation.labels`, and
`StructuralRecord.fields` before admission.

### `"flick:instance:v1"` canonical CBOR schema

Framed as `["flick:instance:v1", 1, payload]` with `InstanceHash::from_payload(bytes)`:

```text
payload = [
  identity,        // [0, [module_identity, name], class_def_id, [type_arg...]] (Declared)
                   // | [1, def_id_or_null, class_def_id_or_null, [type_arg...]] (ExplicitDictionary)
  context_arity,   // u64: number of enclosing dictionary parameters (binder names excluded)
  applied_args,    // [evidence_ref, ...]: positional nested evidence dependencies
  supers,          // [[slot, evidence_ref], ...]: unique, strictly sorted by cmp_utf16
  methods,         // [[method_name, body_hash_wire_36], ...]: unique, strictly sorted by cmp_utf16
  defaults,        // [[method_name, own_dicts_u64, [evidence_ref, ...]], ...]: sorted by cmp_utf16
  derived_fields,  // [evidence_ref, ...]: positional derived field evidence
  enumerates,      // null | def_id_cbor
]

evidence_ref =
  [0, [0, given_idx] | [1, field_idx] | [2, local_idx, field]] // DynamicDictRef (Level 1)
  | [1, bstr(36)] // EvidenceHash wire envelope (domain 7, Level 2)
  | [2, bstr(36)] // InstanceHash wire envelope (domain 6, Level 3)
  | [3, bstr(36)] // BodyHash wire envelope (domain 4, computed slot body)
```

`InstanceInfo.span` and context binder spellings are excluded. Every 36-byte
`SemanticRef` envelope is domain-checked on decode (`BodyHash` = `01 01 04 01`,
`InstanceHash` = `01 01 06 01`, `EvidenceHash` = `01 01 07 01`), and unsorted or
duplicate `supers`, `methods`, or `defaults` are rejected.

### Published evidence-tree and instance vectors

Each vector was framed independently from the schema above and verified with an
independent BLAKE3-256 implementation cross-checked against `v1.json`.
[Executable vector test](../../flick-core/src/ir/identity/evidence_tests/dynamic_and_vectors.rs)

| Vector | Domain | Canonical CBOR (hex) | Typed digest (BLAKE3-256) |
| --- | --- | --- | --- |
| Static `Prelude.Eq Int` | `evidence:v1` | `8371666c69636b3a65766964656e63653a76310187008282008263737464675072656c75646566457120496e74f680808080` | `7b1d3bad2c4e2ce3d3e64a40e5567d8b0fed22678e94cb405521d0d8d904b1bc` |
| Dynamic `Given(0)` | `evidence:v1` | `8371666c69636b3a65766964656e63653a763101820100` | `a30bb35ecd36801a969f94ccdb38f9d04c1c49edb34ebd219860b5dd4948ccf2` |
| Nested `List.Eq (List a)` with `Prelude.Eq Int` | `evidence:v1` | `8371666c69636b3a65766964656e63653a76310187008282008263737464644c6973746b457120284c697374206129f68080808187008282008263737464675072656c75646566457120496e74f680808080` | `4e5d5b8cc4324897384d713dbe226e504e4c8cd111370b65da5183e921e57f3a` |
| Nested change: `List.Eq (List a)` with `App.Custom.eq_int_alt` | `evidence:v1` | `8371666c69636b3a65766964656e63653a76310187008282008263737464644c6973746b457120284c697374206129f68080808184028671776f726b73706163653a766563746f72736a4170702e437573746f6d006a65715f696e745f616c7400f68080` | `b31e59b29f1bf01624d51f92762a3adbdf59dd45a3a4b09bbe24b72f876f24ed` |
| Explicit `Tag.Dict Int` (`tag = 7`) | `instance:v1` | `8371666c69636b3a696e7374616e63653a763101888401f68671776f726b73706163653a766563746f72736a4170702e437573746f6d01635461670ef6818300820182008263737464675072656c75646563496e74008080818263746167582401010401f4881b98a03efa6e0d424f1df79ed185aa4a303dab3de7d7031a10e92fadadfe8080f6` | `3af4feb8b25f8c4d80a9fae5c196575a36c6c9d29fb3347ff63ec8a59fd86261` |
| Explicit `Tag.Dict Int` (`tag = 8`) | `instance:v1` | `8371666c69636b3a696e7374616e63653a763101888401f68671776f726b73706163653a766563746f72736a4170702e437573746f6d01635461670ef6818300820182008263737464675072656c75646563496e74008080818263746167582401010401a2faa2a81eebe6bce6cfa94830322c77445ccc024ad3d585032abd03e9e3b2648080f6` | `66ba6d02f80a1a875cc6357ac90b72e1a1b46bbbc16d05503b5a00afa90e64dd` |

### Consumer fingerprint contract

| Compiler consumer | Required identity level | Why |
| --- | --- | --- |
| Type checking & instance resolution (`resolve_instance`, coherence, fundep improvement) | Declaration / lookup (`EvidenceHash` + `InterfaceHash`) | Editing an instance method body without changing its head, context, or candidate scope does not alter instance selection or type checking. |
| Symbolic dictionary-passing codegen & separate linking (no method inlining) | Declaration / lookup (`EvidenceHash`) + dynamic parameter (`DynamicDictRef`) | Callers reference dictionary tables symbolically by `DefId` / `InstanceId` or forward runtime dictionary parameters without observing method bodies. |
| Monomorphic specialization with runtime dictionary parameters (`DictionaryMode::Runtime`) | Dynamic parameter (`DynamicDictRef` / `DictionaryEvidence::Runtime`) | Preserves dynamic dictionary passing for `Given`, `Field`, and `Opened` evidence; must never share a specialized copy with a static dictionary. |
| Devirtualization, static dictionary specialization, & method inlining (`DictionaryMode::Known`) | Concrete implementation (`InstanceHash` / `DictionaryEvidence::Static`) | Inlining or directly calling a selected method depends on the concrete method `BodyHash`, superclass implementations, and nested evidence; distinct explicit dictionaries for identical type arguments must never alias. |
| Proof checking / law reading over named dictionaries (`lower::proofs::named`) | Concrete implementation (`InstanceHash`) | Unfolding a named dictionary's methods or superclass slots depends on the concrete `BodyHash` of every read field. |
| Closed executable code graphs (`CodeHash`) & artifact caching (`ActionKey`) | Concrete implementation (`InstanceHash` + transitive `CodeHash`) | Executable artifacts materialize concrete dictionary tables and devirtualized method bodies, so any nested implementation change must invalidate downstream artifacts. |

## Q2 Decision (ADR): Versioned `SemanticSidecar` alongside untouched `Program`

**Status:** Accepted / Implemented (v1, CACI-01.9 · Issue #1427 · D07 · Q2 · T11)

### Problem

Portable IR lowering (`IrTypeLower` and `flick-ir`) deliberately erases
non-layout type parameters, service/error/capture/region rows, binder
ownership qualifiers, `Effects.direct` / `Effects.provides`, hidden storage
(`@stores`), variance, static constraints, and checker-only obligations. Two
checked Flick modules with distinct caller contracts — such as editing
`Int ->{; Miss} Int` to `Int ->{; Gone} Int` or swapping service/capture rows —
can lower to identical `IrType`s and byte-for-byte identical `Program` CBOR.
Any cache, incremental checker, proof consumer, or analyzer that attempts to
reconstruct checked semantics from `Program` alone silently aliases distinct
programs.

### Decision

Checked semantic facts travel in a versioned, canonical-CBOR **`SemanticSidecar`**
(`"flick:sidecar:v1"`, protocol `1`, schema `1`) linked to an **untouched**
portable [`flick_ir::Program`](../../flick-ir/src/program/mod.rs) via stable
[`DefId`](../../flick-core/src/ir/identity/logical.rs),
[`ValueId`](../../flick-core/src/ir/identity/closed.rs), `ItemRef`,
`TypeDeclRef`, and `NodeRef` (`Expr::each_child`) coordinates. Core sidecar
types, canonical encoding/decoding, building, and cross-validation live in
layer 3 ([`sidecar.rs`](../../flick-core/src/ir/identity/sidecar.rs)); the
thin `Compilation` / `Compiled` bridge lives in layer 4
([`project/load/sidecar.rs`](../../flick-core/src/project/load/sidecar.rs)).

Each `SemanticSidecar` exposes three independently inspectable projections:

1. **Semantic contracts (`contracts: ContractsProjection`):** per-module
   `exposed_interface_hash` and `private_interface_hash`, optional
   `ModuleSignature`, exposed and private `DeclarationContract` entries
   (carrying `DefId`, visibility, `ItemRef`/`TypeDeclRef`, nominal `TypeId`,
   `InterfaceHash`, scheme `TypeHash`, `TypeDef` `InterfaceHash`, and framed
   `"flick:interface:v1"` `export_bytes` preserving every `IrType`-erased fact),
   `SupportTypeContract` entries, declared `InstanceContract` entries, and
   `suspended` parameter positions.
2. **Dictionary evidence (`evidence: EvidenceProjection`):** Level 3 concrete
   `InstanceEvidenceEntry` fingerprints (`InstanceHash` + framed
   `"flick:instance:v1"` bytes for declared `ItemKind::Instance` items and
   explicit `ExprKind::Dictionary` values) plus Level 1/2 `EvidenceSite` entries
   (`EvidenceHash`, `EvidenceMode`, optional resolved `InstanceHash`, and framed
   `"flick:evidence:v1"` bytes) linked to exact `NodeRef` expression sites.
3. **Bodies & Source metadata (`bodies: BodiesProjection`,
   `metadata: MetadataProjection`):** canonical `BodyHash` and sorted runtime
   `ValueId` references per lowered `ItemKind::Value`, paired with separately
   keyed [`SourceMetadata`](../../flick-core/src/ir/identity/metadata.rs)
   (`SourceMetadataKey`, `ArtifactHash`, spans, `///` docs, expansion provenance,
   and declared text observations).

`SemanticSidecar` frames under the D04 canonical CBOR profile as
`["flick:sidecar:v1", 1, [protocol, ir_version, provenance, contracts, evidence, bodies, metadata]]`
with minimal closed `provenance` pruned to modules in or referenced by `Program`.
`SemanticSidecar::fact_hash` hashes the full canonical sidecar under
`FactHash` (`"flick:fact:v1"`, header `01 01 08 01`), while
`SemanticSidecar::semantic_fact_hash` hashes only `contracts`, `evidence`, and
`bodies` so comment, whitespace, and checkout-path edits leave semantic digests
invariant.

### Cross-validation rules (`validate_sidecar`)

`validate_sidecar(&program, &sidecar) -> Result<(), SidecarError>` enforces
three invariant classes before any consumer trusts a sidecar:

1. **Version & framing integrity:** rejects `protocol != 1`, any section or
   envelope `schema != 1`, unknown CBOR domains/schemas inside nested
   `"flick:interface:v1"`, `"flick:evidence:v1"`, `"flick:instance:v1"`, or
   `"flick:source-metadata:v1"` frames, `ir_version != program.ir_version`,
   unresolved or mismatched `provenance` entries, and unsorted/duplicate
   canonical collections.
2. **No dangling references:** rejects out-of-bounds or name-mismatched
   `module_index`, `ItemRef`, `TypeDeclRef`, `NodeRef` (`ExprRoot` +
   `Expr::each_child` steps), `SourceMetadata` `NodePath`, `InstanceId`, or
   `DefId` (including forged runtime `Decl::Let`/`Foreign`/`Service`/`Constructor`
   contracts with `item_ref: None` absent from `Program`).
3. **No contradictory derived facts:** recomputes and checks every derived
   digest against the canonical payload and live `Program` — `BodyHash` and
   `BodyEntry.references` from `ItemKind::Value`, `EvidenceHash` and
   `EvidenceMode` from the exact `Dict` at `NodeRef` in reconstructed lexical
   `EvidenceScope`, `InstanceHash` (and all method `BodyHash`es, `supers`,
   `defaults`, `derived_fields`, `enumerates`, and contract head shapes) from
   `ItemKind::Instance` / explicit dictionaries, `InterfaceHash` / `TypeHash` /
   `type_def_hash` / `TypeId` / `exposed_interface_hash` /
   `private_interface_hash` from canonical export frames, and `ArtifactHash`
   from `SourceMetadata`.

### Measured size and construction cost

Measured with `FLICK_STD_PATH="$PWD/packages/std" cargo test --locked -p flick-core --lib measure_sidecar_size_and_construction_cost_against_program -- --nocapture`
(unoptimized `test` profile, 20-iteration mean, [measurements.rs](../../flick-core/src/ir/identity/sidecar_tests/measurements.rs)):

| Fixture | `Program` CBOR | `Program` JSON | Sidecar CBOR (semantic-only) | Sidecar CBOR (full + metadata) | Inner payload breakdown (contracts / evidence / metadata) | `Program` CBOR round-trip | Sidecar build + encode (sem / full) | Decode + strict `validate_sidecar` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Single-module `App.Rich` (9 decls, 3 instances/dicts, 3 evidence sites, 5 bodies) | 15,922 B | 21,704 B | 5,201 B (32.7% of `Program` CBOR) | 8,860 B (55.6% of `Program` CBOR) | 1,596 B / 634 B / 3,607 B | 1,077 µs | 2,552 µs / 3,368 µs | 945 µs |
| Multi-module `App.Types + App.Logic + App.Main` (12 decls, 1 instance, 1 site, 4 bodies, 3 metadata files) | 14,823 B | 20,083 B | 5,556 B (37.5% of `Program` CBOR) | 9,115 B (61.5% of `Program` CBOR) | 2,099 B / 265 B / 3,401 B | 879 µs | 2,077 µs / 2,707 µs | 853 µs |

Omitting `SourceMetadata` (`SidecarMetadataMode::Omit`) trims ~37–41% of sidecar
bytes for purely semantic caches while retaining full contract, evidence, and
body verification. Strict decode plus full recomputing cross-validation runs
faster than a `Program` CBOR round-trip (~0.85–0.95 ms even unoptimized).

### Compatibility contract for legacy consumers

- `flick-ir/src/program/mod.rs` and `flick_ir::VERSION` (`0.24.0`) remain
  unchanged. `Compilation::materialize_program_with_sidecar` builds `Program`
  via the exact `Program::new` path used by existing emitters, preserving
  `Program::to_cbor` and `Program::to_json` byte-for-byte.
- Legacy backends, VMs, and tools ignore the sidecar artifact and continue
  materializing ordinary `Program` files unchanged — including when a paired
  sidecar is absent, corrupted, or uses a future schema version.
- Semantic consumers load both artifacts and gate reuse on
  `SemanticSidecar::decode_canonical` + `validate_sidecar(&program, &sidecar)`.
  Any future incompatible sidecar layout bumps `SIDECAR_SCHEMA` or
  `SIDECAR_DOMAIN` (`"flick:sidecar:v2"`), failing closed on v1 readers.

### Alternatives considered

- **Dedicated semantic IR replacing `flick_ir::Program`:** rejected because it
  would break every existing backend component (`flick/js`, `flick/go`,
  `flick-vm`, Wasmtime host, and `ir_round_trip` corpus) at once, force code
  generators that only need executable layout to ingest checker-only rows and
  regions, and couple backend IR versioning to checker evolution.
- **Embedding optional semantic fields inline inside `flick_ir::Program`:**
  rejected because extending `Program`'s wire format bumps `flick_ir::VERSION`,
  forces the minimal `flick-ir` crate to mirror checker `Type`/`TypeDef`
  contracts, inflates wire payloads for layout-only consumers, and entangles
  separately keyed `SourceMetadata` lifecycles with executable IR.

### Consequences

- **Bought:** zero breakage to `flick-ir` and all legacy consumers; compact,
  separately storable projections (semantic-only sidecar is ~33–38% of `Program`
  CBOR); checkout-independent canonical bytes; and fail-closed cross-validation
  catching dangling references, mixed schemas, and tampered derived hashes.
- **Cost:** producers and consumers must keep `Program` and `SemanticSidecar`
  paired across transformations (an optimization pass that rewrites `Program`
  items invalidates item/node indices until a fresh sidecar is materialized),
  which `validate_sidecar` enforces mechanically rather than silently drifting.

## Deterministic recursive code groups and SCC addressing (D08, v1)

Naive recursive Merkle hashing diverges on mutually recursive definitions such
as `even` / `odd` and on value/instance mutual recursion. Closed code identity
(`"flick:code-group:v1"`, schema `1`, [`CodeHash`](../../flick-core/src/canonical/address.rs)
wire header `01 01 05 01`) therefore condenses the complete runtime
code-reference graph into strongly connected components (SCCs) and addresses
every member as `CodeRef { group: CodeHash, member: u32 }`.
[Closed code groups](../../flick-core/src/ir/identity/closed.rs)
[Iterative SCC condensation](../../flick-core/src/ir/identity/closed/scc.rs)
[Closed code tests](../../flick-core/src/ir/identity/closed_tests.rs)

### Runtime code-reference graph and SCC condensation rules

Nodes and directed edges (`caller -> callee`) come strictly from lowered
executable code, never from type-inference grouping or module import levels:

| Graph node (`CodeMemberId`) | Local 32-byte digest | Outgoing runtime edges |
| --- | --- | --- |
| `CodeMemberId::Value` (`ItemKind::Value`, including plain, self-recursive, mutually recursive, constrained `dicts`, explicit `ExprKind::Dictionary`, local `Stmt::Fun rec`, and synthesized `$default_<Class>_<method>`) | `BodyHash` (`"flick:body:v1"` via `canonical_scoped_body`) | Every `ExprKind::Global` (`Value`), `Dict::Value` (`Value`), and `Dict::Instance` (`Instance`, recursively through `args`, `Super`, and `Structural`) inside the expression — including inside local `Stmt::Fun rec` bodies |
| `CodeMemberId::Instance` (`ItemKind::Instance`) | `InstanceHash` (`"flick:instance:v1"` Level 3 fingerprint) | Every `ExprKind::Global`, `Dict::Value`, and `Dict::Instance` inside every method body, plus `info.supers` dicts, `info.defaults` (`$default_<Class>_<method>` value + extra dicts), and `info.derived` dicts |

Condensation runs in three deterministic, stack-safe phases:

1. **Iterative Kosaraju SCC discovery:** both DFS passes use explicit heap
   stacks so arbitrarily deep call chains or cycles never overflow the native
   stack.
2. **Canonical member ordering within each SCC:** members are sorted strictly
   ascending by `CodeMemberId` — kind (`Value` before `Instance`), then UTF-8
   `(origin, module, name, application)` — so declaration order, module slice
   order, map insertion order, and DFS traversal order never affect member
   indices or emitted CBOR bytes.
3. **Deterministic condensed DAG emission:** inter-SCC edges form a DAG; a
   min-heap Kahn pass yields every callee SCC strictly before every caller SCC
   and breaks ties between independent SCCs by smallest canonical member ID.

A missing, unsupported (`Dict::Error`, unbound binder, malformed provenance),
or duplicated local definition withholds its own SCC and every transitive
caller SCC while allowing independent complete SCCs to close. Out-of-graph
callees may optionally resolve against caller-supplied pre-pinned `external`
`CodeRef`s, which never mask a withheld or duplicated local definition.

### `"flick:code-group:v1"` wire schema

Framed under D04 canonical CBOR as `["flick:code-group:v1", 1, [member, ...]]`
(preserving [`v1.json`](../../tests/semantic-identity/v1.json) byte-for-byte):

```text
member    = [member_id, local_digest_32b, [target, ...]]   // targets in ascending CodeMemberId order
member_id = [origin, module, name]                         // Value, application = None (matches v1.json)
          | [origin, module, name, [site_pkg, site_name]]  // Value, application = Some(site)
          | [1, origin, module, name]                      // Instance, application = None
          | [1, origin, module, name, [site_pkg, site_name]] // Instance, application = Some(site)
target    = [0, slot_u32]                                  // internal SCC ref (slot < members.len())
          | [1, group_digest_32b, member_u32]              // external pinned CodeRef
```

- **Self-recursion:** a single self-recursive definition (`let fact n = if n <= 1 then 1 else n * fact (n - 1)`)
  condenses into a 1-member SCC at slot `0` with internal target `[0, 0]`.
- **Local `Stmt::Fun rec`:** purely local recursive helpers canonicalize inside
  the enclosing `BodyHash` via De Bruijn locals (creating no spurious top-level
  self-edge), while any top-level `Global` / `Dict::Value` / `Dict::Instance`
  called inside a local `Stmt::Fun rec` adds a real edge to the enclosing
  top-level node.
- **Sidecar and `Compilation` integration:** `close_program_with_sidecar`
  validates `SemanticSidecar` against `Program` (`validate_sidecar`) and closes
  the complete graph using the sidecar's checked `ModuleIdentity` provenance
  (preserving generative module applications and facade defining `DefId`s) and
  validated Level 3 `InstanceHash` fingerprints; `Compilation::close_code_groups`
  exposes the layer-4 entry point in [`project/load/sidecar.rs`](../../flick-core/src/project/load/sidecar.rs).

### v1 member-rename behavior

In v1 (RFC §7.3, D08), SCC member ordering uses stable logical declaration
identities (`DefId` / `CodeMemberId`) rather than graph-isomorphism canonical
labeling:

- **Reordering source declarations** (or permuting module slices, adjacency
  lists, or map insertion order) preserves byte-identical `"flick:code-group:v1"`
  CBOR, `CodeHash`, and member indices (`T09`).
- **Renaming a member** inside a recursive group changes its `DefId` /
  `CodeMemberId`, changes the group's `CodeHash`, and may permute slot indices
  if the new name sorts differently in UTF-8 order (for example, renaming `odd`
  to `aaa_odd` inside `{even, odd}` moves `aaa_odd` to slot `0` and `even` to
  slot `1`).
- **Alpha-renaming local binders** (parameters, locals, `Stmt::Fun rec` names,
  regions, loop labels, dictionary givens) preserves both `BodyHash` and
  `CodeHash`.
- Name-independent canonical labeling of mutually recursive groups is deferred
  past v1 and would require a new domain/schema version.

### Separation from type-inference SCCs and module import levels

Runtime code SCCs (`closed.rs`) are strictly decoupled from both checker
type-inference groups (`types/toplevel.rs`) and module import levels
([`project/load/checking/graph.rs`](../../flick-core/src/project/load/checking/graph.rs)):

#### 1. Coarser inference group, finer runtime SCCs (`SplitRec`)

A single Flick `rec { helper; even; odd; wrapper }` block shares one checker
inference group, yet condenses into three distinct runtime SCCs:

```flick
module SplitRec exposing (helper, even, odd, wrapper)

rec {
  helper : Int -> Int
  let helper n = if n <= 0 then 0 else helper (n - 1)

  even : Int -> Bool
  let even n = if n == 0 then true else odd (n - 1)

  odd : Int -> Bool
  let odd n = if n == 0 then false else even (n - 1)

  wrapper : Int -> Bool
  let wrapper n = even (helper n)
}
```

| Runtime SCC (emission order) | Members & slots | Encoded targets | Edit `wrapper` | Edit `helper` | Edit `odd` |
| --- | --- | --- | --- | --- | --- |
| `G0` | `0: even`, `1: odd` | `even -> [[0, 1]]`, `odd -> [[0, 0]]` | `BodyHash` same, `CodeHash` same | `BodyHash` same, `CodeHash` same | `odd` `BodyHash` **new**; `even` `BodyHash` same; **both** `CodeRef.group` **new** |
| `G1` | `0: helper` | `helper -> [[0, 0]]` | `BodyHash` same, `CodeHash` same | `BodyHash` **new**, `CodeHash` **new** | `BodyHash` same, `CodeHash` same |
| `G2` | `0: wrapper` | `wrapper -> [[1, G0, 0], [1, G1, 0]]` | `BodyHash` **new**, `CodeHash` **new** | `BodyHash` same, `CodeHash` **new** | `BodyHash` same, `CodeHash` **new** |

#### 2. Separate checker phases, single runtime SCC (`InstCycle`)

A top-level function `bump` (checked in `check_item`) and `instance Step Int`
(checked in `check_instances`) share no `rec { ... }` inference group, yet
mutually call each other (`Value(bump)` -> `Dict::Instance(Step Int)` ->
`Global(bump)`), forming one 2-member runtime SCC (`0: Value(bump) -> [[0, 1]]`,
`1: Instance(Step Int) -> [[0, 0]]`). Editing `Step Int`'s method body changes
`Step Int`'s `InstanceHash` and the shared group's `CodeHash` while keeping
`bump`'s local `BodyHash` unchanged.

#### 3. Module import levels (`App.Main` imports `App.Base`)

Editing an unused definition in `App.Base` leaves `App.Main`'s closed
`CodeRef`s untouched; editing a called definition or instance method updates
only transitive callers' `CodeHash`es while preserving their local `BodyHash`es
(`T04`).

## Cross-platform golden vector corpus and review procedure (CACI-01.11, v1)

A self-roundtrip on a single host can mask platform-specific ordering, path, or
float canonicalization bugs. Flick therefore publishes a versioned,
machine-verified golden corpus under [`tests/semantic-identity/`](../../tests/semantic-identity/)
covering every Track 6 semantic identity axis, paired with an independent
zero-dependency Python verifier and cross-platform CI execution across four
host OS/architecture targets.

### Published golden corpus

All existing v1 fixtures remain intact and backward-compatible; companion
versioned files extend coverage without altering previously published digests:

| Fixture file | Scope | Contents |
| --- | --- | --- |
| [`v1.json`](../../tests/semantic-identity/v1.json) | Legacy v1 literal lock | 2 checked Flick compilations (`Vectors.answer = 7, 8`), 4 framed digests (`BodyHash` + `CodeHash`) |
| [`cbor-d04-v1.json`](../../tests/semantic-identity/cbor-d04-v1.json) | D04 canonical CBOR codec | 16 positive vectors (`u64::MAX`, `i64::MIN`, `-2^64`, `BigInt`, `f64`/`f32` signed zeros & qNaN, wire/tuple refs, RFC 8949 map) + 26 negative admission rejections |
| [`corpus-v1-*.json`](../../tests/semantic-identity/) | Full Track 6 cross-platform corpus (10 companion files) | 79 structured vectors across all 6 semantic axes (`primitives`, `bodies`, `types-records`, `types-rows`, `nominal`, `evidence`, `groups`), 3 module-manifest vectors (`manifests`), 3 package-manifest vectors (`packages`), plus `compat` (32 explicit inequality pairs, 35 wire-address compatibility cases across all 15 domain tags, and 11 CBOR frame compatibility cases) |

The `corpus-v1-*.json` companion files exercise every Track 6 axis in
[`vectors.rs`](../../flick-core/src/ir/identity/vectors.rs) and
[`vectors_tests.rs`](../../flick-core/src/ir/identity/vectors_tests.rs):

| Axis & fixture file | Vectors | Invariances & inequalities pinned |
| --- | --- | --- |
| `cbor_primitives` ([`corpus-v1-primitives.json`](../../tests/semantic-identity/corpus-v1-primitives.json)) | 22 | Integers (`0`, `23`, `24`, `u64::MAX`, `i64::MIN`, `-2^64`), `BigInt` (`0`, `+2^128`, `-2^128`), `f64`/`f32` `+0.0` vs `-0.0` and canonical qNaN, 36-byte wire ref & tuple ref, RFC 8949 §4.2.1 map sorting, and domain-separated addresses (`00 ff 42` across `type`, `interface`, `action`, `artifact`) |
| `local_bodies` ([`corpus-v1-bodies.json`](../../tests/semantic-identity/corpus-v1-bodies.json)) | 6 | Alpha-equivalent shadowed local bodies (`first` == `second`), capture-sensitive inequality (`captured` != `first`), `App.arg_first` pipe vs call inequality, and left-to-right binary evaluation order |
| `type_schemes` ([`corpus-v1-types-records.json`](../../tests/semantic-identity/corpus-v1-types-records.json), [`corpus-v1-types-rows.json`](../../tests/semantic-identity/corpus-v1-types-rows.json)) | 22 | Alpha-renamed polymorphic schemes (`TypeHash` + `InterfaceHash`), ownership qualifiers (`Unrestricted` vs `Linear`), UTF-16 record permutations (`"02" < "10" < "2" < U+10000 < U+E000`), and service/error/capture-region row inequalities sharing identical lowered `IrType` |
| `nominal_and_applications` ([`corpus-v1-nominal.json`](../../tests/semantic-identity/corpus-v1-nominal.json)) | 9 | Nominal opaque wrappers (`UserId` != `OrderId`), nominal ADTs (`UserTag` != `OrderTag`), transparent alias (`PlainInt` `DefId`-only), generative application sites (`SiteA.Token` != `SiteB.Token`, `Facade.Token` == `SiteA.Token`), and generative service roles (`Primary.Store` != `Replica.Store`), invariant across checkout relocation and compilation order |
| `dictionary_evidence` ([`corpus-v1-evidence.json`](../../tests/semantic-identity/corpus-v1-evidence.json)) | 11 | Static `Prelude.Eq Int`, dynamic `Given(0)` / `Field(0)` / `Opened(1, "eq")`, nested evidence mutation (`List.Eq (List a)`), UTF-16 structural record sorting, and Level-3 explicit dictionaries (`Tag.Dict Int` `tag = 7` != `tag = 8`) with embedded method `BodyHash`es |
| `recursive_groups` ([`corpus-v1-groups.json`](../../tests/semantic-identity/corpus-v1-groups.json)) | 9 | Self-recursion (`SelfRec.fact` `[0, 0]` + `SelfRec.caller` `[1, fact_group, 0]`), mutual recursion (`{even, odd}` declaration-reordering invariant), and member-body mutation (`odd` updates group `CodeHash` while preserving untouched `even` `BodyHash`) |
| `module_manifests` ([`corpus-v1-manifests.json`](../../tests/semantic-identity/corpus-v1-manifests.json)) | 3 | The manifest of an annotated module (its source is in the file), the same manifest after a documentation-only edit, which differs only in its metadata reference, and the preamble artifact both reference; both manifests carry equal semantic and signature `FactHash`es, which the verifier derives from the manifest bytes |
| `package_manifests` ([`corpus-v1-packages.json`](../../tests/semantic-identity/corpus-v1-packages.json)) | 3 | A package fetched from a git repository with two modules, a dependency, a VM plugin and a present, an absent and a system library; the same contents as a local package, with another snapshot and the same root, which the verifier derives from the manifest bytes; and the library artifact the present entry references |
| Inequalities & boundaries ([`corpus-v1-compat.json`](../../tests/semantic-identity/corpus-v1-compat.json)) | 32 pairs + 46 cases | All 32 semantic-mutation inequality pairs plus 35 wire-address and 11 CBOR frame compatibility boundary cases |

Shuffle tests in [`nominal_and_shuffle.rs`](../../flick-core/src/ir/identity/vectors_tests/nominal_and_shuffle.rs)
further permute CBOR map insertion orders, `TypeInterner` distractor insertion
orders, checkout roots, module entry order, local binder spellings, record field
orders, declaration orders, and Kosaraju graph inputs across fresh evaluations.

### Independent digest reproduction

[`tools/semantic-identity/verify_vectors.py`](../../tools/semantic-identity/verify_vectors.py)
(backed by [`cbor_d04.py`](../../tools/semantic-identity/cbor_d04.py) and
[`blake3_ref.py`](../../tools/semantic-identity/blake3_ref.py))
verifies all eleven JSON files using only the Python standard library — with zero
calls into Rust or `flick-core`:

- Implements RFC 8949 §4.2.1 deterministic CBOR encoding and strict bounded D04
  decoding directly from the wire rules.
- Implements BLAKE3-256 directly from the BLAKE3 specification and self-tests
  against 9 official BLAKE3 test vectors (cross-checked against upstream
  `libblake3 1.8.5` for lengths `0` through `10,000` bytes).
- Reconstructs every CBOR preimage from scratch from its structured schema AST
  (resolving `$ref_digest` / `$ref_wire` from independently derived leaf digests
  so recursive groups and concrete instance fingerprints have no circular trust),
  confirms byte-for-byte equality with `cbor_hex`, `digest_hex`, and `wire_hex`,
  round-trips every vector through strict D04 decoding, and checks every
  inequality pair and compatibility boundary.

```sh
python3 tools/semantic-identity/verify_vectors.py
```

### Compatibility boundary matrix

Every format and version axis is varied independently in [`corpus-v1-compat.json`](../../tests/semantic-identity/corpus-v1-compat.json) and
[`primitives_and_compat.rs`](../../flick-core/src/ir/identity/vectors_tests/primitives_and_compat.rs):

| Format / version axis | Accepted value(s) | Tested boundary mutations | Required rejection |
| --- | --- | --- | --- |
| Wire envelope protocol byte | `1` | `0`, `2`, `255` | `AddressError::Protocol(v)` |
| Wire envelope algorithm byte | `1` (`BLAKE3-256`) | `0`, `2`, `255` | `AddressError::Algorithm(v)` |
| Wire envelope domain tag | `1..=15` (exact match for typed decoders) | Out-of-range `0`, `16`, `99`, `255`; cross-domain (`body` as `code-group`/`action`, `type` as `interface`, `evidence` as `instance`) | `AddressError::UnknownDomain(v)` or `AddressError::Domain { expected, found }` |
| Wire envelope schema byte | `1` | `0`, `2`, `255` | `AddressError::Schema(v)` |
| Wire envelope length | `36` bytes | `0`, `35`, `37` bytes | `AddressError::Length(n)` |
| CBOR frame domain string | Exact expected domain (`"flick:<domain>:v1"`) | Version bump (`"flick:body:v2"`), foreign domain (`"flick:code-group:v1"` for body) | `FrameError::UnknownDomain` |
| CBOR frame schema version | `1..=max_supported_schema` | `0`; `2` under `max_supported = 1` (accepted when reader migrates to `max_supported = 2`); `3` under `max_supported = 2` | `FrameError::UnknownSchema` |
| CBOR frame syntax & limits | Exact 3-element canonical D04 array | Empty domain, 2-element array, trailing `0x00` byte, non-minimal schema head `18 01` | `FrameError::InvalidStructure` / `CborError::TrailingBytes` / `CborError::NonCanonicalHead` |
| `SemanticSidecar` envelope | `protocol = 1`, `schema = 1`, matching section schemas and `ir_version` | `protocol = 2`, `"flick:sidecar:v2"`, outer/section `schema = 2`, mismatched `ir_version` | `SidecarError::UnsupportedProtocol` / `FrameError::UnknownDomain` / `UnknownSchema` / `MixedSchema` / `IrVersionMismatch` |

### Host, architecture, toolchain, and CI verification evidence

- **Local verification environment:** `Linux 6.6.87.2-microsoft-standard-WSL2`
  (`x86_64-unknown-linux-gnu`), `rustc 1.100.1 (20ddd0171 2026-11-25)` /
  `LLVM 23.1.5`, `Python 3.13.18` (pure-Python BLAKE3-256 cross-checked against
  upstream `libblake3 1.8.5` C library).
- **Cross-platform CI matrix** ([`.github/workflows/semantic-identity.yml`](../../.github/workflows/semantic-identity.yml)):
  runs on every pull request and push to `main`:
  - `verify-vectors` (`ubuntu-26.04`, `x86_64`): runs
    `python3 tools/semantic-identity/verify_vectors.py` with zero Rust or
    `flick-core` calls.
  - `rust-vectors` across **4 host OS/architecture platforms** (`ubuntu-26.04`
    `x86_64`, `ubuntu-26.04-arm` `aarch64`, `macos-15` `aarch64`, and
    `windows-latest` `x86_64`): runs two separate fresh-process invocations of
    `cargo test --locked -p flick-core --lib ir::identity::` on every target.

### Modeled canonicalization subset

De Bruijn lexical binder indexing for local terms matches the core calculus
mechanization in [`formal/Formal/SyntaxTm.lean`](../../formal/Formal/SyntaxTm.lean).
The D04 CBOR codec, 36-byte typed envelopes, checker type/row/evidence encoders,
sidecar cross-validation, and runtime SCC closure are compiler-layer contracts
pinned by the golden corpus and independent Python verifier rather than proved
in Lean.

### Golden-update review procedure

Format stability and intentional migrations are strictly separated:

1. **Never overwrite existing v1 golden digests in place to make a failing test
   pass.** Existing entries in `v1.json`, `cbor-d04-v1.json`, and
   `corpus-v1-*.json` are immutable locks for v1 compatibility. A diff against an
   existing entry indicates a regression, ordering bug, or undeclared breaking
   format change.
2. **Classify every proposed vector change before editing JSON:**
   - **Bug fix (restoring v1 contract):** fix the encoder or normalizer until
     all existing golden vectors pass unchanged without modifying the JSON.
   - **Additive v1 coverage (new vector for an existing v1 construct):** derive
     the canonical CBOR AST directly from the documented v1 schema first, append
     the new entry without altering any existing entry, compute its expected
     `cbor_hex` / `digest_hex` / `wire_hex` independently using
     `tools/semantic-identity/verify_vectors.py`, and confirm all prior vectors
     remain byte-identical.
   - **Intentional incompatible format or semantics migration:** bump the domain
     string (for example `"flick:<domain>:v2"`) or schema version (`2`), keep
     all v1 golden files and v1 rejection/migration boundary tests intact,
     publish new companion versioned corpus files (such as `corpus-v2-*.json`),
     update `tools/semantic-identity/verify_vectors.py` directly from the new
     schema specification (never by copying `flick-core` bytes), and document
     the migration adapter and rejection boundary in this file.
3. **Mandatory verification gate before merging any golden update:**
   - `python3 tools/semantic-identity/verify_vectors.py` passes from scratch.
   - Two separate fresh-process invocations of
     `cargo test --locked -p flick-core --lib ir::identity::` pass identically.
   - All four CI host targets (`ubuntu-26.04`, `ubuntu-26.04-arm`, `macos-15`,
     `windows-latest`) pass the `ir::identity::` suite.
   - Code review explicitly confirms the classification (additive v1 coverage vs
     versioned migration) and inspects every CBOR AST diff against the wire
     specification.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::
cargo test --locked -p flick-core --lib ir::identity::
cargo test --locked -p flick-core --lib types::ir_types::
cargo test --locked -p flick-core --lib layer_tests
cargo test --locked -p flick-core --doc ir::identity
cargo test --locked -p flick-core --test corpus docs_examples_parse
cargo test --locked -p flick-core --test ir_round_trip
cargo test --locked -p flick-ir --all-features
python3 tools/semantic-identity/verify_vectors.py
```

## Verified content store (D13, v1)

A compiler host keeps immutable objects by address. A `ContentId` accepts any
typed address except `SpecializationKey`, `QueryKey` and `ActionKey`. These
keys name computations, so their results belong in a separate action index
(see [Action cache](#action-cache-caci-024-v1)).
The host implements `StoreHost` with `contains`, `read` and `write` over a
`ContentId` and the framed object bytes. Memory, a directory, a browser
database or a peer can supply those operations. The trait names no file,
socket or database, and the store and its addresses compile without
`native-project`. [Store API](../../flick-core/src/ir/identity/store.rs)

`ContentStore` trusts nothing a host returns. `get` hashes the bytes with
BLAKE3 and compares the digest with the requested address. It then checks them
as the canonical frame of the address's domain and schema, under the default
ceilings except for depth: 1024 levels instead of 64, since real bodies nest
deeper than 64 (the std's reach 86). The check walks the bytes without
building their values: `verify_frame` makes every check `decode_frame` makes,
in the same order, and fails with the same error, which tests compare on
fixed cases and on every single-byte change and truncation of a nested value.
Only bytes that pass both checks become a `VerifiedObject`. Its
fields are private, and `VerifiedObject::new` performs the same checks. A
producer builds an object from the typed hash it computed, for example
`VerifiedObject::new(body.hash().into(), body.bytes().to_vec())`, or from the
group bytes that `visit_code_groups` passes. A domain whose producer hashes its
canonical octets, every domain but bodies and code groups, frames them with
`VerifiedObject::from_payload(id, payload)`. Therefore `put` returns the
object's own address, and repeated puts of equal content return the same ID.
`ContentId::from_wire` is the one way from bytes to an address: it refuses a
malformed address and the keys of computations, so no host builds a place in
storage from either.

| Outcome | `get` | Caller |
| --- | --- | --- |
| Verified | `Ok(Some(object))` | Use the bytes. |
| Missing | `Ok(None)` | Recompute. Eviction after `contains` returns `true` is a normal miss, since `contains` is only a hint. |
| Unsupported | `Err(StoreError::Unsupported)` | The host does not keep this kind (`io::ErrorKind::Unsupported`). Recompute without storing. |
| I/O failure | `Err(StoreError::Io(error))` | Recompute and report. |
| Corrupt | `Err(StoreError::Corrupt(mismatch))` | `Mismatch::Digest` for changed or truncated bytes; `Mismatch::Frame` for correctly hashed bytes of another domain or schema, or non-canonical bytes. Recompute and report. |

`MemoryHost` is the reference host, for the browser and tests. It keeps each
object as an owned, immutable `Box<[u8]>` in a map keyed by `ContentId`, for as
long as it lives, and two hosts share nothing. A write copies the bytes it is
given, and a write of the bytes already kept is skipped. Every host's test
calls `store_conformance::conformance` with a constructor of empty hosts. It
covers misses, equal content from independent buffers, repeated reads, the
host's own copy of a caller's buffer, cross-kind and cross-version bytes,
corrupt bytes and their repair, and two isolated hosts. `store_tests.rs` adds
eviction, host-error classes and objects at the depth ceiling.

### Costs of the memory store

These are the measurements for each object, taken with a counting global
allocator on x86-64 Linux in a release build; the program is in the pull
request that added `MemoryHost`. Each cell gives allocations / bytes
allocated / time. A put into an
empty host allocates the map node and a copy. A put of equal content compares
the bytes and allocates nothing. A get copies the bytes once, in the host's
`read`, then hashes and walks them; the walk allocates only its list of open
containers.

| Object | Frame | Put, new | Put, equal | Get | Host copy within get |
| --- | ---: | --- | --- | --- | --- |
| Artifact bytes | 86 B | 2 / 670 B / 134 ns | 0 / 0 B / 8 ns | 2 / 246 B / 203 ns | 1 / 86 B / 24 ns |
| Artifact bytes | 64 KiB | 2 / 64.6 KiB / 7.2 µs | 0 / 0 B / 544 ns | 2 / 64.2 KiB / 6.0 µs | 1 / 64 KiB / 699 ns |
| Artifact bytes | 1 MiB | 2 / 1 MiB / 111 µs | 0 / 0 B / 13.1 µs | 2 / 1 MiB / 96.5 µs | 1 / 1 MiB / 13.2 µs |
| Artifact bytes | 8 MiB | 2 / 8 MiB / 1.14 ms | 0 / 0 B / 116 µs | 2 / 8 MiB / 772 µs | 1 / 8 MiB / 104 µs |
| std code group, p50 | 86 B | 2 / 670 B / 56 ns | 0 / 0 B / 8 ns | 2 / 246 B / 239 ns | 1 / 86 B / 24 ns |
| std code group, largest | 272 B | 2 / 856 B / 55 ns | 0 / 0 B / 8 ns | 3 / 752 B / 545 ns | 1 / 272 B / 31 ns |
| std body, p50 | 769 B | 2 / 1.3 KiB / 67 ns | 0 / 0 B / 11 ns | 4 / 1.8 KiB / 2.0 µs | 1 / 769 B / 26 ns |
| std body, p90 | 4.8 KiB | 2 / 5.4 KiB / 114 ns | 0 / 0 B / 35 ns | 6 / 9.7 KiB / 10.3 µs | 1 / 4.8 KiB / 66 ns |
| std body, largest | 172.8 KiB | 2 / 173.4 KiB / 2.3 µs | 0 / 0 B / 1.3 µs | 6 / 177.7 KiB / 300 µs | 1 / 172.8 KiB / 1.5 µs |

Before the walk, `get` decoded the frame into a CBOR tree and dropped it. A
get of the p50 body took 201 allocations, 13.6 KiB and 9.0 µs, and one of the
largest body 47,018 allocations, 2.2 MiB and 3.15 ms. Reading all 1,673 std
bodies (4.6 MiB) through one store now takes 7,449 allocations, 7.6 MiB and
12.8 ms, against 1,262,372 allocations, 70 MiB and 75–95 ms with the tree.
The host's copy is now 6–14% of a get of bytes or a code group and about 1%
of a get of a body; hashing and walking take the rest.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::store
cargo test --locked -p flick-core --lib ir::identity::cbor_tests::verify
cargo test --locked -p flick-core --no-default-features --features embedded-std --lib ir::identity::store
cargo clippy -p flick-wasm --target wasm32-unknown-unknown -- -D warnings
cargo clippy -p flick-vm --no-default-features --target wasm32-unknown-unknown -- -D warnings
```

### Directory host (CACI-02.3, v1)

`DirectoryHost` keeps each object as a file under a root its embedder
chooses, so every process and project that opens the same root shares its
objects. It needs `native-project`; the minimal and browser builds keep
`MemoryHost`. [Directory host](../../flick-core/src/ir/identity/store_directory.rs)

```text
<root>/cas/v1/objects/<first digest byte>/<wire address>
```

- **Names.** Both names are lowercase hex. A file is named by the object's
  whole 36-byte wire address, so its domain and schema are part of the name
  and only a `ContentId` names a path. `cas` keeps the objects apart from
  other caches under the same root. `v1` is the layout's version: another
  layout, such as packfiles, lives beside it as `cas/v2`, an older compiler ignores it, and a newer one can
  still read `v1`, since every object is verified on read.
- **Writes.** A put of bytes the file already holds is skipped; this is the
  reuse of a second project or process. Otherwise the bytes go to a staging
  file in the object's own directory, locked while it is written, which is
  then renamed over the object's name. A rename within one directory does not wait on the filesystem-wide
  lock of a rename across directories; with a shared staging directory, four
  writers of the same 5,310 objects took 1.3 s instead of about 0.2 s.
- **Crashes.** A killed process never leaves part of an object under an
  object's name. Its staging file stays until `DirectoryHost::sweep` finds
  it older than an hour and unlocked, the rule the CLI's cache files follow;
  a live writer holds the lock, and objects are never swept. The embedder
  calls the sweep, for example when it collects garbage; puts never wait on
  it.
  Nothing is synced to the disk, so a power loss may lose recent objects or
  leave torn ones. Verification turns either into a miss (`Ok(None)` or
  `Corrupt`) that the caller recomputes and the next put repairs; no crash
  produces a wrong hit.
- **Failures.** A root the process cannot write still serves its objects,
  and a put fails with `StoreError::Io`, so the caller computes without the
  store. An object of a schema the compiler does not know reads as
  `Corrupt(Frame(UnknownSchema))`, and a missing one as `Ok(None)`; neither
  affects other objects.

Its tests run the shared conformance cases over fresh directories, write in
one process and read in another after it exits (and the reverse), comparing
ids and bytes with `MemoryHost`'s answers, race four writers over the same
objects, check an unwritable root, and sweep only old, unlocked staging
files.

#### Choosing the backend (RFC Q5)

The decision compared the files above with the same files plus an
append-only index of ids, and with SQLite (WAL, one table of id and bytes,
from the `rusqlite` 0.43 the VM host already uses), each without and with
syncing every write. Every phase ran in a new process, on an AMD Ryzen 9
9950X3D with 60 GiB RAM under WSL2 (kernel 6.6.87) on ext4 (`data=ordered`)
on a virtual disk, in a release build. Warm reads are the best of two
passes; cold reads first write back and drop the store's own pages
(`posix_fadvise`), which WSL2's virtual disk may still serve from the host's
cache.

The small mix is 5,310 objects, 6.0 MiB: the 1,656 distinct std bodies, 802
code groups, and one manifest family per std module (284 manifests, 1,673
interface contracts, 611 instances, 284 metadata artifacts), sized from a
real fixture manifest because std modules are built in and have no manifest
yet. The large mix is 7 artifacts, 27 MiB (four of 1 MiB, two of 4 MiB, one of
15 MiB). Times are for the whole mix, with the tree decoder unless noted.

| Measure | Files | Files, synced | SQLite (`NORMAL`) | SQLite (`FULL`) |
| --- | --- | --- | --- | --- |
| Small, cold ingest | 155–180 ms | 16.6–20.8 s | 129 ms | 5.1 s |
| Small, ingest again by a second project | 27 ms, +0 B | 25 ms | 12 ms, +0 B | 14 ms |
| Small, warm get | 72 ms | 73 ms | 61 ms | 61 ms |
| Small, warm get with the walk | 34 ms | 31 ms | 21 ms | 22 ms |
| Small, cold get | 1.02 s | 0.75 s | 78 ms | 78 ms |
| Lookup, hit / miss | 2 µs / 2 µs | 2 µs / 2 µs | 1 µs / 1 µs | 1 µs / 1 µs |
| Small, disk allocated | 24.1 MiB, 5,310 files | 24.1 MiB | 7.1 MiB, 1 file | 7.1 MiB |
| Large, ingest / cold get | 10 ms / 25 ms | 43 ms / 20 ms | 80 ms / 39 ms | 83 ms / 40 ms |
| Four writers, same small mix (slowest) | 228 ms | 31 s | 115 ms | 5.2 s |
| Unwritable root | reads all, put fails | reads all | cannot open | cannot open |
| Eight `kill -9` during ingest | 0 corrupt | 0 corrupt | 0 corrupt | 0 corrupt |

The index answered a lookup in 0.2 µs instead of 2 µs, made opening 0.4 ms
slower, and changed nothing else. Syncing every write cost 3–5 ms per object here and buys only
fewer recomputations after a power loss. SQLite is denser, ingests small
objects faster and reads them cold 13 times faster. But it adds a C library
to the compiler, takes one writer at a time (switching a new database to WAL
failed with `database is locked` for two of four writers until it retried),
cannot open its WAL database on an unwritable root, and ingests large
artifacts about 7 times slower. The files won: no new dependency, reads from any
root that can be read, writers that never wait on each other, and garbage
collection that deletes files. Their costs are about four times the disk for
small objects and slow cold reads of many small objects; packfiles (RFC
§15.3) can answer both once a reader exists to measure them. The user chose
the files, without syncing and without an index: the store is a
self-verifying cache, so an object lost to a power loss is a miss.

`DirectoryHost` as merged, with the walk, measured on the same mixes: small
cold ingest 149–266 ms, warm get 29 ms, cold get 0.94 s, large ingest 8–11
ms, and four writers 199–296 ms.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::store_directory
```

### Action cache (CACI-02.4, v1)

An `ActionKey` names a computation, so its result is a lookup entry, not an
object: nothing converts an `ActionKey` to a `ContentId`. A host keeps one
record per action through `ActionHost` (`read_action`, `write_action`), next
to the objects it keeps through `StoreHost`. The record names the action's
result manifest, an `ActionResult`: an ordinary object under a
`ManifestHash` that names every output by its address.
[Action API](../../flick-core/src/ir/identity/action.rs)

```text
result manifest = ["flick:action-result:v1", 1, [[name, output]...]]   // sorted by name, under a ManifestHash
record          = ["flick:action-record:v1", 1, [action, result_manifest]]
```

The manifest holds no action key, so two actions that produce the same
outputs share the manifest and every output, and keep a record each. A
record names its own action, so a record kept under another key answers as
a miss.

- **Publish.** `ContentStore::publish_action(action, outputs)` keeps every
  output, then the manifest, and writes the record last. An interruption at
  any write leaves the earlier record, if any, or none, so a reader sees the
  earlier complete result or a miss. A later complete publication replaces
  the record. Telling two different results of one action apart, which the
  RFC requires of a shared cache, belongs to the remote cache's trust policy.
- **Resolve.** `ContentStore::resolve_action(action)` returns the manifest and
  every output, each verified, or an `ActionError` naming the part that
  missed. A missing or corrupt output is a miss for the whole result, never
  part of one. Every error is a miss: the caller runs the action again.

| `ActionError` | Meaning |
| --- | --- |
| `Unrecorded` | No record for the action |
| `Invalid(Record, _)` | The record does not decode, has another version, or names another action |
| `Invalid(Manifest, _)` | The record names a manifest of another kind, such as a package manifest |
| `Missing(Manifest)`, `Missing(Output(name))` | The store lacks an object the record reaches |
| `Store(part, error)` | The host failed, or held other bytes than the object named |

`DirectoryHost` keeps each record as a file in its own versioned
namespace, beside the objects:

```text
<root>/cas/v1/objects/<first digest byte>/<wire address>
<root>/actions/v1/<first digest byte>/<action key>
```

A record is written the way an object is: staged in its shard directory,
then renamed, without syncing and without an index (RFC Q5). A file longer
than 1 KiB is no record, and a sweep also removes the staging files that
killed publishers of records left. `MemoryHost` keeps records in a map beside
its objects. The action cache needs `native-project`, as the manifests do.

**Eviction.** Records and objects can disappear independently, for example
when a collector removes objects or a user deletes one directory. Each case
is a miss, and running the action again repairs it:

| Gone | `resolve_action` | Running the action again |
| --- | --- | --- |
| The record | `Unrecorded` | Writes the record; the kept outputs and manifest are not written again |
| One output | `Missing(Output(name))` | Writes that output and the record |
| The manifest | `Missing(Manifest)` | Writes the manifest and the record |
| Every object (`cas/`) | `Missing(Manifest)` for every record | Writes the objects and the record of each action that runs |
| Every record (`actions/`) | `Unrecorded` for every action | Writes only records |
| Nothing, but the action's inputs changed | `Unrecorded` for the new key | Writes the new result; the old record still answers the old inputs |

Objects that no record reaches stay until a collector removes them.
Reachability, budgets and leases that keep a collector from removing what a
reader is resolving come with CACI-02.7 and CACI-02.8; corrupt bytes go
to quarantine ([Corruption recovery](#corruption-recovery-caci-026)). Only the VM's `--store` builds and
`--program` runs use the action cache (CACI-08.3). The build cache would be
its next consumer but needs three things first: a store shared across projects (CACI-02.9, which separates
path-dependent actions from machine-independent ones), a collector to take
the place of keeping the newest 16 entries, and objects above the 16 MiB
read ceiling, since an executable may be up to 512 MiB.

The tests run shared cases over both hosts and check:
- reuse and misses for multi-output actions;
- misses when a key changes only an input, the provider, the target or the
  backend component;
- every interruption point of a publication;
- each eviction case;
- a real compilation, whose action is the package manifests of a
  three-package project keyed on the files the compilation reads.

In a debug test build on the machine of the Q5 benchmark, the compilation's
first run took 3.3 s, including loading the standard library. Running the
action again after a change to the base source, the lib version or the app
source took 6–8 ms, and a hit took 0.15–0.22 ms, also after editing a README
the action does not read. Every hit was byte-equal to a clean run at the
same snapshot. The formats are pinned by bytes that the independent encoder
in `tools/semantic-identity` produces.
[Action tests](../../flick-core/src/ir/identity/action_tests.rs)

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::action_tests -- --nocapture
cargo test --locked -p flick-core --lib ir::identity::store
```

### Atomic publication (CACI-02.5)

`DirectoryHost` publishes every object and record the same way:

1. Skip the write if the file already holds these exact bytes.
2. Create a staging file in the destination's own shard directory and lock
   it.
3. Write the bytes, close the file, and rename it over the destination.

`publish_action` puts the outputs, then the result manifest, and renames
the record last. So the file under any name is either absent or the
complete bytes of some publication. A reader verifies whatever it finds.
[Directory host](../../flick-core/src/ir/identity/store_directory.rs)

**Process crash versus machine failure.** Nothing is synced to the disk
(RFC Q5), so the guarantee depends on what fails:

| Platform, filesystem | Process killed (`kill -9`, abort, OOM, `TerminateProcess`) | Machine fails (power loss, kernel panic, OS crash) |
| --- | --- | --- |
| Linux, ext4 | `rename(2)` replaces the name in one step. Every write and rename the process finished stays visible. | Files renamed in during roughly the last 30 s may be missing, empty or short: ext4 commits its journal every 5 s and writes delayed data within about 30 s by default. |
| macOS, APFS | `rename(2)` replaces the name in one step. Every write and rename the process finished stays visible. | Recent files may be missing or hold incomplete data. |
| Windows, NTFS | `fs::rename` replaces the name in one step (`MoveFileExW`, falling back to POSIX semantics through `FileRenameInfoEx`). Every write and rename the process finished stays visible. | NTFS journals only metadata, so recent files may be missing or hold zeros. |

**On every platform:**
- **After a process crash** the reader sees the earlier complete result,
  the new one, or a miss. The killed writer's staging file stays behind. Its
  lock (`flock` on Linux and macOS, `LockFileEx` on Windows) ends with the
  process.
- **After a machine failure** every damaged file is still a miss, never a
  wrong hit:

  | Damage | Reads as |
  | --- | --- |
  | A missing object or record | `Ok(None)`, `Unrecorded` or `Missing` |
  | A short or zeroed object | `Corrupt`: its digest no longer matches its name |
  | A short or zeroed record | `Invalid(Record)` |
  | A record whose objects were lost | `Missing` |

  The next put of the same bytes repairs the file, because step 1 compares
  bytes, not names.
- **Supported filesystems** are the local ones the tests run on in CI:
  ext4, APFS and NTFS. Network filesystems give no rename or lock guarantee
  that the store relies on.

**Peer writers.** Two writers of one address each stage their own file and
both rename. The later rename replaces an identical file, so a reader opens
one whole copy or the other.

Windows refuses to replace a file another process has open without sharing
its deletion, for example a scanner or an indexer. A rename that fails while
the destination already holds these bytes counts as published: a peer
published them. A destination with other bytes fails the put. That happens
for a record that another publication replaced, or for an object damaged by
a machine failure. The caller then computes without the store, and a later
put repairs the file once nothing holds it.

**Restart.** A killed writer can leave two kinds of debris:
- a staging file, torn or whole;
- objects that no record names yet.

`DirectoryHost::sweep` removes a staging file only once it is older than an
hour and no writer holds its lock. It never removes an object. An unnamed
object is a valid object: the next publication of the same result finds its
bytes in place and does not write it again. `flick build --target vm --store`
sweeps the store before it pins, and is the CLI path that restores from it.

**Evidence.** A test-only hook in the store stops a writer at a named point.
Writers run as child processes of the test program, so a kill is a real
process exit:

| Point | Where the writer stops |
| --- | --- |
| `Torn` | Half its bytes are in the locked staging file |
| `Staged` | The staging file is whole and closed but not yet renamed |

Each case runs on Linux, macOS and Windows in the Semantic Identity Vectors
workflow:

| Case | Test |
| --- | --- |
| A writer killed at each point of each of the five files of a publication (three outputs, manifest, record). The store starts with no earlier result or with one. After a restart the action answers the earlier result or `Unrecorded`, and every object reads whole or missing. The next publication answers the new result. | `a_writer_killed_at_each_point_leaves_the_earlier_result_or_a_miss` |
| Two writer processes stage every file of one result and rename each onto the same name together. A reader loops over `get` and `resolve_action` the whole time, and every read it completes is the whole object or result. | `two_writer_processes_race_on_each_address_while_a_reader_loops` |
| A killed writer leaves one whole unnamed object and one torn staging file. A live writer is paused while it holds its staging file's lock, and every staging file is made two hours old. The sweep removes only the killed writer's file. The next publication leaves the whole object unwritten, and the live writer then finishes. | `a_restart_collects_orphans_and_keeps_whole_objects_and_live_writers` |
| A peer's copy is held open at the destination: on Windows without delete sharing, so the rename fails. The put still succeeds. | `a_peer_copy_held_open_at_the_destination_counts_as_published` |
| `flick build --store` after a lost image record, a torn interface and an old staging file: `--program` misses (`FLICK-P012`), and the next build prints the same root, repairs the interface, removes the staging file and runs the program. | `cli::vm_pinned::the_next_build_repairs_what_interrupted_ones_left` |

Temporary mutations show each test catches the fault it guards:
- writing objects in place fails the kill, race and restart tests (the
  reader sees a torn object);
- writing the record before its objects fails all three;
- dropping the staging lock lets the sweep remove the live writer's file;
- dropping the sweep from `flick build --store` leaves the old staging
  file.

**Measurements.** The bytes are now written in two halves so the hook can
stop a writer between them, and the Windows fallback runs only after a
failed rename. Measured in a release build on the Q5 machine, seven rounds
each, against `main` at the same snapshot. Both are within noise:

| Mix | Cold ingest, median | Putting the same objects again |
| --- | --- | --- |
| Small: 5,310 objects of 1.2 KiB | 164–179 ms before, 161–189 ms after | 22 ms both |
| Large: seven artifacts, 27 MiB | 10–11 ms both | 3–4 ms both |

Formats, keys and diagnostics are unchanged, so no compatibility impact.
The model and Lean describe no store, so they are unaffected.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::action_tests::atomic
cargo test --locked -p flick --test cli -- vm_pinned
```

### Corruption recovery (CACI-02.6)

A readable cache entry may hold other bytes than it was saved with: a
changed byte, a file cut short, or another entry's bytes. Each cache checks
an entry before anything uses it, so the damage stays local to that entry,
reads as a miss, and the clean compiler path produces the result again.

| Cache | Check | A damaged entry |
| --- | --- | --- |
| Content store (`DirectoryHost`) | BLAKE3 digest, then the domain and schema of the frame the address names | `StoreError::Corrupt(Digest)` or `Corrupt(Frame(…))`; the file moves to `cas/v1/quarantine` |
| Action records | the record's frame and the action it names | `ActionError::Invalid(Record, …)`; the next publication replaces it |
| Build cache, `.flick/cache/*.entry` | SHA-256 over kind, key and payload (`flick/src/cache/verified.rs`); the files it names are objects of the content store | a miss; the next build replaces it |
| Graphs of checks and outlines of texts (`graphs/`, those of packages in a directory in `package-graphs/`) | the same checksum, kind `module-graph-v1`, keyed by the file name; the values they name are objects of the content store | the modules are checked again; the next run replaces the file |
| Built-in module files (`builtins-*.jsonl`, `.preflight.cbor`, `.ir.cbor`) | the same checksum, a kind each, keyed by the file name | the built-in modules are checked or lowered again and saved anew |
| Plugin call results (`plugins/`) | the same checksum, kind `plugin-result-v1`, keyed by the file name | the plugin is called again |
| Backend descriptors, package answers and file patterns (`descriptors/`, `backends/`) | the same checksum, a kind each, keyed by the component's digest (an answer also by its input) | the component is asked again |
| Digests of tools and runtimes (`stamps/`) | the same checksum, kind `stamp-v1`, keyed by the file they are of | the file is hashed again |

Before this change the module cache and the built-in module files were
read as plain JSON and CBOR. A changed string that still parsed was
compiled: `label = "AAAAMARK"` built as `"BBBBMARK"` after one cached
module was edited, and `Markdown.escape` emitted `&LT;` after the saved IR
of the built-in modules was. The plugin, descriptor, package-answer,
pattern and stamp caches read unchecked files until #2241.

**Quarantine.** `ContentStore::get` verifies the bytes the host returns.
Bytes that are not the object go to `StoreHost::quarantine(id, bad)`, and
the read is a miss either way. `DirectoryHost` renames the file to
`cas/v1/quarantine/<wire address>-<pid>-<n>` and then compares what it
moved with the bytes the read judged:

- The same bytes stay in quarantine. Their stay counts from the move, and
  `sweep` removes them after seven days.
- Other bytes are a peer's replacement that landed between the read and
  the rename. They are published back to the object's place, so a valid
  object never stays in quarantine and nothing is moved twice.
- A missing file was set aside by another reader first.
- On a root the process cannot write, the rename fails. The bytes stay in
  place, and every read misses the same way.

The action record that names a quarantined object stays: it resolves as
`Missing` until the next publication keeps the object again. `MemoryHost`
drops bad bytes, and a host without the operation leaves them.

**Diagnostics.** No new code. `flick run --target vm --store … --program`
fails with `FLICK-P012`, naming the object's place and the classified
reason, and now says to build again:

```text
error[FLICK-P012]: program 01010f01…: output `image.fvm`: the store is corrupt: the bytes do not hash to the requested digest; build it again with `--store`
```

`--timings` lists every entry rejected as damaged, `rejected` in the JSON
event:

```text
Rejected as damaged: store object 01010e01…: the bytes do not hash to the requested digest; set aside
Rejected as damaged: module-graph-v1 graph-…: its checksum does not match: damaged, cut short or another entry
```

**Evidence.**

| Case | Test |
| --- | --- |
| A changed byte, a truncated object and the right digest with another domain or schema read as `Corrupt`, and the next read misses, on both hosts | `store_conformance::conformance` (`a_memory_host_meets_the_conformance_cases`, `a_directory_host_meets_the_conformance_cases`) |
| The bad bytes move to quarantine, stay through a sweep and leave after a week; a put keeps the object again | `store_directory_tests::quarantine::a_read_sets_bad_bytes_aside_for_a_week` |
| A peer's valid replacement caught by the move goes back to its place | `…::a_replacement_caught_by_the_move_goes_back` |
| A reader of bad bytes races a writer that repairs them 200 times: every read is the object or a miss, and the quarantine holds only bad bytes | `…::reads_racing_a_repair_never_hold_the_object` |
| A read-only root keeps the bad bytes in place, and each read misses as corrupt | `…::a_read_only_root_leaves_bad_bytes_in_place` (Unix) |
| CLI: a changed byte, a truncated object and another object's bytes in place of an interface and of the image. `--program` fails with `FLICK-P012` and the hint, the bytes go to quarantine, the next run reports the object missing, and the next `--store` build prints the same root and runs what `flick run --target vm` prints | `cli::vm_pinned::a_damaged_object_misses_until_the_next_build_restores_the_clean_run` |
| CLI: a saved module with a changed string, entries cut short and entries swapped between keys are checked again; the build writes the same JS and the entries are saved anew | `cli::module_store::a_damaged_saved_module_is_checked_again` |
| CLI: each built-in module file with a changed string is rejected, made again, and the emitted `Markdown.js` equals the clean build's | `cli::builtins_cache::damaged::a_damaged_file_of_the_built_in_modules_is_made_again` |

Temporary mutations show what the tests catch:
- the old module reader makes the build emit `BBBBMARK`;
- the old built-in reader makes it emit `&LT;`;
- keeping a peer's replacement in quarantine fails the replacement and
  race tests;
- not restarting the stay at the move lets the sweep remove the bytes at
  once.

**Measurements.** Release builds on the Q5 machine, warm caches, two warm-up
runs, then 15 interleaved rounds per binary. Each binary has its own cache
directory. The baseline is this branch before the checksum on the built-in
files; both binaries have the module-cache checksum. The app has one module
that imports `Markdown`. `.flick` is removed before every run, so each
build reads the built-in modules.

| Median | Before | After |
| --- | --- | --- |
| `flick check`, wall | 23.4 ms | 25.5 ms |
| Reading the built-in interfaces (3.2 MB) | 7.4 ms | 8.6 ms |
| `flick build`, wall | 189.4 ms | 197.9 ms |
| Reading the lowered built-in modules (10.7 MB) | 16.7 ms | 21.1 ms |

The cost is SHA-256 over the files, about 2.5 GB/s here: 2 ms on the
smallest check and 8 ms on a build. A store read adds no hash, since the
store verified every object before this change; only a corrupt read does
more work, the move to quarantine.

**Compatibility.** Saved modules and built-in module files written by
earlier compilers fail the checksum once and are made again. Their names
carry the compiler's fingerprint, so a compiler never reads another's
files anyway. The store layout and its keys are unchanged; `quarantine` is
a new directory beside `objects`, which older compilers ignore. The model
and Lean describe no cache, so they are unaffected.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::
cargo test --locked -p flick --test cli -- vm_pinned module_store builtins_cache::damaged
```

### Remote objects (CACI-10.1)

A store can read from a remote store and send it objects. It stays local
first (D24): without a policy, nothing leaves the machine.

`LayeredHost<L, R>` is a `StoreHost` built from two hosts. The remote is a
`StoreHost` too, so it answers the same typed, immutable object API, and
the conformance cases run over an in-memory remote. flick-core makes no
network calls; the `flick` binary's `HttpHost` talks HTTP.

- **Read.** The local host answers first. On a miss, the remote is asked.
  Its bytes are checked like any read: the digest, the domain and schema
  of the requested address, and the 16 MiB, 1,024-level and
  1,000,000-item ceilings. Only checked bytes are written to the local
  host, by its own staging and rename; a damaged, cut short, oversized or
  misdirected answer is never written. It reads as a miss, and `--timings`
  lists it as `Rejected as damaged: remote object …`. A local host that
  cannot write still serves the checked object.
- **Put.** A put always writes locally. It reaches the remote only for the
  kinds the policy's `upload` lists, and only when the remote answers a
  `HEAD` that it lacks the object, so a warm build sends no bodies. An
  unlisted kind is never named to the remote.
- **Failures.** A remote reports a refusal of one object as
  `PermissionDenied` (HTTP 401, 403) or `InvalidData` (another status, a
  body over the ceiling). That object misses, and the remote stays on. Any
  other failure (refused connection, five-second timeout, broken transfer)
  turns the remote off for the rest of the process, so a run waits for
  one timeout, not one per object, and goes on from local inputs.
  `--timings` lists both as `Remote store: …`. No miss is remembered: the
  next read asks again, so a valid object that arrives later is taken.
- **Records** stay local. An action record maps a key to outputs, and
  accepting one from a remote needs trust evidence first (#1505). Until
  then, `run --program` on a fresh node needs the image's record locally;
  it fetches every object the record and the root name.

**Protocol.** `<endpoint>/<namespace>/cas/v1/objects/<shard>/<wire hex>`:
`GET` reads, `HEAD` asks, `PUT` sends, with the places of a local store,
so a static file server over a store root serves reads. The layout version
in the path is the protocol version. `FLICK_STORE_REMOTE_POLICY` names an
operator JSON file:

| Field | Meaning |
| --- | --- |
| `endpoint` | HTTPS, or HTTP on 127.0.0.1; no credentials, query or fragment; no redirects |
| `namespace` | One path segment of `[A-Za-z0-9._-]` |
| `upload` | Kinds of object to send, as `ContentId::kind` names them; none by default |
| `token_env` | The variable whose value is sent as a bearer token; the file never holds it |

The checks of the URL and the agent are the checked-package replica's.
`--offline` sends nothing either. A policy that does not parse or check is
ignored, and `--timings` says why.

**Peers and VM builds.**

| Case | Result |
| --- | --- |
| A peer with the object | Fetched once, checked, kept locally |
| A peer without it, or with another layout (`cas/v2` only) | 404: a miss; the run reports the object missing |
| A peer with bytes of an unknown schema, another kind or another digest | Rejected before the local store; a miss |
| A peer that refuses (401, 403) | A miss for that object |
| A peer that does not answer | Off after one timeout; local inputs |
| A pinned program of another VM build or profile | No record for this VM; `build it again with --store`, as without a remote |

**Evidence.**

| Case | Test |
| --- | --- |
| Every host case, with a remote and without one | `store_layered_tests::a_layered_host_meets_the_conformance_cases` |
| Fetched once, kept, served with the remote failing | `…::a_missing_object_is_fetched_once_then_served_locally` |
| Truncated, flipped, another object, another kind, another schema: a miss, nothing kept, asked again; then the object arrives | `…::bad_remote_bytes_stay_a_miss_until_the_object_arrives` |
| Refused connection, timeout, other failure: asked once | `…::an_unreachable_remote_is_asked_once` |
| 401/403 and bad statuses: one object misses | `…::a_refused_object_misses_alone` |
| Uploads of listed kinds only, once | `…::puts_reach_the_remote_only_for_the_listed_kinds` |
| CLI: a node with only the records fetches each object once, byte for byte, runs warm without requests, then without the remote, as the clean path prints | `cli::vm_pinned::remote::a_fresh_node_fetches_each_missing_object_once_then_runs_without_the_remote` |
| CLI: a truncated, flipped or misdirected image is a `FLICK-P012` miss listed by `--timings`, then the right bytes run | `…::bad_answers_from_the_remote_leave_a_miss_until_the_object_arrives` |
| CLI: no policy or `--offline` sends no request; a refusing or silent remote still lets a build finish from local inputs | `…::a_local_build_sends_nothing_and_outlasts_a_refusing_or_silent_remote` |
| CLI: a build sends only the listed kinds with a token, sends no body again, and another node runs from the uploads | `…::a_build_uploads_only_the_listed_kinds_for_another_node` |

Temporary mutations each fail a test: promoting without the check, never
turning the remote off, uploading every kind, and reading the policy under
`--offline`.

**Two nodes.** Node A pins; node B holds only A's records. Debug build,
the counting server in Python, one run each:

| Program | Cold | Warm | Remote down | Silent remote | Upload, cold / warm |
| --- | --- | --- | --- | --- | --- |
| Greeter, 50 objects | 50 GET, 47,596 B, 155 ms | none, 96 ms | `FLICK-P012` in 97 ms; from sources it runs | one 5.2 s timeout | 50 HEAD + 50 PUT, 47,596 B / 50 HEAD |
| `Markdown.escape`, 50 objects | 50 GET, 51,614 B, 161 ms | none, 108 ms | `FLICK-P012` in 84 ms; from sources it runs | one 5.3 s timeout | 50 HEAD + 50 PUT, 51,614 B / 50 HEAD |

A run from a full local store takes 97–108 ms; the clean
`flick run --target vm` path prints the same. Without a policy the cost is
one environment lookup. The largest objects of real programs are far below
the ceiling: a VM image of 0.61 MB (`examples/exchange`), a std body of
172.8 KiB.

**Compatibility.** The local layout and keys are unchanged. Older
compilers ignore the policy variable. The model and Lean describe no
store, so they are unaffected.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::store_layered
cargo test --locked -p flick --test cli -- vm_pinned::remote
```

### Pinned code (CACI-10.9)

A node runs one closed definition by its `CodeRef`, the hash of its
recursive code group and its member index, from a store alone.

**Pinning.** `build --target vm --store` makes each value the entry's
module defines and exports an entry point of the program manifest when it
has closed code, so the root's closure check covers its groups. The
entry's image is lowered from `main` and those values, and a second action
per group records it: key `code` (the group), compiler, memory-IR and
profile under `flick:vm-image:v1`; outputs `image.fvm` and `program`, the
manifest it was built in. The build prints `<Module.value> <group>:<member>`
after each root. Values without closed code (anything reaching a host
primitive, such as an IO `main`) stay pinned by their module manifest only.

**Loading** (`flick/src/vm/code.rs`, `load` and `call`, usable without the
CLI) runs nothing until every step passes:

1. the group decodes and the member exists and is a value, not an instance;
2. this store records an image for the group under this VM and profile (a
   record from elsewhere is never trusted; #1505 owns shared records);
3. the recorded program's whole closure resolves and verifies, fetching
   missing objects through the remote store of CACI-10.1;
4. the image exports the value under the interface hash the program pins
   (the canonical export with the closure's module provenance);
5. a fresh `EmbeddedVm` verifies the image (compiler and memory-IR hashes,
   structure, heap, imports) and checks the capabilities the member
   reaches, not `main`'s; then the call runs.

Each load owns its VM, so two loads of one object keep separate heaps and
initialized globals. `--code` runs on the Reference tier; an explicit
Engine tier is refused. Arguments are Flick literals read by the
parameter types; the result prints as one.

**Evidence.** Revision: the PR's head, debug build, Linux.

| Requirement | Test (`flick/tests/cli/vm_pinned/code.rs`) |
| --- | --- |
| An edit gives a new reference; the old one runs its old code after the sources go; an irrelevant edit keeps the reference | `an_old_reference_runs_its_code_after_the_source_names_new_code` |
| Two members of one group give distinct results; member 2 of 2, a root or a cut reference, a wrong arity, a bad literal and an Engine tier run nothing; `--capabilities pure` loads a member whose `main` needs the clock | `a_reference_or_call_the_pinned_code_does_not_take_runs_nothing` |
| Missing bodies stop the load until the next build repairs them; another profile misses with the same reference | `nothing_runs_until_the_whole_closure_and_image_resolve` |
| Another VM's image, or an image with another contract, recorded for the group is refused; two instances of one image keep separate heaps | `an_image_that_breaks_the_pinned_contract_or_vm_is_refused_and_instances_stay_apart` |

Temporary mutations each fail a test: ignoring the contract check, and
loading for `main` instead of the member.

**Measurements** (debug build, median of seven runs; `calc` with four
pinned values):

| Path | Result |
| --- | --- |
| `run --code` from a local store | 102 ms |
| `run --program` (Reference) | 101 ms |
| Clean `flick run --target vm --vm-tier reference` | 327 ms |
| Image size, plain build / with `--store` | 36,020 B / 38,897 B |
| Node B with records only: cold through the remote / warm / remote down | 63 GET, 58,388 B, 168 ms / none, 99 ms / runs, 100 ms |

**Compatibility.** Program roots of projects whose entry modules export
values with closed code change, since those values are now entry points;
older roots still restore. Builds without `--store` emit the same images.
The model and Lean describe no store or loader, so they are unaffected.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick --test cli -- vm_pinned::code
cargo test --locked -p flick --bin flick -- vm::literal
```

## Module manifests (CACI-08.1, v1)

A module manifest binds the source names of one checked module to the typed
objects that define it. Two modules with identical code have separate
manifests, each with its own initialization (D21). A manifest is an immutable
store object under a `ManifestHash`: the frame `["flick:manifest:v1", 1, bytes]`
wraps the canonical manifest `["flick:module-manifest:v1", 1, payload]`.
`build_module_manifest` produces it from the module's checked `Interface`, the
portable `Program` and the program's `SemanticSidecar`, together with every
object it references: contracts, bodies, instance implementations, preambles,
the exposed interface and the source metadata.
[Manifest API](../../flick-core/src/ir/identity/manifest.rs)

```text
payload = [module_identity, interface, exports, declarations, instances,
           initialization, resources, metadata | null]
export = [namespace_tag(0..=2), name, def_id, interface]  // own or re-exported entity
       | [3, host_name, def_id]                           // `@export "name"`
       | [4, path, module_identity]                       // `module M`
declaration = [def_id, interface, body | null]
instance = [instance_id, interface, implementation]
step = [0, def_id] | [1, instance_id] | [2, [binding, ...]]
resource = [0, artifact]                                  // `foreign module inline`
```

References are 36-byte typed addresses: interfaces (domain 3), bodies (4),
instance implementations (6) and artifacts (14). `interface` is the module's
exposed contract, the sidecar's `exposed_interface_hash`, which covers the
exported declarations, support types, instances and suspended positions.
Exports are sorted by tag, then name bytes, declarations by `DefId` and
instances by `InstanceId`. The decoder rejects unsorted or repeated entries,
unknown tags and wrong arities, so every payload it accepts re-encodes to its
own bytes.

| Table | Contents | Taken from |
| --- | --- | --- |
| exports | Every name importers or the host reach: own and re-exported entities with their contracts, re-exported modules and host export names | `Interface.exports`, `Interface.qualifiers`, `Module.exports.host` |
| declarations | Every declaration the module defines, exposed or private, with its contract and, for a value, its local body | Sidecar contracts and bodies |
| instances | Each instance's contract and implementation fingerprint | Sidecar contracts and evidence |
| initialization | The value and instance initializers in the order of the lowered items, then the lexical scopes that ascribed module expressions capture | `Module.items`, `Module.initialization` |
| resources | The exact bytes of each preamble as an artifact, in source order | `Module.preambles` |
| metadata | The module's `SourceMetadata` artifact: spans, documentation, paths | Sidecar metadata |

Loading a module is pure, so the observable order of initialization is the
order in which the backends initialize its items: depth first from the item
order, each item after the items it uses
([`order.rs`](../../flick-backend-support/src/order.rs)). The manifest records
that item order, which together with the bodies determines the schedule. A
reorder that leaves the schedule unchanged still yields a new plan. A lexical
scope keeps its rank but not its source offset, which moves with formatting.

Each downstream reader keys on one of three digests:

| Reader | Digest | Covers | Unchanged by |
| --- | --- | --- | --- |
| Snapshot | `hash`, a `ManifestHash` | Everything, the metadata reference included | — |
| Execution and linking | `semantic_hash`, a `FactHash` of the manifest frame with a null metadata element | Identity, contracts, bodies, instances, initialization, resources | Documentation, spans, paths |
| Importers and other signature-only consumers | `signature_hash`, a `FactHash` of `["flick:module-signature:v1", 1, [module, interface, exports]]` | The exposed contract and every exported name | The above, private declarations and bodies |

A documentation-only edit thus moves the metadata reference and the
`ManifestHash`, every semantic reference and both projections stay equal, and
a consumer keyed by the signature reuses its result. `export` and `lookup`
resolve a source name to its entry, and `materialize` reads every reference
from a `ContentStore`. A missing object is `ManifestError::Dangling` with its
place in the manifest, such as `declarations[1].body`, and an object the store
cannot read or verify is `ManifestError::Store` at its place.

A module with an item that has no canonical identity yet has no manifest: a
value without a v1 body, such as a definition with class constraints, a
destructuring definition or a foreign definition. `build_module_manifest`
returns `ManifestError::Unsupported` with the item, and the module keeps the
compiler's ordinary path. Package manifests (below) are built on module
manifests; no compiler or CLI path writes or reads either yet. The program and
build manifests (CACI-08.3–08.4) and materialization for whole-program
backends (CACI-08.5) build on them.
[Manifest tests](../../flick-core/src/ir/identity/manifest_tests.rs)

The golden fixture [`corpus-v1-manifests.json`](../../tests/semantic-identity/corpus-v1-manifests.json)
holds an annotated module, its manifest as a readable CBOR AST, the manifest
after a documentation-only edit and the preamble artifact both reference.
Both manifests carry their semantic and signature digests: `verify_vectors.py`
derives them from the manifest bytes alone, and the Rust test rebuilds both
manifests from the fixture's source.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::manifest_tests
python3 tools/semantic-identity/verify_vectors.py
```

## Package manifests (CACI-08.2, v1)

A package manifest pins the contents of one resolved package while its name,
version and lineage stay what the lock resolves. It is a store object under a
`ManifestHash` (tag 15) whose bytes are the frame
`["flick:package-manifest:v1", 1, payload]`, so the address protocol and the
existing vectors are unchanged.
[Package API](../../flick-core/src/ir/identity/package.rs)

```text
payload = [identity | null, semantics, modules, dependencies, plugins, foreign]
identity = [name, version, lineage]        // lineage: "local" | "git+<url>?tag=…" | "url+<url>"
semantics = [1, ir_version, interface_version]
module = [module_name, module_manifest]    // sorted by name
dependency = [name, package_snapshot]      // sorted by name
plugin = [id, version, sha256, api_minimum, api_maximum_exclusive]  // sorted by id
foreign = [0, module, specifier, artifact] // present: the library's bytes
        | [1, module, specifier]           // absent when the manifest was built
        | [2, name]                        // a system library, not shipped
```

A manifest has two digests:

| Digest | Covers | Who uses it |
| --- | --- | --- |
| Snapshot, `hash`, a `ManifestHash` | Everything, the identity included | Dependents (each `dependencies` entry), locks and caches pin a package by it, and `reconstruct_package` reads a package back from it |
| Root, `root`, a `FactHash` of the frame with a null identity | The contents: modules, the snapshots of the dependencies, plugins, foreign libraries and the semantic profile | Telling whether two packages hold the same contents: identical files from two lineages share a root, and a changed dependency, plugin or library moves it |

Because a dependency is pinned by its snapshot, a consumer's root covers the
exact resolved graph beneath it, lineages included. A documentation edit in a
module moves that module's `ManifestHash` and so the package's snapshot and
root; a consumer keyed on execution semantics reads the module manifests'
`semantic_hash` instead.

- **Identity.** The name is the dependency's name, the version is what
  `flick.lock` pins or the package's `[package]` version, and the lineage is
  the lock's source key without its commit. A path dependency, the project
  itself and a git or url source on the local filesystem are `local`, so no
  checkout path enters: moving a path dependency keeps both digests. A
  package without a version has no manifest.
- **Semantic profile.** `[1, flick_ir::VERSION, IFACE_VERSION]`, the versions
  the package cache already keys saved modules on. It is its own versioned
  field, so a later input is profile version 2, not a new meaning for version
  1. The checked configuration (lint thresholds, solver limits) is left out:
  it decides which programs are accepted, not what an accepted one means,
  and the module manifests already pin what checking produced. The toolchain
  build belongs to the build manifest.
- **Plugins.** Each `[package] vm-plugin` by its `vm-plugin.json` pin: id,
  version, the component's SHA-256 and the `flick:vm-plugin` range. A
  declared VM plugin without a readable pin leaves its package without a
  manifest.
- **Foreign libraries.** `ForeignResource::resolve` follows the VM's loader:
  a specifier starting `./` or `../` is a file beside its module, with the
  platform's library extension when it has none. A present file is pinned by
  its bytes, published as an artifact, so roots differ per platform; a
  missing one is an explicit absent entry, whose root differs from the
  present case, and linking still reports the missing library; any other
  name is a system library, recorded by name only. A module with foreign
  definitions has no module manifest yet, so a package with C bindings has
  no package manifest until those definitions get a canonical form.

`project::package_manifests` builds the manifest of every library of
`[dependencies]` and of the project when it has `[package]`, dependencies
first, from a materialized compilation. A package lists the modules the
compilation checked of it. `reconstruct_package` reads a snapshot back from a
`ContentStore` alone: the package and module manifests, every object they
reference, the present libraries and, the same way, every dependency. A
missing object is `PackageError::Dangling` with the package and its place,
such as `modules[Lib]`, and a module manifest named as a package is a frame
error. Program manifests (CACI-08.3) are their first consumer, through
`flick build --target vm --store`.
[Package tests](../../flick-core/src/ir/identity/package_tests.rs)

The golden fixture [`corpus-v1-packages.json`](../../tests/semantic-identity/corpus-v1-packages.json)
holds a fetched package as a readable CBOR AST, the same contents as a local
package and the library artifact the present entry references. The verifier
derives the root from the manifest bytes alone; both packages share it.

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test --locked -p flick-core --lib ir::identity::package_tests -- --nocapture
python3 tools/semantic-identity/verify_vectors.py
```

## Program manifests (CACI-08.3, v1)

A program manifest pins a whole program from its entry points: the snapshot
of each package it loads, the manifest of each of its modules in the order
they initialize and each entry point. It is a store object under a
`ManifestHash` (tag 15) whose bytes are the frame
`["flick:program-manifest:v1", 1, payload]`; its address is the program's
root.
[Program API](../../flick-core/src/ir/identity/program.rs)

```text
payload = [semantics, packages, modules, entrypoints]
semantics = [1, ir_version, interface_version]   // as in a package manifest
package = [name, package_snapshot]               // sorted by name
module = [module_name, module_manifest]          // initialization order
entry = [module, name, def_id, [code_group, member] | null]  // sorted by module, name
```

- **Entry points.** An entry is its module, its exported value and that
  value's `DefId`, plus its `CodeRef` when the closed code has one. The RFC's
  `entrypoints: Vec<CodeRef>` cannot pin a `main` that calls a builtin such as
  `Platform.stdout_line`: a definition reaching code without a canonical body
  is withheld from closed code (D08), so its entry has no `CodeRef`. The
  module manifest of the entry's module pins its body either way.
- **Initialization order.** Each module comes after the modules it imports,
  starting from the entries' modules, then the rest in compilation order.
  The order is part of the root.
- **One snapshot per module.** A module listed under one address and pinned
  by its package under another is `ProgramError::Mixed`, so a root never
  mixes two versions of a package.
- **What the root leaves out.** Builtins and standard library natives have no
  store object; the semantic profile and, for an image, the VM toolchain in
  the image's action key pin them. Build options belong to the build manifest
  (CACI-08.4).

`project::program_manifest` builds the manifest from one materialized
compilation, on top of `project::package_manifests` (CACI-08.2) for the
packages and `build_module_manifest` (CACI-08.1) for a module no package
pins. `publish_program` stores the objects, checks the whole closure and
only then stores the root. `resolve_program` reads a root back from a
`ContentStore` alone: every package through `reconstruct_package`, every
module manifest with every object it references, the entry exports and the
code groups each entry's code reaches. The first failure in that fixed order
is the result, so a broken closure gives the same error for any store
contents and fill order:

| Failure | Error |
| --- | --- |
| A package snapshot, or something it reaches, is missing | `Package { name, error: PackageError::Dangling { package, location, id } }`, naming the package that lacks it, such as `lib`'s `dependencies[base]` |
| A module manifest or one of its objects is missing | `Dangling { place: Module(..), id }` or `Module { module, error }` |
| A code group is missing | `Dangling { place: Code(group), id }` |
| An object of another kind: a module manifest named as a package, a package snapshot named as a module, a package snapshot named as a root | `Package { error: Manifest(..) }`, `Module { .. }` or `Manifest(..)`, the frame's domain error |
| A module pinned apart from its package | `Mixed { module, program, package }` |
| An entry its module does not export | `Entry { module, name }` |

Errors print an address as the 72 hexadecimal digits of its wire form, the
name of its object file in a directory store.

### Restoring and running an old program

`flick build --target vm --store DIR` pins each entry's program into the
directory store `DIR` and publishes its `.fvm` image as an action result
(CACI-02.4) under the provider `flick:vm-image:v1`, keyed on the root, the
VM's `compiler_hash` and `memory_ir_hash` and the profile. It prints
`<entry> <root>`. `flick run --target vm --store DIR --program ROOT` resolves
the root, then the image's action, then verifies the image the way every
`.fvm` load does and runs it on the selected tier. The checkout is not read.
[CLI](../../flick/src/vm/pin.rs)

Pinning needs `[package]`: package origins need a root package name. A
build with `--store` bypasses the build cache, which returns before
emission. The image stays a cached result, not part of the root: a later VM
build that cannot read an old image misses and asks for a rebuild with
`--store`, and the root still names the same program.

The identity layer had a gap this closed: a sidecar pruned its provenance to
the modules the IR names, and IR types erase effect rows, so a module whose
export names `Host.Console` only in its signature had no module manifest.
Contract building now records every module whose provenance it reads,
re-exported entities and modules included.

### State of modules that share code

Two modules with the same source share their body objects in the store, but
each has its own module manifest, its own `DefId`s and its own initialization
entry. The VM keys a global by its name, not by its initializer's code, so
two globals whose initializers are the same `CodeId` each run that code and
hold their own value; a fresh run of the same image bytes starts from fresh
state. No VM change was needed, so the reference model and Lean are
unaffected; restoring a program is equality of bytes, which the store
already checks.

### Evidence

| Acceptance | Test |
| --- | --- |
| Restore an old program after repointing and deleting its sources, and observe its original output | `program_tests::a_program_restores_from_its_root_and_store_after_its_sources_change_and_go`, `cli::vm_pinned::an_old_pinned_program_runs_from_its_store_after_its_sources_go` (every tier) |
| A missing transitive dependency or an object of another kind is one reproducible error | `program_tests::broken::*`, `cli::vm_pinned::a_store_missing_part_of_a_closure_runs_nothing` |
| Two modules from the same code initialize apart and keep their own state | `program_tests::shared::modules_with_the_same_code_share_its_objects_and_initialize_apart`, `flick-vm` test `shared_code_instances` (every tier, `Ref` cells) |

The restore test prints the closure it reached, by kind, for the base → lib →
app fixture, the root aside: 6 manifests (3 package, 3 module), 6
interfaces, 3 bodies, 3 code groups and 3 artifacts.

Measured with a debug `flick` on the two-module `[package]` app of the CLI
test, std 0.3.0, three runs each:

| Path | Time |
| --- | --- |
| Clean: `flick run --target vm` from source | 570 ms |
| Clean: `flick build --target vm`, build cache warm | 22 ms |
| Pin, empty store (cold) | 600 ms |
| Pin, store already holding the closure (warm) | 580 ms |
| Restore and run: `flick run --store --program` | 78 ms |

The store held 55 objects, 49,080 bytes. Edits and their roots:

| Edit | Root |
| --- | --- |
| Rebuild, README added | same |
| `greeting`'s body | new |
| `main`'s body | new |
| A comment line in a module | new: module manifests pin source spans |
| `[package] version` | new |
| `--profile release` | same root; the image action misses until built with that profile |

```sh
export FLICK_STD_PATH="$PWD/packages/std"
cargo test -p flick-core --lib ir::identity::program_tests -- --nocapture
cargo test -p flick --test cli vm_pinned
cargo test -p flick-vm --test shared_code_instances
```

## Rewrite tasks and claims (v1)

An optimizer experiment and a proof about a replacement both have to say what
they looked at. Two frames in `flick-core/src/ir/identity/rewrite.rs` do:

- A `RewriteTask`, `"flick:rewrite-task:v1"`, is fixed before the search. Its
  address is a `ManifestHash`.
- A `RewriteClaim`, `"flick:rewrite-claim:v1"`, is one replacement for the
  region of one task. Its address is an `ActionKey`.

| Field of a task | What it fixes |
| - | - |
| semantics | The version of the IR and of checked interfaces |
| mode | `Optimize` keeps the region when nothing better is found; `Synthesize` has nothing to keep |
| profile | The name and version of the [profile](../formal/rewrites.md) the region is admitted to |
| obligation | That the replacement equals the region, or the digest of the contract it has to meet |
| place | The code group of the definition, and the path to the region |
| region | The expression, and the code it names |
| interfaces | The digest of what each module of the program declares |
| registry | The version of the [registry](../formal/rewrite-catalog.md) that admits the rules |
| rules | Each rule a proof may use, in one version |
| grammar, feasibility | Which replacements may be formed and which may be taken, each a name, a version and its numbers |
| budget | How much logical work the search may do |
| target | Backend, digest of its component, environment, build profile and options |

An expression is addressed as a function of the locals it reads, so the names of
the locals do not matter. Its `BodyHash` holds the names of the definitions and
instances, and the list next to it their closed groups in the same order. An edit
behind any number of calls therefore leaves the body alone and changes the list,
and so does an exchange of two bodies. An expression that reaches a function of
the host has no closed code, and so no task.

A proof by cases reads all constructors of a type, and a body with a wildcard
does not name them. So the task also has the `interfaces` digest. It is coarse: an
edit of any declaration in the program changes it, while an edit of a body does
not.

A reader accepts at most 1 MiB, 65,536 items and a depth of 8, and the writer
refuses what the reader would. Tables are sorted by name, and a name is not empty.

The key of a claim says which question was asked. It is no answer: an answer found
under it has to be a [proof](../formal/rewrites.md#7-the-stored-proof) that is
checked again, whose address is a `ProofHash`. The two types do not convert into each other.
