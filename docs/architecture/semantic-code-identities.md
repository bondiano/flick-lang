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
