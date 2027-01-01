# Read-only checked package replicas

A project can reuse checked interfaces and portable IR for locked source
packages. The operator distributes a digest of a trusted builder's catalog
through a separate channel. The replica serves immutable objects and the
catalog bytes. It has no write access to the reader's cache.

Set `FLICK_PACKAGE_CACHE_POLICY` to an absolute path controlled by the
operator. The CLI reads this policy once per invocation.

```json
{
  "endpoint": "https://cache.example.org/flick/production",
  "namespace": "production",
  "builder": "release-ci",
  "catalog_sha256": "<64 lowercase hexadecimal digits>"
}
```

## Publish a catalog

1. Build the projects selected for publication with one Flick binary and a
   dedicated, empty `XDG_CACHE_HOME`. Use locked, immutable dependencies.
   A bundle includes package source text, documentation, interfaces and IR.
   Select only packages intended for that replica's readers.
2. Collect the `action` and `objects` fields from the trusted builder's
   `flick/packages/*.json` records whose action starts with `locked-v1-`. Path
   dependencies and their transitive clients are local. The objects are the
   files of the builder's content store, under `flick/cas/v1/objects/`.
3. Publish those files at the same places under the endpoint:
   `cas/v1/objects/<two digits>/<object>`, where the two digits are the ninth and
   the tenth of the object's name. A static file server over the builder's cache
   directory serves them. Publish `catalog.json` last, with the SHA-256 of the
   compiler executable. The reader accepts UTF-8 JSON with this shape.

```json
{
  "protocol": "flick-checked-package-catalog-v2",
  "namespace": "production",
  "builder": "release-ci",
  "compiler_sha256": "<SHA-256 of the binary used by the builder>",
  "entries": [
    {
      "action": "locked-v1-<64 lowercase hexadecimal digits>",
      "objects": ["<72 lowercase hexadecimal digits>"]
    }
  ]
}
```

4. Obtain the SHA-256 of these exact catalog bytes from the trusted build
   and distribute it with the namespace and builder identity in the local
   policy. Update the pin when the builder authorizes a different catalog.

An object is named by its [address in the store](user-cache.md): four bytes of
protocol, algorithm, kind and schema, then the BLAKE3 digest of its bytes. The
v1 action hashes labeled, length-framed inputs, including the compiler and
stdlib salt, schema versions, checker settings, package identity and
transitive package actions. The loader recomputes them from the current
dependency graph before asking for a result. Selecting another lockfile
revision or dependency branch requires its own mapping.

## Decisions at the consumer

| Observation | Result |
| --- | --- |
| Local build, no replica policy | Use the ordinary local cache. No request goes to a replica. |
| Matching catalog pin, namespace, builder, compiler, action and object | Decode the checked package and atomically promote it into the policy-scoped cache. |
| Valid object with no permitted action | Check from source. |
| Different catalog, namespace, builder, compiler or protocol | Discard the mapping and use local inputs. |
| Invalid object digest, name or path of a module | Discard the object and check from source. |
| Missing object, denied response, timeout or redirect | Use local inputs. |
| Offline | Perform local reads for the current policy. |

The supported payload is the compiler's checked-package bundle. JS, Go and
VM builds consume its portable IR and materialize their own target output.
Executable files, platform-specific outputs and remote tool invocations
are outside this protocol. The HTTPS reader accepts at most 1 MiB of
catalog, 32 objects for a package and 16 MiB per object, with a five-second
request timeout.
Each request carries `User-Agent: flick/<version>`, the version of the CLI.
Plain HTTP is available on IPv4 loopback for local replication tests.

The CLI fixture `checked_package_replica_requires_a_pinned_compatible_action`
builds a producer package, serves its catalog and object over loopback and
runs the consuming project in fresh processes. It exercises admission,
offline reuse, issuer scope, a changed catalog pin and a changed package
revision against clean output.
