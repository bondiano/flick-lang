# HTTP Contract Compatibility Checker (`tools/http-compat`)

Checks a released baseline contract (`--base`) against a candidate contract
(`--candidate`) in both independent deployment directions:

- `old_client -> new_server`: an already-open client talking to the candidate server
- `new_client -> old_server`: a newly deployed client talking to the rolled-back baseline server

Requests, successful responses (`2xx`), and typed errors (`4xx`/`5xx`) are
evaluated separately, with provider and consumer roles swapped between requests
and responses.

## Usage

```sh
node tools/http-compat/cli.mjs check \
  --base <project-dir|openapi.json> \
  --candidate <project-dir|openapi.json> \
  --api <Module.api> \
  --out target/http-compat-report.json \
  [--waiver waiver.json]
```

Run the pinned fixture and runtime-decoder verification suite:

```sh
just http-compat
```

## Tooling Pin and Configuration

- **Diff engine:** `oasdiff` **1.38.0**
- **Configuration:** [`oasdiff-config.json`](./oasdiff-config.json)
- **Command:** `oasdiff changelog --format json --level INFO --case-insensitive-headers=true --match-inline-refs=true --allow-external-refs=false <client-spec> <server-spec>`

Every report records the exact `oasdiff` version, command flags, artifact
SHA-256 digests (`artifactDigest` and `sourceDigest`), Git revisions, and known
tool limitations.

## Why Flick Layers a Schema-Aware Evaluator over `oasdiff`

`oasdiff` assumes open JSON decoders and open error handling by default, which
diverges from Flick's strict closed decoders:

1. **Closed response decoders (`additionalProperties: false`):** `oasdiff`
   reports `response-required-property-added` and
   `response-optional-property-added` as `INFO`. A closed Flick client decoder
   rejects extra keys (`<field>: an unknown key`), even in dual-write payloads
   containing both old and new spellings. `analyze.mjs` resolves the consumer's
   schema (through `#/components/schemas/...`, `properties`, `items`, and
   `anyOf`/`oneOf`) and classifies added response properties as `breaking` when
   the consumer sets `additionalProperties: false`, or `compatible` when the
   consumer uses `ignore_extra_fields`.
2. **Closed request decoders:** `oasdiff` reports `request-property-removed` as
   `WARN` without inspecting `additionalProperties: false`. `analyze.mjs` checks
   the receiving server's request schema: closed servers reject the extra key
   with `400` (`breaking`), while `ignore_extra_fields` servers ignore it
   (`compatible`).
3. **Typed errors:** `oasdiff` reports `response-non-success-status-added` as
   `INFO`. Flick `HttpApi` clients decode declared typed errors exhaustively, so
   adding any non-`400` typed error status breaks `old_client -> new_server`.
4. **Query and header parameters:** OpenAPI 3.1 flattens parameter codecs into
   parameter arrays without a container `additionalProperties` keyword. Flick
   servers always ignore extra request headers (`compatible`), whereas endpoints
   with a query codec decode query parameters strictly by default.
5. **Unexportable codecs:** Strict export (`flick schema export --target openapi-3.1`)
   refuses codecs without an exact wire schema (`Codec.transform_result`,
   `Codec.transform_effect`, `Schema.opaque`, `Schema.unknown`, `Codec.check`,
   custom `refined type`, `Json.json`) with `FLICK-D008`.

## Fail-Closed CI Policy for `unknown`

Compatibility is **never** silently granted when a contract cannot be exported
strictly or contains a bare unconstrained `{}` / `true` schema:

| Exit code | Report `verdict` | `waived` | Meaning |
| - | - | - | - |
| `0` | `"compatible"` | `false` | Both directions compatible, zero unknowns |
| `1` | `"breaking"` | `false` | At least one breaking finding in either direction |
| `2` | `"unknown"` | `false` | Strict export refusal (`FLICK-D008`) or bare `{}` schema without an active waiver |
| `0` | `"unknown"` | `true` | Zero breaking findings and every unknown item matched by an active, non-expired `--waiver` |

### Waiver Format

A waiver must name an `id`, `owner`, `reason`, an ISO expiration date
(`YYYY-MM-DD`, checked against UTC today), and a non-empty `match` selector
(`path`, `operationId`, `route`, `method`, `api`, or `code`). Expired or
unmatched waivers fail closed with exit code `2`.

```json
{
  "waivers": [
    {
      "id": "WAIVER-001",
      "match": {
        "path": "tags.list.success",
        "api": "Fixture.Api.api"
      },
      "owner": "api-team",
      "reason": "Temporary transform_result codec verified by runtime HTTP suite until v2 migration.",
      "expires": "2027-06-01"
    }
  ]
}
```
