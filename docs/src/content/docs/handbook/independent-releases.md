---
title: Independent client and server releases
description: Evolve a typed Flick HTTP API without synchronized deploys, hold a declared rollback floor, and keep already-open browser tabs working across upgrades and rollbacks.
---

A browser tab can stay open for hours or days across deployments. Never assume
old tabs disappeared when a new bundle shipped: during every rollout and every
rollback, live traffic mixes client and server builds from different releases.

This chapter documents the independent-release contract, migration order,
rollback floor, retirement gate, and repeatable CI evidence for
[`examples/conduit`](https://github.com/bondiano/flick-lang/tree/main/examples/conduit)
(a Go `HttpApi` server and a browser SPA sharing one typed Flick contract). For
endpoint declarations and strict OpenAPI 3.1 export, see
[Typed HTTP APIs](../../reference/http-api/) and [Schemas](../../reference/schema/).

## Why a breaking rename cannot ship in either simple order

Flick's derived JSON codecs are closed by default (`additionalProperties: false`
in the exported OpenAPI 3.1 contract). A closed consumer rejects **both** a
missing required key and an unknown extra key (`<field>: an unknown key`).

Renaming `GET /api/tags` from `{ tags : List String }` (`v1`) to
`{ items : List String }` (`v2-breaking`) breaks both simple deployment orders:

| Order | Pair | Direction | Failure |
| - | - | - | - |
| Server first | `(v1, v2-breaking)` | `old_client -> new_server` | Closed `v1` tab decodes `{"items": [...]}` and fails (`items: an unknown key`, `tags: a missing key`). |
| Client first | `(v2-breaking, v1)` | `new_client -> old_server` | `v2-breaking` client decodes `{"tags": [...]}` and fails (`tags: an unknown key`, `items: a missing key`). |
| Dual-write on same route | `(v1, v1-dual-write)` | `old_client -> new_server` | Closed `v1` tab decodes `{"tags": [...], "items": [...]}` and still fails (`items: an unknown key`). |

Dual-write on `GET /api/tags` only works if every already-deployed consumer had
opted into `ignore_extra_fields` before the rename. Against closed `v1` clients,
the transition must use a bounded additive boundary such as a separate versioned
route (`GET /api/v2/tags`).

## Bounded transition contract (`v2-bridge`)

During the expand phase, keep `GET /api/tags` (`TagsBody`) byte-for-byte
unchanged and introduce `GET /api/v2/tags` (`TagsV2Body`) beside it:

```flick
import HttpApi
import Codec

type alias TagsBody = { tags : List String }
  deriving Schema

type alias TagsV2Body = { items : List String }
  deriving Schema

tags : HttpApi.Endpoint "tags" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsBody)
let tags =
  HttpApi.endpoint HttpApi.Get "/tags" (Record.label : Record.Label "tags")
    |> HttpApi.with_success 200 (Codec.json TagsBody.schema)

tags_v2 : HttpApi.Endpoint "tags_v2" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsV2Body)
let tags_v2 =
  HttpApi.endpoint HttpApi.Get "/v2/tags" (Record.label : Record.Label "tags_v2")
    |> HttpApi.with_success 200 (Codec.json TagsV2Body.schema)
```

In Conduit, `Conduit/Api.fl` groups both endpoints under `deriving HttpApi` and
`Conduit/Server/Routes.fl` mounts them under `/api` (`HttpApi.Mount.under "/api"`):
already-open `v1` tabs keep calling `GET /api/tags` and receiving
`{"tags": [...]}`, while `v2-client` tabs call `GET /api/v2/tags` and receive
`{"items": [...]}`.

## Supported client and server pair matrix

Every release artifact is compiled in isolation from unmodified sources,
indexed in `manifest.json` by SHA-256 digest, and verified before launch by
`examples/conduit/compat/verify-manifest.mjs`.

| Client build | Server build | Direction checked | Tags route & wire body | Static `http-compat` verdict | Live Chromium + Go result | Supported |
| - | - | - | - | - | - | - |
| `v1` | `v1` | baseline | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, tags render | Yes (baseline) |
| `v2-breaking` | `v2-breaking` | synchronized | `GET /api/tags` -> `{"items": [...]}` | `compatible` | `200`, tags render | No (requires lockstep deploy) |
| `v1` | `v2-breaking` | `old_client -> new_server` | `GET /api/tags` -> `{"items": [...]}` | `breaking` | `200`, closed decode error | No (blocked) |
| `v2-breaking` | `v1` | `new_client -> old_server` | `GET /api/tags` -> `{"tags": [...]}` | `breaking` | `200`, closed decode error | No (blocked) |
| `v1` | `v2-bridge` | `old_client -> new_server` | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, open `v1` tab works without reload | Yes (expand phase) |
| `v1` | `v2.1-bridge` | `old_client -> new_server` | `GET /api/tags` -> `{"tags": [...]}` | `compatible` | `200`, open `v1` tab works without reload | Yes (bridge window) |
| `v2-client` | `v2-bridge` | `new_client -> old_server` | `GET /api/v2/tags` -> `{"items": [...]}` | `compatible` | `200`, `v2-client` works (rollback floor) | Yes (declared rollback floor) |
| `v2-client` | `v2.1-bridge` | forward | `GET /api/v2/tags` -> `{"items": [...]}` | `compatible` | `200`, `v2-client` renders `items` | Yes (current release) |
| `v2-client` | `v1` | past-floor rollback | `GET /api/v2/tags` -> `404` | `breaking` (`api-path-removed-without-deprecation`) | `404`, tags fail to load | No (below rollback floor) |

## Release order and declared rollback floor

Ship the schema change in four strictly ordered phases:

1. **Baseline (`v1`).** Both client and server speak `GET /api/tags -> { tags }`.
2. **Server expand (`v2-bridge`).** Deploy `server-v2-bridge` first while static
   client assets stay on `v1`. Already-open `v1` tabs continue issuing requests
   against `server-v2-bridge` with zero reload.
3. **Client cutover (`v2-client`) and subsequent server releases (`v2.1-bridge`).**
   Deploy `v2-client` so newly opened tabs call `GET /api/v2/tags -> { items }`.
   Already-open `v1` tabs continue calling `GET /api/tags -> { tags }` against
   `v2-bridge` and `v2.1-bridge`.
4. **Deprecate and contract (`/api/tags`).** Remove `GET /api/tags` only after
   the retirement gate below is satisfied.

### Declared rollback floor: `v2-bridge`

Once `v2-client` has been served to users, **`v2-bridge` is the hard server
rollback floor**:

- Rolling the server back from `v2.1-bridge` to `v2-bridge` keeps **both**
  `v2-client` tabs (`GET /api/v2/tags`) and lingering `v1` tabs (`GET /api/tags`)
  functioning without reloading either tab.
- Rolling the server back past `v2-bridge` to `v1` while any `v2-client` tab is
  alive breaks `v2-client` immediately with HTTP `404` on `GET /api/v2/tags`
  (`api-path-removed-without-deprecation`).
- If an emergency requires rolling all the way back to `server-v1`, roll the
  frontend back to `v1` first and wait for all `v2-client` tabs to drain before
  switching API traffic to `server-v1`.

## Retiring the old wire format (`GET /api/tags`)

Never retire a legacy route on a fixed short timer or right after deploying the
new frontend bundle — pinned, backgrounded, and laptop-suspended browser tabs
keep executing the previously loaded JavaScript bundle until reloaded or closed.

Retire `GET /api/tags` only when **all** of these conditions hold:

1. `v2-client` is the active deployed frontend and `v1` static assets are no
   longer served to new loads (including CDN edge caches).
2. Production access logs or metrics observe **zero** requests to `GET /api/tags`
   continuously for a window longer than the maximum browser tab TTL / session
   lifetime plus the maximum CDN and browser cache TTL.
3. The legacy endpoint is first marked deprecated in the OpenAPI contract with
   `HttpApi.deprecate`, and the candidate removal is checked with
   `tools/http-compat` against the live client contract (`v2-client`):

```flick
# import HttpApi
# import Codec
# type alias TagsBody = { tags : List String }
#   deriving Schema
#
legacy_tags : HttpApi.Endpoint "tags" (HttpApi.Request Unit Unit Unit Unit ->{r; none} TagsBody)
let legacy_tags =
  HttpApi.endpoint HttpApi.Get "/tags" (Record.label : Record.Label "tags")
    |> HttpApi.with_success 200 (Codec.json TagsBody.schema)
    |> HttpApi.deprecate
```

## Stop-the-line triggers

Halt the release immediately if any gate reports a failure:

| Signal | Exit code / check | Required action |
| - | - | - |
| `tools/http-compat` returns `verdict: "breaking"` in a required direction | exit `1` | Stop rollout. Inspect the reported `direction`, `method`, `route`, `status`, `field`, `rule`, and `minimalExchange`; switch to a bounded expand/contract transition. |
| `tools/http-compat` returns `verdict: "unknown"` (`waived: false`) | exit `2` | Stop rollout (fail-closed). Strict export refused an opaque/custom codec (`FLICK-D008`), encountered a bare `{}` schema, or a waiver expired or did not match. Replace the codec with an exportable schema or add a time-bounded, owned `--waiver` verified by runtime tests. |
| `verify-manifest.mjs` reports a SHA-256, size, or untracked-file mismatch | non-zero | Stop rollout. Rebuild isolated immutable release artifacts cleanly; never run compatibility checks against mutated or shared build directories. |
| Browser matrix (`run-matrix.mjs`) or live migration/rollback suite (`run-migration.mjs`) fails or disagrees with `http-compat` | non-zero | Stop rollout. Investigate wire payload, closed decoder issues, or proxy routing trace before shipping. |
| Evidence redaction check (`assertNoSecretLeak`) triggers | non-zero | Stop job and scrub the offending field before retaining or uploading any artifact. |

## Repeatable CI invocation and retained evidence

Run the full suite — bidirectional contract checks (`tools/http-compat`), the
4-pair browser/Go compatibility matrix, and all four live migration/rollback
scenarios over a same-origin reverse proxy and isolated Docker PostgreSQL — with
one command:

```sh
CHROMIUM=$(which chromium) just conduit-compat
```

If Playwright's managed Chromium is installed (`pnpm -C examples/conduit/client exec playwright install chromium`),
omit `CHROMIUM`:

```sh
just conduit-compat
```

For fast contract-only checks during development (pinned `oasdiff 1.38.0` and
real JS/Go Flick decoder tests, no Docker or browser):

```sh
just http-compat
```

To compare any two exported OpenAPI 3.1 contracts or Flick projects directly:

```sh
node tools/http-compat/cli.mjs check \
  --base path/to/released-openapi.json \
  --candidate path/to/candidate-openapi.json \
  --out target/http-compat-report.json
```

### CI job and sanitized artifact retention

The `conduit-compat` job wired in `.github/workflows/ci.yml`
(`.github/workflows/conduit-compat.yml`) installs pinned `oasdiff 1.38.0`
(verified by SHA-256), runs `just conduit-compat`, and uploads the
`conduit-compat-evidence` artifact on every non-cancelled run:

- `examples/conduit/.compat-artifacts/evidence.json` — unified release-evidence
  bundle combining immutable release SHA-256 digests, all bidirectional
  `tools/http-compat` results (including blocked `v1 <-> v2-breaking`, blocked
  dual-write `{ tags, items }`, expand-phase `v1 -> v2-bridge`, rollback floor
  `v2-bridge <-> v2.1-bridge`, and blocked past-floor `v2-client -> v1`), the
  4-pair matrix summary, and the live two-tab migration/rollback traces with
  zero-reload assertions.
- `examples/conduit/.compat-artifacts/matrix-report.json` — full per-pair
  browser/Go compatibility telemetry across `GET /api/tags`, request bodies,
  and typed errors (`401`, `422`).
- `examples/conduit/.compat-artifacts/manifest.json` — SHA-256 inventory of
  every immutable server binary, OpenAPI document, and client bundle.
- `examples/conduit/.compat-artifacts/http-compat/` — raw JSON reports from
  `tools/http-compat/cli.mjs` preserving minimal reproducing exchanges for both
  successful and blocked transitions.

Every retained file uses synthetic test data and passes fail-closed redaction
(`redactHeaders`, `redactPayload`, and `assertNoSecretLeak` in
`examples/conduit/compat/common.mjs`), scrubbing `Authorization`, `token`,
`password`, `JWT_SECRET`, cookies, and JWT-shaped strings before writing to
disk so retained evidence never carries live credentials or customer payloads.
