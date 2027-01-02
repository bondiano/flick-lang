# Backend component contract (0.1.0)

The public backend ABI is the separate
[`flick:backend` WIT world](../../flick-backend/wit/backend.wit). It exports
`describe`, `check-target` and `generate`. It imports `inputs.read`, which
accepts an opaque id from the request's content-addressed manifest, and, if it
wants to, [`spans`](#optional-spans), which gives nothing back.
`flick:plugin` hooks have a different purpose and ABI.

The native `flick_backend::Backend` trait uses records generated from this
WIT. It supports development and parity checks, rather than a separately
supported Rust plugin ABI. A backend component can be implemented in any
language that implements this world.

## Status

This is an initial 0.x contract and validation library. It explicitly keeps
`flick:backend@0.1.0` and portable IR `0.28.0` on `0.x` rather than freezing
IR 1.0; see the [ABI and IR stability decision](stability.md) for the complete
list of resolved and outstanding semantic prerequisites. Ordinary JS/TS and Go
`build/run/dev/test/inspect` select the distributed `flick/js` or `flick/go`
component by default. The official emitters in `backends/js`, `backends/go`
and `backends/wasm` consume portable IR independently of `flick-core`.
The Wasm emitter builds compiler plugins for the `flick:plugin` world.
External backends implement the same backend world out of tree. The contract probes exercise both `PerModule` and `WholeProgram`
modes with IR and plain data without `Compilation` or `Settings`. The
distributed components are checked against their Rust/WIT sources; real
release-binary tests require component selection for build/run/test. The native
trait remains a development and parity interface.

The optional `flick-backend/host` feature executes this world using the
same Wasmtime configuration and compiled-code cache as the plugin host.
The literal third-party fixture exercises it as an actual WASM component.
A loaded component checks the complete request backend pin before preparing
inputs in both `check-target` and direct `generate` calls. A matching id and
version with another component digest is rejected. The driver checks the
host's loaded pin before snapshotting any input, even when that input is
unavailable; a mismatch remains a P013 diagnostic with no reader calls.
The CLI supports [explicit pinned package selection](registry.md) through
this world for `build`, `run`, `dev`, `test` and `inspect --emit output`.
Projects without a pin select the shipped `flick/js` component by default.
Selecting Go uses `flick/go`. A `wasm/*` environment uses `flick/wasm`.
Each backend declares its own CLI and `[target.<name>]` options in
`descriptor.options` (`option-descriptor`: `parameter`, `default`,
`implicit-value`, `choices`, `verbs`), along with target metadata
(`launch-runtimes`, `host-tools`, `projections`,
`stages-by-class-option`, `foreign-extension`, `foreign-suffixes`,
`handled-services`, `foreign-adapters`, `type-form-attributes`, and `value-abi`), cached by component digest in
`<store>/descriptors/<sha256>.cbor` so `--help` never reaches the network.
`projections` names the frontend projections a backend consumes (such as
`flick.javascript@0.2.0`, `flick.typescript@0.2.0`, `flick.go@0.1.0`, or
`flick.interface@0.1.0` for own and built-in module interface side inputs).
`foreign-adapters` (`adapter-word`: `name`, `args`, `repeatable`, `doc`) and
`type-form-attributes` (`type-form-attribute`: `name`, `doc`) let each backend
declare its own foreign adapter words (such as JS `this`, `cancel signal`,
`variadic`, Go `cancel context`, or custom `callback <fn> data <user_data>`)
and foreign type-form attributes (such as `@ts` or `@go`) without hardcoding
them in the compiler core; the handshake rejects collisions with core contract
words (`arity`, `catch`, `retention`, `nullable`, `optional`, `reviewed`,
`owned`) or core compiler attributes.
`value-abi` (`value-abi`: `abi`, `opaque-type`, `catch-error-type`,
`catch-lang-item`, `entries` of `value-abi-entry` with `conversion`
(`none`/`copy`/`view`) and `direction` (`in`/`out`/`both`), `unsupported` of
`value-abi-refusal`, `fallback-reason`, and `admits-copied-data`) lets each
backend publish its versioned value-ABI table keyed by lang item, structural
type constructor (`tuple`, `function`) and elements a host reaches in place
(`range`, `writer`, `lease`). The handshake (`validate_value_abi`)
rejects malformed semver versions, duplicate or unknown keys, and `"record"` /
`"adt"` entries (records and ADTs have no stable layout across backends). The
type checker validates every direct `foreign` declaration and selected `@native`
override against `descriptor.value-abi`, refusing unsupported types or
directions with `FLICK-F013` and surfacing the backend's reason at the binding
span while admitting opaque nominal handles through `opaque-type`. Package
manifests (`[package.abi]`) and `BuildRequest.foreign` (`foreign-binding.abi`)
carry the ABI identifier and version; any mismatch between package/request and
backend reports `FLICK-F014` rather than silently issuing a foreign call.
`TargetRequest.runtime-abis` names `flickrt` and the primitive kernel,
`flick.kernel` at the version of `flick-backend-support/src/kernel/manifest.txt`;
a descriptor declares the `runtime-abis` ranges it implements, and the
handshake refuses a request outside them before `check-target`
([the primitive kernel](../src/content/docs/reference/kernel.md)).
Resolved active options arrive in `TargetRequest.options` as `option.<name>`
entries alongside `command` (`check`, `build`, `run`, `dev`, `test` or `inspect`) and,
for `inspect`, `inspect.module`. `BuildRequest.declared-dependencies` carries
the target package dependencies declared by the project so each backend derives
internal runtime/bridge settings itself. Host tool execution (`flick/src/backends/tools.rs`,
gated by `[tools]` grants), atomic publication (`flick/src/publish.rs`), and the
browser component loader (`docs/src/playground/backend-component.ts` and
`backend.worker.ts`) are integrated; accepting a graph in `validate_result` does
not execute it or establish that a tool's arguments access only declared files;
execution runs under the host tool adapter below.

## Input boundary

A `BuildRequest` carries these independent facts:

| Data | Owner and representation |
| --- | --- |
| API, IR and language versions | Host; explicit handshake ranges in the descriptor |
| Backend selection | Project pin: id, version and SHA-256 of component bytes |
| Environment | Backend plus host/platform (`js/browser`, `js/node`, `go/native`, or a `[host]` package), resolved active `tags`, and optional `host-package` |
| Runtime ABI and toolchain pins | Host/project; independent of backend API and IR |
| Portable program | Versioned CBOR `flick_ir::Program`, holding the project's modules and the built-in modules they reach (and every built-in module under `--declarations`), including declared lang items |
| Compilation mode | Whole program, or explicit module root with the surrounding graph and external interfaces |
| Module layout and package ownership | Plain module metadata; external modules always carry declared interface side inputs; own and built-in modules carry interface side inputs (`InputKind::Interface`) only when the descriptor declares `flick.interface@0.1.0` in `projections` (and `interface: None` otherwise, while compiler-owned `.iface` build artifacts are still emitted) |
| Sources | Same order as `Program.files`; UTF-8 content input and byte line index |
| Entry/test roots and runners | Explicit symbols and entry names |
| Foreign bindings | Resolved specifier, ABI and declared content inputs |
| Inline foreign code | Module preambles (`name: none`) and inline binding expressions (`name: some(...)`) with exact source spans in `BuildRequest.inline-foreign` |
| Host exports | Top-level `@export "name"` entries (`host-export`: host `name`, `symbol`, and attribute `span`) in `BuildRequest.exports` |
| Header projection | Optional `header-request` (`enabled`, optional `format`) in `BuildRequest.headers` |
| Checker projections | Module, named schema/version and content input |
| Package targets and root handlers | Environments rather than backend names alone |
| Remaining dependencies | Content-addressed resources and lockfiles in the input manifest |

The driver requires every declared input to be available and snapshots and
verifies its size and digest once per generation before preflight, including
inputs the backend never reads. It bounds the complete serialized request once
per generation before calling the guest, including the inline program,
options and zero-byte input declarations; for a host-built `ProgramView`
(`generate_program`), the driver validates the program before encoding
`request.program` so the host does not decode its own CBOR bytes, then checks
the serialized request bound immediately after encoding. Own and built-in module interfaces
are included in the request only when the backend's descriptor declares
`flick.interface@0.1.0` in `projections`; `flick/js`, `flick/go`, and
`flick/wasm` omit it and receive `interface: None` for own and built-in modules
(external modules still require an explicit interface input, and own `.iface`
artifacts are still published by the compiler). When a backend declares
`flick.interface@0.1.0`, built-in interfaces and their digests are serialized
once per process. Missing content rejects the request: a fallback result must
not become cacheable under a key that would also describe the content once
available.
Runtime dependency pins require a package and a valid SHA-256 in both the
request and result; request membership alone does not validate a pin.
The complete module layout is checked for portable paths and collisions in
both compilation modes. In `PerModule` mode, `module_root` must be present and
name an `Own` module in `request.modules`, and no artifact or step output may
collide with another `Own` or `External` module's declared `output` path. In
`WholeProgram` mode, `module_root` must be absent, and no artifact or step
output may collide with an `External` module's declared `output` path. Module
package ownership must match the IR, and entry, test, host-export and
root-handler module references stay inside the closed graph.
Every item and nested expression span must fit the supplied UTF-8 source.
Source aliases share one retained input buffer and line index during validation.

Programs carry the capabilities of their storage instructions in
`TargetRequest.required-capabilities` at version `0.1.0`. The host checks these
against the program and the descriptor before generation. They are those of the
modules the program runs (`Program::storage_requirements`): every module of its
own, each lang item's module, and each built-in module, which the host marks
`Module.builtin` (IR 0.23), that a module it runs refers to by a global or a
dictionary, directly or through other built-ins. The host and request
validation share that rule, so `Local.Array`, a built-in every program carries,
demands `storage.local` only of a program that calls it. JS, Go and the counted VM advertise
`storage.local`, `storage.confined`, `storage.exclusive`, `storage.borrow`, and
`storage.atomic` (for private atomic-slot allocation and per-slot `Load` on `Local`,
`Confined`, and `Exclusive` handles). `Shared` storage, atomic RMW/stores,
`storage.publication`, and `storage.transfer` require explicit profile support.
Allocation requires both the owner's capability and those of the declared slots.
A reached function of `Module.exports.no_alloc` requires `memory.no-alloc`: the
backend confirms that the code it generates for that function, with all it calls,
allocates nothing from entry to return, and refuses with `FLICK-T145` otherwise.
Direct WebAssembly advertises it, and so does the VM, whose Engine checks the
prepared bytecode; JS and Go do not.
The reserved IR type namespace `$storage` preserves the qualified handle and
slot modes through the existing type pool and substitutions. A generic
`Local s a` can forward its handle. Substituting a mutable record for `a`
preserves the local owner and installs the record’s slot layout. Field access
requires that concrete layout. Structural
projection of a handle is invalid. The operands of a store are its receiver
and new value, in that evaluation order.

An atomic `FetchAdd` is one read-modify-write instruction. Its memory order
survives serialization, as do the success and failure orders of a comparison.
`Observe` returns the opaque identity of a publication. `ComparePublish`
takes this witness before the replacement payload, so an equal-valued
republication can invalidate the comparison.

Consumers of 0.21 IR recompile from source for the new minor version. IR
0.22.0 adds `LangItem.package`: the official package that provides a role,
none for a role of the language. A backend recognizes an item by its role,
module and name as before.

IR 0.26.0 adds version 1 memory requests to `StorageExpr.evidence`.
The operation names its owner and field. A result refers to the allocated
payload, a field to receiver zero, an element to receiver zero and index one,
and a snapshot to the initialized contents of receiver zero. All operands
are evaluated once. Bounds and physical facts still need runtime checks.
A request describes a requirement. It never grants access to a device.

The compiler records access rights on the checked local array primitives.
A producer can attach a location, power-of-two alignment, fixed-width wire
layout and stride, a particular device and direction, or allocation freedom.
`required` contributes to the backend handshake. `preferred` can be ignored.
The original operation supplies ordinary read or write access. `native/wasm32`
advertises `memory.linear`, the other native targets `memory.alignment` and the
stack of the host, and the targets that confirm `memory.no-alloc` are named above.
None of the standard backends advertises memory
that only a device has, such as `memory.internal-ram`. A mandatory request for what
the backend does not advertise fails at the introducing source span.
A backend adding support must validate the exact values, profile and operation
in both `check-target` and `generate`. No implicit copy or allocation is permitted.

The compiler validates the version, range, access and owner, protects requests
across plugin transformations and includes both lists in body identities.
Interface schema 52 records each value’s requests, including those of its helpers. Specialized code keeps
region substitution consistent and VM memory IR records the request at the
lowered instruction. The descriptor and compiler versions participate in cache
identity. Rebuild packages and backend components compiled for IR 0.25.
The WIT backend ABI remains at 0.1.0.

IR 0.27.0 adds `Constraint.quantified`: the binders and premises of a quantified
constraint, so that `ConstructorDecl.constraints` describes a dictionary a
constructor holds for `forall vars. premises => head` (one dictionary per constraint,
as before).

IR 0.28.0 adds the optional `inline` of `ItemKind::Value`: `prefer`, `always`
or `never` for a function written with `@inline`, `@inline always` or
`@inline never`, absent for one without a hint. Every copy specialization
makes of a function keeps its hint, and a selected `@native` binding, lowered
to a `Foreign`, has none. A reader takes a missing field as no hint and
rejects any other value as malformed. The hint is advice for an optimizer and
changes no semantics; a backend may ignore it. Rebuild backend components
compiled for IR 0.27 or earlier.

In IR 0.28.0, `Program` carries quantified superclass dictionary terms (`Dict::Lambda` and `Dict::Apply`), host-named exports (`Module.exports.host`:
`Vec<HostExport>` for `@export "name"` on top-level functions, also surfaced on
`BuildRequest.exports` alongside `BuildRequest.headers`), fixed-width numeric types (`Int8`, `Int16`,
`Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32`) as first-class `Lang`,
`Num`, and `Lit` variants alongside inline foreign bindings and preambles and the
checker's layout-relevant types (`IrType`:
named type applications, type variables, staged functions, tuples, closed and
open record rows, higher-rank `forall` schemes and packed-module existentials)
shared behind `Arc` in memory and interned in a top-level `types` table on the
wire. Each module records its data, error and opaque-alias type declarations
(`Module.types`), inline foreign preambles (`Module.preambles`: `Vec<InlineCode>`),
constructor field types (`ConstructorDecl` and
`Constructor.{fields, type_args}` including record labels and GADT existentials,
constraints and result indices), binder types (`let`, parameters, pattern
variables, `Var`, `Each`), function result types, and instantiation `type_args`
on polymorphic globals, constructors and methods. Each `ItemKind::Foreign`
declaration carries its binding (`Binding::Module`, `Binding::Global`, or
`Binding::Inline(InlineCode)`) and core contract metadata (`nullable`, `optional`,
`owned`, `callbacks`, and since 0.18.0 `retention`: `call`, `owner`, or absent
when the signature needs no line) alongside backend-declared adapter words
(`Adapter.words`: `BackendAdapter { name, args, span }`) validated by the active
backend in `check-target` (including during `flick check` and editor analysis with
`command = "check"`) and `generate`. Backends validate inline foreign text and
map syntax errors back to the `.fl` source span with `FLICK-F011`. Effect, service and region
rows are omitted because no value layout depends on them. `flick_ir::validate`
checks type well-formedness, type argument counts and annotation agreement
with the terms they describe, while permitting erased paths where optional type
annotations are omitted. UI metadata and complete effect analyses are still not
implied by receiving a `Program`. A consumer that needs an extra projection
must require its declared schema and refuse missing or incompatible data. It
cannot call the checker through this world. Layout-aware backends compute
monomorphic data, record and tuple layouts from `Program` and a target
`PrimitiveTable` through the shared `flick-backend-support::layout` library
without storing layout facts in value-ABI tables.

The CLI supplies `flick.typescript@0.2.0` as CBOR of the WIT
`typescript-module-projection` record. Each logical module contains every
physical file produced by `Typing::prepare`, including lexical prefixes.
Each file identifies its physical module and output path, with declarations,
export annotations, imports and imported module names. Annotation entries
are sorted by key. The earlier `0.1.0` contract probe used a single
`typescript-projection`; consumers must check the schema version before
decoding. These plain data records do not change the world's function
signatures. The checker and projection rules remain shared.

The CLI also supplies `flick.javascript@0.2.0`, CBOR of
`javascript-projection`. It records builtin-name classification (including
own modules replacing builtin names), independently of role or output path,
exported value names, entry names with
the defining module and pure/effect classification, and every physical file's
output path. The paths that source maps name come once, in the shared input
`javascript/source-paths` (CBOR of `javascript-source-paths`), indexed by
`Program.files`: each is the path of a source from the output directory, which
the component turns into one from the directory of the source map, or a name
that all source maps use as it is. Entry validation
and P026 spans use the same frontend function as the native development
adapter. Source byte offsets and line starts remain in the source manifest;
the component calculates UTF-16 columns from declared source bytes. These
records add no checker or host-path lookup callback to the world.

`backends/js` implements the world through its `guest` feature. Its actual
component is built without WASI by `just js-component`. Native/WASM parity
covers JS/TS and both profiles; explicit package selection exercises the
common CLI, and the browser playground runs the same pinned `component.wasm`
through an isolated Web Worker (`docs/src/playground/backend.worker.ts`) with
WebCrypto SHA-256 verification and no imports but `inputs` and `spans`. The component
calculates release ABI and invokes the same portable optimizer with
`Program.lang`. See [measurements.md](measurements.md) for per-stage native
component cache-hit and cache-miss attribution.

`just js-component` remaps checkout, registry and standard-library source
paths to canonical roots. The Rust root uses the pinned compiler's full
commit hash, so installing `rust-src` does not change embedded panic paths.
`just update-component js` refreshes the distributed bytes and SHA together;
`just check-component js` requires exact bytes and the matching identity pin.

The host prepares `.d.ts` and Promise facades with the same projection
implementation as the native baseline and reserves their output paths.
JavaScript output alone requires no TypeScript source projection. Its foreign
metadata still includes type-only imports needed by shared declarations.
`option.runtime` selects `effect` or `rt` from the effective project/CLI settings;
`backends/js` computes its internal `EffectBridge` from `BuildRequest.declared-dependencies`
rather than receiving a JS-specific option from the host.
`Launch` carries `runtime-arguments` (passed to the launch runtime before the
artifact, such as `--enable-source-maps` or `--import` for DevTools) and
`environment` variables, both authorized by host policy (`Policy::authorize_launch`)
before acceptance and again before process launch. The site playground executes
the same pinned `flick/js` component (`backends/js/package/component.wasm`) inside
an isolated browser Web Worker (`docs/src/playground/backend.worker.ts`) via
`docs/src/playground/backend-component.ts`, verifying the component SHA-256 via
WebCrypto and refusing every import but `inputs` and `spans` before
instantiation, while `flick-wasm` stays decoupled from `flick-backend-js` on
`wasm32` and validates `BuildResult` through `flick_backend::validate_result`.
Real-project cache-hit and cache-miss stage attribution measurements are tracked
in [measurements.md](measurements.md).

`flick.javascript-ffi@0.1.0` foreign bindings carry original and host-resolved
specifiers. Library files use the existing shipping checks, are retained as
compiler-owned outputs and have content-addressed `foreign` inputs. Each
library binding conservatively references the shipped input set of all
libraries in the compilation, including files from unrelated libraries. This
compilation-wide granularity is an over-approximation, not a per-binding
dependency proof; the explicit foreign binding records still resolve each
module and specifier separately.
Ordinary package imports remain imports; this does not yet provide complete
npm dependency pinning or Go foreign inputs.

Future changes to memory or execution semantics need a coordinated IR
version, independently of this backend package version; see
[stability.md](stability.md).

`check-target` receives the complete request, so unsupported operations can
be refused with source spans before generation. Static handshake precedes
that call. Descriptor capabilities and the preflight response must agree.
Structural IR validation does not establish semantic equivalence; official
backends also require the language conformance corpus.

`flick check` and the editor validate JS and Go foreign adapters in-process.
For Wasm and third-party backends they call `check-target` with
`command = "check"` when a project has a foreign item, foreign preamble or
host export. A descriptor declaring `flick.check-target@0.1.0` requests this
check for every project. The Wasm seed receives the same program construction
used by the build so it can check reachable standard-library bodies and WIT
exports. Third-party components receive the project's modules and entries.

## Output boundary

A `BuildResult` contains binary artifacts, diagnostics, runtime dependencies,
launch descriptions and a DAG of toolchain steps. Artifact ids, input ids,
step ids and step-output ids have one namespace. Paths are relative portable
paths; aliases, traversal, duplicate paths and file/directory collisions are
rejected, including collisions with outputs reserved by the shared compiler.
`.iface` and shared declarations stay under compiler ownership.
Unicode filenames remain supported. Collision checks conservatively combine
canonical normalization, Unicode case folding and uppercase aliases, and
Windows device names include the reserved superscript-digit forms.
Collision keys also account for HFS+ ignorable formatting characters,
including aliases of compiler-owned files and directory/file prefixes.
Console aliases are also reserved. Path components fit 255 UTF-8 bytes and
255 decomposed UTF-16 units so they can be staged on the supported filesystems.
DOS-short-name-shaped components are refused so automatic NTFS aliases
cannot redirect an artifact to another output or a compiler-owned file.
Launch identity is `(kind, name)`: a run and a test may share a name;
duplicates within one kind are rejected.

Step outputs must name their producer as a direct dependency when consumed.
The validator sorts the graph; input order need not be topological. Tool
versions and digests must match both the request and actual project policy.
The host executes approved steps; a guest receives no process API. A backend
may return a finished binary executable directly or ask a pinned host tool to
produce one. Merely building or publishing it does not execute it; launching
is an explicit host action.

### Host tools and their authority

The project grants tools, not the backend: `[tools]` in `flick.toml` lists,
for each backend id or plugin package, the tools its steps may run, as
`"flick/go" = ["go"]`. The official components get no exception. A step
whose tool is not granted is `FLICK-P051` before any step runs. A launch
runtime, Node for `flick run`, needs no grant; its pin is still checked.

The host knows each tool through an adapter (`flick/src/backends/tools.rs`):
`node`, `go` and `pnpm`. It finds the first executable on `PATH`, hashes it and
refuses a digest that differs from the pin before the candidate ever runs,
then queries the version with the adapter's own command. Only granted tools
and `descriptor.launch-runtimes` appear in `BuildRequest.toolchains`. For contributed commands, tools
granted in `[tools]` that are absent on `PATH` appear in `invocation.tools`
with empty `version` and `sha256` so a backend can distinguish a missing tool
(`FLICK-P016`) from an ungranted one (`FLICK-P051`), and the host refuses any
step that tries to execute an unpinned entry. Before each step the host
hashes the executable again, so a binary replaced during the build fails
its step. The grant is the authorization of arguments: the host does not
parse a tool's command line. An adapter decides which variables a step
inherits (the home, cache, temporary and proxy variables, for `go` its
module settings, and for `pnpm` its registry/store settings), which variables
are pinned on every run (for `pnpm`, disabling Corepack/package-manager
self-downloads), and which it may set (`GOFLAGS`, `GOTOOLCHAIN`,
`CGO_ENABLED`); every other variable is cleared.

Each step runs in a fresh directory beside the output directory, at the
same depth, so relative paths resolve as they do from the output. The
directory holds only the step's declared inputs: artifacts and earlier
outputs at their paths, side inputs at `.flick-inputs/<id>`. Afterwards
the host reads back only the declared outputs. Each must be a regular file.
The host applies the publication limit of 256 MiB per declared executable
and 32 MiB per other file. Artifacts returned directly by the component
remain limited to 32 MiB each, including executables. An oversized tool
output, a symlink, a directory, a missing output or a failing exit is
`FLICK-P050`. On a failing exit the diagnostic includes the end of the tool's
output. Undeclared files are dropped with the directory. Step outputs join
the build's artifacts. The build cache reuses them under a key covering the
request, component, tool and runtime pins and every input. A changed input,
component or tool runs the steps again.

Cancellation reaches every part: SIGINT or SIGTERM, once backend work has
begun, cancels the guest call through the engine epoch, the input snapshot,
and the running tool. Each tool runs in its own process group, which gets
SIGTERM and, two seconds later, SIGKILL, so what the tool started ends too.
When a tool exits, whatever it left running in its group is killed, so no
descendant writes into a step directory or holds the tool's output open.
Off Unix there are no process groups: cancellation ends the tool itself,
and a descendant it started may outlive it.

Diagnostic spans address the supplied UTF-8 source bytes, including boundary
checks. Each referenced source is loaded and UTF-8-validated once per
diagnostic validation pass, even when many diagnostics reference it.
Payload, total serialization, file, step, diagnostic and string limits
are host limits. A failure rejects the whole generation. The generation
driver performs no artifact writes; publication is the host's.

The driver validates all of this before returning a `Generated` value. Its
cache key includes the complete ordered request, component digest, options,
environment, profile, runtime/tool pins and every side-input digest. Cache
eligibility requires two equal complete results. The host asks for the second
only for a result it may store, and runs both `generate` calls at once, each
in a fresh store of the same compiled component over one snapshot of the
inputs. It waits for both, validates both and compares them; when both fail,
it reports the first call's error, and a cancellation stops both. An
unchecked generation has no cache key; a detected difference is an error. Cache loading must revalidate
the result against the current host policy. This is eligibility for caching
generation results; final tool outputs need their own reproducibility check.

The native CLI's file boundary and internal CBOR cache retain byte payloads
and artifact kinds, including executable permissions on Unix. The complete
output set is checked for portable paths, collisions and size limits before
writing or restoring files, including IR dumps, test runners, Go executables
and schema AOT results. Cache reuse checks destinations before reading them.
The host-selected project/directory prefix is resolved consistently for
publication and manifest ownership. Output roots and their ancestor traversal
below that trusted prefix must be ordinary directories;
explicit external output directories remain supported using canonical paths.
Existing output symlinks cannot redirect writes; Unix destinations with multiple
hard links are refused before writes or executable-mode changes. Stale-file lists
and manifest cleanup cannot delete through a symlink parent. Relative recorded
directories cannot contain parent traversal; the host records external directories
as normalized absolute paths. Current and stale outputs cannot be portable aliases. Cleanup validates every recorded
path before deleting any file. IR dumps are recorded for clean and stay outside
the ordinary build cache. Text emit hooks see
source/declaration/metadata text while opaque object, executable and resource
artifacts retain their bytes.

### Commands

Both the backend world and the plugin world export `flick:command/command`
(`flick-backend/wit/deps/command`, copied to `flick-plugin/wit/deps`; a test
keeps the two identical). First-party `std` also contributes commands natively
on the same contract (including `schema export`), always available in memory
without component loading or descriptor cache files. A command declares its
parameters, the files the host reads for it, the paths its steps read in place,
the paths it writes and its style; it returns a plan of files and steps
(`tool` or `run-flick`) or answers session requests.

The host validates the entire plan against the descriptor before any step
executes (`FLICK-P055`):

- `tool` steps run with the executor above under the contributor's `[tools]`
  grant, linking each step's `reads` into its directory. A step with
  `in-place = true` instead runs directly in the project root after the plan's
  files are published (used by backend package managers such as `pnpm`); it
  forbids `inputs`, `reads`, `resume`, and editor previews, requires every
  output prefix to be declared in `descriptor.writes`, and still enforces tool
  digest rechecks and environment-variable authorization.
- `run-flick` steps (`run-flick-step`) overlay zero or more in-memory
  `flick-module` sources on `$sources` without writing to the project tree or
  the disk module cache, compile `entry`, emit into an isolated temporary
  generation, and execute through the project's selected backend
  (`LaunchKind::Run`). No contributor `[tools]` grant is needed for
  `run-flick`; only the selected backend's own grants apply (for example,
  `"flick/go" = ["go"]` on Go, and none on `flick/js`). Captured stdout goes to
  `output` (handed to `resume` when set, otherwise published under
  `descriptor.writes`). Upfront validation enforces valid Flick module names,
  unique step ids and overlay module names, file/byte/string limits, valid
  output paths, and `origin` spans within `invocation.inputs`. Compiler
  diagnostics inside synthetic overlay modules anchor to `origin`, and runtime
  failures, timeouts, or oversized stdout report `FLICK-P061`.

Steps execute sequentially in declared order, with step outputs handed to
`resume` when the plan asks for it, and the files of every plan published in
one transaction under the project's root. Help reads in-memory `std` and
descriptors cached by component digest, never a component.

The same interface also exports `templates` (`list<template-descriptor>`) and
`scaffold` (`template-request -> result<plan, list<diagnostic>>`) for
`flick new` and `flick init`. Template plans must be pure file plans (no
`tool` or `run-flick` `steps`, `resume`, or `needs`, and valid output paths
within the target directory; violations are refused with `FLICK-P055` before
creating files), and are published atomically. See
[Contributed commands](../src/content/docs/reference/commands.md).

### Package discovery and dependency verbs

The backend world exports `package-files: func() -> list<string>` and
`packages: func(files: list<project-file>, dependencies: list<dependency>, options: list<option-value>) -> packages`.
The host knows nothing of any target ecosystem's package manager or manifest
layout:

- `package-files` returns glob patterns relative to the project root (for
  example `["package.json", "node_modules/*/package.json", "node_modules/@*/*/package.json"]`
  for `flick/js`, or `[]` for `flick/go`). The host caches the pattern list by
  component digest so projects matching none of them do not even instantiate
  the backend component.
- `packages` receives matched files (with canonical paths so the backend can
  follow symlinks and ancestor resolution), the transitive closure of
  `[target.<name>.dependencies]` for this backend, and host options (such as
  `root`, `runtime`, `verify`, `check-runtime`, `packages`, or `inspect=doctor`).
  If the backend needs additional files (for example ancestor manifests in a
  hoisted package graph), it returns their paths in `needs`; the host verifies
  each basename matches a declared pattern, rejects duplicates and `..`,
  reads them, and calls `packages` again (up to 128 rounds and 16,384 files).
- The final `packages` record returns the project `name` and `version`,
  `declared` dependency names, Flick `sources` (`package-root`), `runtime`
  dependency graphs (which the host content-hashes while skipping `graph.skip`
  directories and `.git`), build-cache `inputs`, and `diagnostics` (for
  example `P032`/`P040`/`P034` on `[target.<name>.dependencies]`, `P015` on
  runtime contracts, or structured `flick doctor` lines).
- Backends (and not plugins) may also implement the delegated core verbs
  (`install`, `add`, `remove`, `update`, `deps`, `pack`, `doctor`, `run-client`,
  `dev-client`) as `plan` commands without triggering `FLICK-P054` (and omitted
  from the contributed commands section of `--help`). `flick` handles Flick
  `[dependencies]` and `flick.lock` first, then delegates the target part with
  `invocation.dependencies`. If the selected backend does not declare the
  requested dependency verb (for example `flick add pkg` under `flick/go`),
  `flick` reports `FLICK-P063` (exit code `2`) naming the backend and suggesting
  `--path`, `--git`, or `--url`.
- Implementing `pack` (`style = Style::Plan`, `writes = [".flick/pack"]`) is
  optional: core `flick pack` owns the deterministic Flick source tarball
  (written whenever `[package]` is declared), `FLICK-P024` (`todo`/`echo`)
  enforcement, and the public API-diff warning. Backends that omit `pack` (such
  as `flick/go`) run a target-aware frontend check without invoking any host
  tool and produce only the Flick source tarball. When a backend declares
  `pack`, core runs a release build into `.flick/pack/dist/`, verifies emitted
  `.iface` files (`FLICK-P020`), creates `.flick/pack/out/`, and passes
  host-context options filtered to the parameters declared by the backend's
  `pack` descriptor (`kind`, `has-package`, `entry`, `runner`, `file`,
  `option`). Any regular files written under `.flick/pack/out/` (directly via
  `plan.files` or by a validated `Step::Tool`) are moved into `--out-dir` (or
  `<out-dir>/<target-short>/` when a filename collides with the Flick source
  tarball).
- `doctor` plans must be strictly read-only
  (no `files`, `steps`, `resume`, or `needs`; violations are refused with
  `FLICK-P055`), reporting check lines via `plan.diagnostics` using codes
  `"doctor-ok"`, `"doctor-fail"`, and `"doctor-note"` with message format
  `"<what>\n<detail>"` (`plan.stdout` is ignored; any `"doctor-fail"` line fails
  `flick doctor` with `FLICK-P015`, exit code `2`). `run-client` and `dev-client` handle client
  entries (`target = "client"`) via `in-place` tool steps; if a backend does not
  declare them, `flick` reports `FLICK-P067` (exit code `2`).

### Atomic publication

A build publishes its files, the removal of stale ones and the project's
output manifest as one transaction (`flick/src/publish.rs`). The files are
staged in `<out>/.flick-publish/`, which no artifact may name; a journal
records the paths; earlier files move into the journal and staged ones into
place, each by a rename on the output's filesystem. A marker file is the
commit point. A failure before it moves every earlier file back; after it,
the manifest is written and the journal removed. A publication that a crash
interrupted is finished or undone by the next one into that directory, which
takes a lock in the cache so two processes never publish into one output at
once. Unchanged files are not rewritten. Host tools that make files from the
build itself, the native Go executable and schema AOT, run on a copy beside
the output, so their results join the same transaction.

The guarantee covers failures and crashes, not readers: a process reading
the output during the commit can see some files new and others old. It does
not cover files the build does not own: they are never moved.

## Native component host

`host::WasmBackend` verifies the component SHA-256 before compilation and its
descriptor's id and version before accepting requests. Incompatible backend
imports are rejected from the compiled component's actual import types.
Compiled code is retained by digest and engine, with Wasmtime's disk cache
available for later processes, and linked once per compiled component
(`BackendPre`). Every operation creates a fresh store and instance from it;
mutable guest state is never cached between operations, except among the
[units](#optional-emission-in-units) of one build.

The CLI reads and loads a component only when a build calls it. Its
descriptor comes from the descriptor cache by the pinned digest, and its
answers to `package-files` and to `packages` from
`<store>/backends/<sha256>/`, keyed by the exact input of the call (the
project files with their paths and bytes, the dependencies and the options):
a component answers the same input the same way. A failed call is never
kept. So a build that hits its cache reads no `component.wasm`, loads no
compiled code and calls no component; a changed pin or package file is
another key. The digest and version of a host tool, and the digest of an
installed runtime package, are kept in `<store>/stamps/` under what `stat`
says of their files (canonical path, size, modification time and inode) and
computed again when one of these differs; a file changed in the last two
seconds is not kept. Steps and launches still hash a tool before they run it.

The host grants only declared, digest-checked `inputs.read` data. Imports
other than it and [`spans`](#optional-spans), including WASI filesystem, clock, random and process operations,
trap when called. During driver-managed generation, the driver verifies every
declared input and bounds the complete serialized request once per generation,
and each component call (`check-target`, `generate`, and the determinism
replay) borrows that immutable snapshot while keeping its own per-call
read-count and transfer-byte limits; bytes are copied out of the snapshot only
when a guest calls `inputs.read`. Direct calls without a matching verified
snapshot still bound metadata and verify every declared input before
conversion. Input transfer and call-count limits trap even if a guest
tries to ignore a read error. Instruction fuel, aggregate linear-memory and
table storage, and the budget for lifting output into host-owned values are
configured by the host. Output accounting runs during canonical ABI lifting,
so aliased guest buffers cannot first allocate an unbounded Rust reply.
Wasmtime engine/JIT and other embedder allocations are separate from the
store's memory budget and still require process-level measurement.

Each `generate` call gets 50 billion Wasmtime fuel units by default. The
positive integer `[build] backend-fuel` sets the project budget and
`--backend-fuel` overrides it for one invocation. The host grants the full
budget independently to the first call and its determinism replay. The
setting leaves preflight, other component calls, plugins and memory limits
unchanged. Fuel exhaustion during generation reports `FLICK-P013`.

A call may use 4 MiB of Wasm call stack, and exhausting it reports that the
backend ran out of its stack. A guest's stack in its own linear memory is
fixed when it is linked and counts toward its memory budget. The official
backends link with 4 MiB (`-zstack-size`), which a release build of a
2000-line function needs.

Cancellation uses engine epochs with a separate token for each build.
Canceling one build stops its active guest execution and refuses later
calls, while unrelated stores sharing the engine continue. Preparation checks
the token before reading inputs, between reads and before conversion; cancellation
takes priority over preparation errors. The shared driver's input snapshot
obeys the same token, including when a reader cancels and reports unavailable
data. These checks use host metadata and do not invoke another guest operation.
Host tool steps
and publication must also honor that token when integrated. Transport
failures carry the backend id, version and digest in a `P013` diagnostic;
guest diagnostics are subject to the same source-span validation as native
results.

## Optional REPL session interface

Backends that support interactive REPL execution may additionally export
`flick:backend/session@0.1.0` via `world repl-session` alongside `world backend`
within the same `0.1.0` package version. The host probes the component's actual
exports dynamically (`WasmBackend`); components that implement only
`world backend` report `SessionCapability::None`, are rejected cleanly by
`:backend <name>` in `flick repl`, and continue building unchanged.

The `session` interface defines three pure guest operations, with the host
imports of the other calls:

- `capability() -> session-capability` (`live`, `replay`, or `none`).
- `open(config: session-config) -> result<session-plan, list<diagnostic>>`:
  returns the launcher plan (`command`, `args`, `env`, `protocol-version`, and
  optional relative `bootstrap` artifacts) materialized in a host-managed
  temporary session directory.
- `emit-phrase(request: phrase-request) -> result<phrase-output, list<diagnostic>>`:
  receives portable `flick_ir::Program` CBOR and earlier committed phrase
  interfaces (`prior-phrases`), emitting incremental chunk artifacts (`live`) or
  a whole-session program (`replay`). The host validates all output paths and
  verifies determinism by repeating `emit-phrase` and rejecting non-identical
  outputs (`Failure::Unstable`).

### Framed CBOR stdio launcher protocol

The host spawns the runner from `session-plan` with `current_dir` set to the
session directory and exchanges length-prefixed CBOR frames (4-byte big-endian
`u32` length `1..=64 MiB` followed by RFC 8949 CBOR payload) over stdin/stdout
(`flick_backend::session::protocol`, current `PROTOCOL_VERSION = 1`):

- **Host -> Runner:** `hello` (`protocol_version`, `mode`), `load`
  (`phrase_id`, `module`, relative `path`), `eval` (`phrase_id`, `module`,
  `entry`, `is_task`, `show_entry`, `expected_type` with optional recursive
  `ValueShape`, `limits`, optional `action`), `interrupt`, `ping`, `shutdown`.
- **Runner -> Host:** `ready` (`protocol_version`), `loaded`, `result`
  (`outcome`: typed `WireValue` matching `flick_core::repl::PrintableValue`
  including `<function>` and opaque `<TypeName>` handles, `declaration`,
  `typed_error`, `unhandled_effect`, or `fault`; plus captured `stdout`/`stderr`,
  `elapsed_ms`, and optional replay-mode `build_ms` and `run_ms`), `pong`,
  `interrupted` (`finalized` flag + captured output), `error`.

Any protocol-version mismatch (either in `session-plan.protocol-version` or in
the runner's `ready` frame) terminates startup immediately with an error naming
both host and runner versions. During evaluation, host `SIGINT` / Ctrl-C relays
an `interrupt` frame to the runner; if the runner does not respond within the
host grace period, the host kills the child process and returns control to the
REPL prompt.

The official `flick/js` component implements `flick:backend/session@0.1.0` with
`SessionCapability::Live`, launching a persistent Node.js (`--enable-source-maps`)
runner on `@flick-lang/runtime/rt/repl_session` that dynamically imports
incremental ES module phrase chunks (`Repl/P<n>_c<seq>.js` with V3 source maps
pointing to `<repl:N>`), runs `let!` bindings once into live ESM bindings,
handles `:handle` and `:provide`, and relays `interrupt` to the active `rt`
fiber so `Scope` finalizers execute cleanly.
The official `flick/go` component implements `SessionCapability::Replay`,
rebuilding the session Go program incrementally with `GOCACHE` and per-phrase
generation caching, embedding serializable `let!` values as Go literals so
earlier effects do not re-run silently, noticing or refusing non-data `let!`
replays under `:set replay-effects <warn|refuse>`, and reporting `build_ms` and
`run_ms` separately. `flick repl` `:compare [--backends ...] [--pure] <expr>`
drives any subset of `vm` and available `live`/`replay` backends over this same
session contract, passing plain-data `let!` values as literals, refusing
non-data `let!` dependencies, highlighting numeric-policy differences, and
exiting non-zero in `--eval` mode when backends disagree.

## Optional emission in units

A backend that can emit a program module by module may additionally export
`flick:backend/units@0.1.0` via `world unit-emission`. It names each profile it
does so for with the capability `flick.units.debug` or `flick.units.release` at
version `0.1.0`. The host then keeps every answer from one build to the next, and an
edit runs again only the calls whose input it changed. A backend without the
interface keeps getting the whole program.

The interface has four operations, with the host imports of the other calls:

- `summarize(request) -> module-outline` checks one module. Its `summary` is
  what a plan needs to know of the module, and its `offers` are named facts that
  the emission of other modules may read. The request is `per-module` with that module as its
  `module-root`, built-in modules included. It holds the module's IR, sources,
  foreign bindings, projections and exports alone, with the files numbered
  anew, so a change in another module leaves it as it was. Its
  `required-capabilities` are those of the module's own items. An input that no
  module names, such as a binding table or a lockfile, belongs to the whole
  program: the request of every call has it.
- `plan(request, summaries) -> emission-plan` gets the request without any
  module's code, and the summaries of all its modules. It answers with the
  `facts` each module's emission may know of the others, the `roots` that are
  emitted in any case, and a remainder: the files, steps and launches that hold
  no module's code, or the facts `conclude` makes them from.
- `emit(request, facts) -> emitted-unit` emits the module `summarize`
  accepted. `inputs.read("offer:<module>:<name>")` gives it what a module
  offers, and `unavailable` for what no module does. A module the emitted code `needs` is emitted too when the plan
  has it. Its `report` tells `conclude` what it needs to know of the code.
- `conclude(request, facts, reports) -> conclusion` closes a plan that asked for
  it, from the request of `plan` and the reports of the emitted units. It either
  has `finished` the remainder, or plans `more`: the units of the new plan take
  the place of those emitted of the same modules, and the new plan is closed in
  turn. It runs again only when a report or its facts change.

The host keeps an answer under a digest of everything the call was given and the
component's own digest. The plan is keyed by the digests of the summaries, so an
edit that leaves a module's summary as it was makes no new plan, and a module
whose facts stay the same is not emitted again, unless an offer it read is
another one or is there only now. The host notes each offer an emission asks
for, also one that no module has. A call must therefore depend on
its arguments alone, also when its instance has served other units of the build.
Each call that runs is made twice, in separate instances, and a different second
answer fails the build as in `generate`.

The host puts the units in the order of the program's modules, then the other
files. The result is validated like any other, and it is the one `generate`
gives for the whole program, byte for byte. A backend refuses a
call when the program is wrong or when an option needs all of it at once; the
host then drops the units and calls `check-target` and `generate`, whose
diagnostics are the ones reported.

| The descriptor has | The host sends | Of an edit |
| - | - | - |
| no `flick.units.*` for the profile | the whole program, `check-target` and `generate` | everything runs |
| `flick.units.debug` or `flick.units.release` at `0.1.0`, and the component exports the interface | the modules, `summarize`, `plan`, `emit` and `conclude` | the calls whose input changed run |
| the same, but the component does not export the interface | nothing: the component is refused when it is loaded | |
| the same at another version, or a capability the host does not know | the whole program | everything runs |
| not a capability that the program requires | the whole program; the diagnostic names the capability (`FLICK-P012` from `flick check`) | |

The CLI keeps the answers in its content store, in a few packs for each project
and target. `--timings` counts the modules summarized and the units emitted. The
official `flick/js` and `flick/go` components emit applications in units;
TypeScript, declarations, libraries and `--schema-aot` use the whole program.

In a release build of `flick/js`, a module offers each of these by name, and the
emission of another is kept until one it read changes:

| Offer | What it says | Read for |
| - | - | - |
| `about` | the output paths, the package, whether it is built in | every module the code names |
| `shape <name>` | the parameters, the type and the foreign binding of a function, and who may name it | a call of the function or of its worker |
| `head <name>` | a function without its code: dictionaries, hints, whether others may copy it | whether a copy is of use |
| `body <name>` | the code of a function, of a method (`<instance>#<method>`) or of a superclass (`<instance>^<class>`) | a copy of it, or its evaluation at compile time |
| `instance <name>` | the context and the methods of an instance, without their code | a dictionary that is known |
| `type <name>` | the declaration of a type | equality of a closed type |

The program's own modules come first. The library is planned from what their
optimized code uses, in as many rounds as the optimizer finds new functions.

A release build of `flick/go` emits a module in steps, each a plan of its own.
What a step makes is an offer that the next one reads:

| Step | What runs | What others read of it |
| - | - | - |
| optimize | the program's own modules, each with the functions it copies | the optimized generic functions |
| specialize | every module that is reached: the code that the program reaches gets the instances it needs, which live in that module | nothing |
| compile | every module, once the plan knows which names, types and dictionaries are live | nothing |
| complete | a module whose code took a dictionary its facts did not have | nothing |

When optimized code names a library function that the program did not reach
before, its module is specialized again, in a plan of its own.

So an edit runs the steps of its own module, and those of a module that copies
or specializes a function it changed. These are the offers of a Go module:

| Offer | What it says | Read for |
| - | - | - |
| `about` | whether it is one of the program's, its package, its path in the Go code | every module the code names |
| `item <name>` | what defines a name, without the code of its functions; whether others may name or copy it | a call, a dictionary, the types of an instance |
| `body <name>` | the code of a function, of a method or of a superclass | a copy of it, its evaluation at compile time, an instance of a library function |
| `weight <name>` | the code of a function that no other module may copy | the size of a call to it |
| `code <name>` | the optimized code of a generic function, or a whole instance | an instance of it |
| `type <name>`, `labels <constructor>` | the declaration of a type, the fields of its constructors | the Go type of a value |

Code of the host reaches the calls that read it. No provider tells which
bindings of a file or a table a module uses, so an edit of one that nobody binds
counts like any other:

| Where a binding comes from | What depends on it | Of an edit |
| - | - | - |
| Go code beside the module | the module that binds it | that module is summarized and emitted |
| a JavaScript file beside the module | the record of the build; the output imports the file where it is | no module is emitted |
| an npm package | the record of the build, by the package's content | no module is emitted |
| a binding table of a package (`src/go/*.txt`) | every module | all modules are summarized and emitted |
| code in the module itself | the module | as of any edit of the module |

Every request lists the program's language items, so the first use of a library
module that declares one emits all modules once.

## Optional spans

A component may import
[`flick:backend/spans@0.1.0`](../../flick-backend/wit/spans.wit) to say what it
works on, and `flick build --timings` then shows where its time and memory went:

1. `begin` names the phases and the counters of this call, at most 64 of each
   with names of at most 64 bytes. It answers whether anybody listens. When
   nobody does, the component reports nothing else.
2. `enter` begins a phase inside the one that is open, and `leave` ends the
   innermost one. `count` adds to a counter.

The host reads the clock, and the component cannot. All time between two of these
calls belongs to the innermost phase, so the phases and the time outside them add
up to the call, and no time is counted twice. Growth of the memory is counted the
same way.

A build with `--timings` listens to the first call of each operation, `check-target`
and `generate` or those of [units](#optional-emission-in-units), and adds up the
phases that have the same name. The replay of a call has no listener, so a
component whose files depend on `begin` fails the comparison of the two. A
component that breaks the rules above, such as one that leaves a phase it did not
enter, is refused while somebody listens.

In Rust, `inputs.spans()` gives a `Spans`: `flick_backend::spans::Caller` in the
guest's `Inputs`, and one that ignores everything in native code.

## Contract checks

Run `cargo test -p flick-backend` and `just wasm-backends`. The latter builds
the literal component and runs the native/component tests, including resource
limits, cancellation, pin and WIT mismatches, unsupported IR, denied imports
and invalid outputs. `just wasm-plugins` includes that recipe and verifies
existing plugins against the shared host configuration.

The canonical WIT and native request/result
schemas (for both `WholeProgram` and `PerModule` modes) have reviewable golden
snapshots in `flick-backend/tests/schema.rs`. Changes must review both the ABI
and schema differences, with an incompatible 0.x change requiring a new minor
version once this contract is published. Binary round trips retain zero and
non-UTF-8 bytes. Independent contract probes pin Unit's JS representation
(`undefined`), its TS annotation, source-map metadata, Go's `flickrt.Unit`,
per-module dependency references, and layout ownership refusals.

These checks establish the boundary's shape and validation behavior. They do
not replace official-backend native/component parity, production selection tests,
debug/release conformance, locked/offline checks or before/after measurements
on a real project, which remain required for R3/R4.

An environment that only produces artifacts can advertise the capability
`flick.build-only.<platform>` at version `0.1.0`. The host accepts a build
without entry launchers on that platform. A run still requires its requested
launcher. For example, a browser build can emit a module and loader that a
web page imports.

A multi-platform backend can declare `flick.launch-runtime.<platform>.<tool>` at version `0.1.0` for each tool a platform needs. Each tool must also appear in `launch-runtimes`. Platforms without these capabilities use the descriptor's full runtime list.
