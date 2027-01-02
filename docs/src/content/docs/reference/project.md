---
title: "Project"
---

A project is a directory with `flick.toml` (see [Compiler CLI](../cli/)). Commands find the nearest
`flick.toml` from the working directory upwards; `--project <path>` selects a
project directory or a configuration file explicitly. Several projects form a
[workspace](#workspaces), and `--package <name>` selects one of its members.

## `flick.toml`

```toml
schema-version = 1

[project]
kind = "app"
source-dir = "src"
test-dir = "test"
entry = "App.Main"

[dependencies]
std = "0.5.0"

[build]
out-dir = "dist"
profile = "debug"
target = "js"

[target.js]
typescript = false
declarations = false
promise-facade = false
schema-aot = false
runtime = "rt"

[sql]
dialect = "postgresql"

[lint]
allow = ["FLICK-T021"]
no-let-assert = true
short-functions = "require"
provider-lists = "require"
require-signatures = "exported"
unused-proof-premises = false
max-function-lines = 60
max-nesting = 4
max-complexity = 10
max-params = 4
```

| Key | Values | Default |
| - | - | - |
| `schema-version` | `1`; required, checked before anything else | — |
| `project.kind` | `"app"` or `"lib"`; required | — |
| `project.source-dir` | directory of source modules | `"src"` |
| `project.test-dir` | directory of test modules | `"test"` |
| `project.proof-dir` | directory of proof modules, which only `flick prove` checks | `"proofs"` |
| `project.entry` | module that exports `main`, its own or re-exported: the entry `main`, whose runner is `flick-main.js` | — |
| `project.entries` | several entries, `{ server = "App.Server", cli = "App.Cli" }`: a runner `flick-<name>.js` each; an entry with a runner of its own is a table, `web = { module = "App.Worker", runner = "Runner.Cloudflare" }`; `target = "client"` marks an entry that runs in a browser: nothing its `main` reaches may need `Server` (`FLICK-E009`, with the path to it), so its bundle keeps no server module; names are lower-case letters, digits and `-`; instead of `entry` | — |
| `project.runner` | the module that starts each entry without a runner of its own: it exports `type alias Main`, the type `main` must have (`FLICK-P026` otherwise), and `run`, which takes `main` and whose result the runner exports as `default`; built in are `"Runner.Node"`, `"Runner.Browser"` and `"Runner.Cloudflare"`, a Worker whose `fetch` gives `main : Runner.Cloudflare.Fetch ->{Runner.Cloudflare.Env; AppError} Http.ServerResponse.ServerResponse` the request and the context (`wait_until`), and provides the bindings as the service `Env` (`Runner.Cloudflare.var`, `binding`) and the live browser services `Host.BrowserLive`; a runner may provide services this way, and `main` may need any of those its `Main` names; a package may provide another; without one, a pure `main` is called and an effect runs as on Node | — |
| `build.out-dir` | base directory of artifacts; not the project's root, the directory of its sources or tests, or one above them (`FLICK-P028`, before anything is written) | `"dist"` |
| `build.profile` | `"debug"` or `"release"` (see [codegen.md](../codegen/)); `--profile` of `build` and `test` overrides it | `"debug"` |
| `build.backend-fuel` | Wasmtime fuel per code generation call. Use a positive integer such as `backend-fuel = 150_000_000_000`. The `--backend-fuel` flag takes precedence | `50_000_000_000` |
| `build.target` | default target backend short name (`"js"`, `"go"`, `"vm"`, or the short name of a pinned `[build.backend]`); overridden by `--target <name>` on `build`, `run`, `dev`, `test`, `pack` and `inspect`. On `"go"`, Go must be on `PATH` and allowed in `[tools]` as `"flick/go" = ["go"]` (`FLICK-P029`), reachable uses of JS-only modules (`Ui.Browser`, `Otlp`, `DevTools`, `Js`, the `Node`/`Browser`/`Cloudflare` runners) or other gated modules report `FLICK-P064` in `flick check`, the editor and `flick build` (unused imports do not fail), and constructs the go target does not compile yet are `FLICK-P012` (see [Go target](../codegen/#go-target)). On `"vm"`, `flick build` emits standalone `.fvm` VM images, and `flick run` and `flick test` execute in process on the built-in VM without Node or Go | `"js"` (or the backend prefix of `build.environment`) |
| `build.environment` | `<backend>/<host>` pair such as `"js/node"`, `"js/browser"`, `"js/bun"`, `"js/cloudflare"`, `"go/native"`, `"vm/native"`, or a host provided by a `[host]` dependency package; resolves to the backend's active tags plus the host's tags. Unknown backends report `FLICK-P059`; unknown or incompatible hosts report `FLICK-P065`; unknown condition tags report `FLICK-P066`. `flick check`, the editor and `flick build` share reachable-use preflight: unavailable modules, packages or Effect-adapter bindings report `FLICK-P064` at the use site with the path from entry, and reachable gated effects without a root handler report `FLICK-E020`. Unused imports and unreachable functions do not fail; public library exports follow the export policy | the default environment of the selected backend |
| `build.solver-steps` | instance resolution steps per definition | `100000` |
| `build.solver-depth` | depth of nested class constraints | `256` |
| `build.labels` | what a release build labels `Module.name` for debugging tools: `"all"` (the values of every type marked `@label`), `"components"` (those of the kind `component`) or `"none"`; debug labels all; `flick build --labels` overrides it | `"all"` |
| `target.<name>.memory`, `target.<name>.limits` | the regions of the target's memory, what the program keeps in each and the most each use may take; a build that does not fit is `FLICK-P073` (see [Memory profile and report](../cli/#memory-profile-and-report)) | — |
| `sql.dialect` | the SQL dialect of `sql table` and `sql { … }` (see [sql.md](../sql/)): `"postgresql"` or `"sqlite"`; `"mysql"`, `"clickhouse"` and `"oracle"` are recognized but not supported yet | `"postgresql"` |
| `lint.allow` | warning codes not reported, such as `"FLICK-T021"`; errors cannot be turned off | `[]` |
| `lint.no-let-assert` | Reject `let assert` in blocks (`FLICK-T027`) in `flick check`, `build`, `test` and the editor. Set to `false` to allow [pattern assertions](../types/#patterns) for internal invariants. | `true` |
| `lint.short-functions` | `"require"` makes a `fun`, a section, an application hole or a composition with a shorter unambiguous equivalent form (the function itself, an accessor, an operator, a partial application, an operator section, a simple application hole or a simple anonymous section, excluding numbered placeholders and complex bodies) an error with a safe fix (`FLICK-T097`), `"warn"` a warning, `"off"` reports nothing | `"require"` |
| `lint.provider-lists` | `"require"` makes a `provide` block whose body is only another `provide` block an error with a safe fix that writes their providers as one list, outer ones first (`FLICK-T141`); `"warn"` a warning, `"off"` reports nothing | `"require"` |
| `lint.require-signatures` | `"exported"` requires signatures (`FLICK-T004`) on exported functions, entry points (`main`, `tests`), `foreign` declarations, and `@native` overrides while inferring private top-level functions and recursive local functions; `"all"` also requires signatures on every top-level function and every recursive local function | `"exported"` |
| `lint.unused-proof-premises` | `true` warns about unused premises in checked proofs (`FLICK-T092`), in `flick prove` and the editor | `false` |
| `lint.max-function-lines` | lines of a function body past which `FLICK-T036` warns | `60` |
| `lint.max-nesting` | how deep `if`, `match`, `fun`, `do`, `task` and `for` nest before `FLICK-T037` warns | `4` |
| `lint.max-complexity` | branches of a function (cyclomatic complexity) past which `FLICK-T038` warns | `10` |
| `lint.max-params` | parameters of a function past which `FLICK-T039` warns | `4` |
| `lint.max-params-by-function` | individual limits for fully qualified top-level functions | `{}` |
| `plugins.<package>` | what the plugin of a dependency may reach for the project's blocks: `fs-read` (paths from the project's root), `net` (`host` or `host:port`) and `env` (names); not at a workspace root (see [Reaching outside](../plugins/#reaching-outside)). `frozen` names a file with [the result of its IR hook](../plugins/#a-result-in-a-file), and `frozen-required = true` stops a build for which the file is no answer | nothing |
| `tools.<id>` | the host tools, `"node"` or `"go"`, that the build steps of the backend or plugin `<id>` may run, as `"flick/go" = ["go"]`; a step with another tool is `FLICK-P051`, before anything runs. The compiler finds an allowed tool on `PATH`, pins its digest and version, and runs each step in a directory beside the output with only the step's declared inputs and a cleared environment; the outputs are published with the rest of the build or not at all (`FLICK-P050`). A tool that only launches the program, as Node for `flick run`, needs no entry | nothing |
| `test.inputs` | the files and directories the tests read, from the project's root; `flick test` then reuses [a run that passed](../testing/#repeated-runs) until one of them changes | — |
| `test.env` | the environment variables the tests read; they get no others, beside those a process needs | the whole environment |

The same T036–T038 limits apply to `component`: setup and render are measured together in the source, without generated wrappers. Local functions are measured separately.

Set `max-params` to a positive integer. With `max-params = 3` the fourth parameter triggers a warning, and with `max-params = 6` the seventh does. The limit also applies to local functions, `fun`, class methods, service operations and `foreign` bindings. See [how to group parameters into a record](../errors/flick-t039/).

When an external interface fixes the argument count, set a limit for that function alone. For example, the plugin WIT contract requires five arguments for the `derive` export. Quote the full module and function name as one key. Local functions and functions in other modules keep the project limit even if they share the name.

```toml
[lint.max-params-by-function]
"Hello.Entry.derive" = 5
```

### Target options (`[target.<name>]`)

Backend-specific build and runtime options live in `[target.<name>]`, where
`<name>` is the backend's short name (`js` for `flick/js`, `go` for `flick/go`,
or the segment after `/` in a pinned `[build.backend]`). Multiple
`[target.<name>]` tables may coexist in one `flick.toml` for cross-target
projects; each invocation validates and applies only the table for its selected
target, and CLI flags override `flick.toml`. `[target]` is not allowed at a
virtual workspace root (`FLICK-P005`).

| Table and key | Values | Default |
| - | - | - |
| `target.js.typescript` | boolean; emit `.ts` instead of `.js` | `false` |
| `target.js.declarations` | boolean; emit `.d.ts` public TypeScript declarations | `false` |
| `target.js.kind` | `"app"` or `"library"`; `"library"` builds host-consumable library entry artifacts (`index.js`, `index.cjs`, or `index.iife.js`) plus `index.d.ts` from `@export "name"` functions without requiring app entries | `"app"` |
| `target.js.format` | `"esm"`, `"cjs"`, or `"iife"`; library output format (`cjs` and `iife` require `kind = "library"`) | `"esm"` |
| `target.js.global-name` | valid JavaScript identifier; global variable attached by `format = "iife"` | `"FlickLib"` |
| `target.js.promise-facade` | boolean; emit `A/B.promise.js` Promise façades | `false` |
| `target.js.schema-aot` | boolean; compile pure codecs ahead of use in entry runners (requires `"node"` in `[tools]`, or `--allow-tool node` outside a project) | `false` |
| `target.js.runtime` | `"rt"` on Flick's own runtime, or `"effect"` through the Effect adapter; a library a project depends on is compiled with the project's `runtime` | `"rt"` |
| `target.js.devtools` | boolean (`true` = `"ws://localhost:34437"`) or WebSocket URL string for `run` / `dev` | off |
| `target.go.cgo` | boolean; enable cgo (`CGO_ENABLED=1`) when building Go executables | `false` |
| `target.go.kind` | `"app"` or `"library"` (`"library"` is declared and currently refused by `flick/go` with `FLICK-P012`) | `"app"` |
| `target.go.sources-only` | boolean; emit Go source files under `go/<entry>/` (or `go/lib/` when there is no `main` entry) during `flick build` without invoking `go build` or requiring `go` in `[tools]` | `false` |
| `target.vm.tier` | `"reference"` or `"engine"`; execution tier for the VM (`"engine"` runs verified register bytecode and is the default of `flick run`, `flick test`, and `flick build --target vm --exe`; `"reference"` selects the Reference oracle, the executable specification, which `flick repl` always uses); a value from before the rename (`"0"`, `"tier0"`, `"1"`, `"tier1"`, `"2"`, `"tier2"`) fails with `FLICK-P058` naming its replacement; overridden by `--vm-tier` / `--tier` | `"engine"` |
| `target.vm.native` | boolean; whether the Engine also runs native code (Cranelift-compiled loops and pure regions); Reference ignores it; overridden by `--native on\|off` | `true` with `native-regions`, else `false` |
| `target.vm.exe` | boolean; pack each `flick build --target vm` entry onto the matching `flick-vm` runtime as a standalone Quickbin executable (`flick-<entry>`) | `false` |
| `target.vm.prepared` | boolean; also write each `flick build --target vm` entry as a [prepared image](../vm/#prepared-images-fvb) `<entry>.fvb`; no effect with `exe` | `false` |
| `target.vm.capabilities` | `"all"`, `"pure"`, or `"untrusted"`; base host capability preset of `flick run` and of `--exe` executables | `"all"` |
| `target.vm.allow-capability` | list of capability names (`"fs"`, `"net"`, `"process"`, `"env"`, `"clock"`, `"random"`, `"ffi"`, `"plugins"`) granted in `flick run` and `--exe` | `[]` |
| `target.vm.deny-capability` | list of capability names revoked in `flick run` and `--exe` | `[]` |
| `target.vm.fuel` | positive integer string; maximum VM instruction/step fuel embedded into `--exe` | none |
| `target.vm.heap-bytes` | positive integer string; maximum live VM heap byte budget embedded into `--exe` | none |
| `target.vm.wall-time` | positive duration string (`"500ms"`, `"5s"`, `"2m"`, or milliseconds); wall-clock limit embedded into `--exe` | none |
| `target.vm.max-stack-depth` | positive integer string; maximum VM call-frame depth embedded into `--exe` | none |

`flick new` takes its template files from the selected target backend (`--target js` by default creates an RT project with `[tools] "flick/js" = ["pnpm"]`, `@flick-lang/runtime` and no Effect dependency; `--target go` creates a Go project with `[build] target = "go"`, `[tools] "flick/go" = ["go"]`, and no `package.json`), or from a third-party package via `--from`. Pass `--runtime rt` to `build`, `run`, `dev`, `test` or `inspect` to select RT for one invocation of an Effect project. Set `[target.js] runtime = "effect"` explicitly when a project needs the Effect adapter and add `@flick-lang/effect-ts` to its dependencies.

Legacy `[build]` keys (`emit`, `emit-dts`, `promise-facade`, `schema-aot`, `effect`) and `[js]` / `[js.dependencies]` tables are removed with no compatibility aliases and fail with `FLICK-P057`, naming the replacement under `[build] target` or `[target.js]`:

| Removed key or table | Replacement |
| - | - |
| `[build] emit = "js"` | `[build] target = "js"` (or omit; `"js"` is default) |
| `[build] emit = "ts"` | `[build] target = "js"` and `[target.js] typescript = true` |
| `[build] emit = "go"` | `[build] target = "go"` |
| `[build] emit-dts = true` | `[target.js] declarations = true` |
| `[build] promise-facade = true` | `[target.js] promise-facade = true` |
| `[build] schema-aot = true` | `[target.js] schema-aot = true` |
| `[build] effect = "rt"` | `[target.js] runtime = "rt"` (or omit; `"rt"` is default) |
| `[build] effect = "effect"` | `[target.js] runtime = "effect"` |
| `[js.dependencies]` | `[target.js.dependencies]` |

Errors in the configuration exit with code `2`:

| Problem | Diagnostic |
| - | - |
| TOML syntax, an unknown key, a value of the wrong type or outside its set | `FLICK-P005` |
| a removed `[build]` key or `[js]` / `[js.dependencies]` table | `FLICK-P057` |
| an unknown or invalid key or value in `[target.<name>]` | `FLICK-P058` |
| an unknown `[build] target`, `[build] environment` backend, or `--target` name | `FLICK-P059` |
| an unknown or unsupported `--template` for `new` or `init` | `FLICK-P060` |
| an unknown host in `[build] environment`, a duplicate `[host]` declaration, or an unmet `[host] requires` condition | `FLICK-P065` |
| a `[package.abi]` version requirement incompatible with the active backend's published value ABI | `FLICK-F014` |
| a `schema-version` other than `1`, or none | `FLICK-P006` |
| `kind = "app"` without `entry` or `entries`, or with an empty `entries` | `FLICK-P007` |
| both `entry` and `entries`, or an entry name that is not one | `FLICK-P005` |
| no project found, or `--project` names none | `FLICK-P008` |
| a command needs a project at a workspace root, `--package` names no member, a member has no `flick.toml`, a path dependency is not a library, or dependencies form a cycle | `FLICK-P031` |
| an entry is not a source module that exports `main` | `FLICK-P011` |
| an entry `main` does not take and return `Unit`, needs a service other than the `Host` ones (with a runner, other than those its `Main` names) or can fail with an error other than `AppError` | `FLICK-P026` |
| `sql.dialect` names a dialect that is not supported yet | `FLICK-P022` |
| `sql.dialect` names no dialect; the message lists the known ones | `FLICK-P023` |
| `lint.allow` names an unknown code | `FLICK-P005` |
| `lint.short-functions` or `lint.provider-lists` is not `"require"`, `"warn"` or `"off"` | `FLICK-P005` |
| `lint.require-signatures` is not `"exported"` or `"all"` | `FLICK-P005` |

### Environments, host packages, and `when` conditions

Each backend component declares its base environment tags, selectable tag axes, and built-in hosts in its descriptor:

- `flick/js` publishes tag `js`, exclusive axis `runtime` (`rt` default, `effect`), additive axis `adapter` (`effect-adapter`, active when `@flick-lang/effect-ts` is in project dependencies), and built-in hosts `node`, `browser`, `bun`, and `cloudflare`.
- `flick/go` publishes tag `go`, additive axis `cgo` (`cgo`, active with `[target.go] cgo = true`), and built-in host `native`.
- `flick/vm` publishes tag `vm` and built-in host `native` (`vm/native`, also packaged in `packages/vm-host`), providing native Rust `Console`, `Clock`, `Random`, `Environment`, `Arguments`, `File`, `FileSystem`, and `Process` host services (and the `Sqlite` service of `Vm.Sqlite` in a VM built with the `sqlite` feature) and allowing packages and modules to gate code with `when = "vm"` / `@when "vm"`. Embedded VM sessions also support capability sandboxing (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input`), bounded resource budgets (`fuel`, `heap_bytes`, `wall_time_ms`, `max_stack_depth`), and pre-load image/bytecode verification shared across native and `wasm32` hosts (see [Virtual machine](../vm/)).
- Third-party backends can publish their own tags, axes, and hosts through the same descriptor schema (see [Backends](../backends/)).

A library (`kind = "lib"`) may also declare `[host]` to define a named host environment `<backend>/<name>` and contribute extra tags when selected:

```toml
[project]
kind = "lib"

[host]
name = "worker"
backend = "js"
requires = "rt || effect"
tags = ["edge"]
```

- `host.name`: host name used in `[build] environment = "<backend>/<name>"` (automatically added as an active tag).
- `host.backend`: target backend short name or id (such as `"js"` or `"flick/js"`).
- `host.requires`: optional boolean condition evaluated against the backend's active tags; unmet requirements report `FLICK-P065` (exit code `2`).
- `host.tags`: additional environment tags contributed when this host is active.
- `host.unsupported-constructors` lists fully qualified data constructors the host cannot represent, for example `["View.Web"]`. In a project selecting this host, a reachable constructor expression reports `FLICK-P064` at its use site, including when imported through an alias. Pattern matching on the same variant and unreachable helpers remain valid.

Packages and modules restrict themselves to environments with boolean expressions over tags using `&&`, `||`, `!`, and parentheses:

- `[package] when = "<cond>"` in `flick.toml` gates every module of that package.
- `@when "<cond>"` immediately before `module` (or `private module`) gates a single module:

```flick
@when "js && !browser"
module App.ServerOnly exposing (ready)

ready : Bool
let ready = true
```

Every tag referenced in `@when`, `[package] when`, and `[host] requires` is checked against the combined vocabulary of known backends and loaded `[host]` packages; typos fail at the tag span with `FLICK-P066` (exit code `1`). Reachable uses from an app's entries and runners (or a library's active public exports) that enter a gated module, package, or Effect-adapter binding report `FLICK-P064` (exit code `1`) at the use site with the path from entry, identically across `flick check`, the editor, and `flick build`. Unused imports and unreachable functions never fail, and libraries skip public modules whose own condition is false in the selected environment.

## Entry points

An app's entries are the programs it builds: `flick build` writes a runner
`flick-<name>.js` next to the modules for each, and the modules once, so two
entries share what they import. A runner imports the entry's `main`, from the
module that defines it when the entry re-exports it, and starts it; on the JS
target it begins with `#!/usr/bin/env node`, so `flick/js`'s `pack` command
names each runner in the npm package's `bin`, and the only entry `main` under
the package's name. `flick run <name>` and `flick dev <name>` start one; with a
single entry the name may be left out.

Every entry exports `main : Unit -> Unit` or a runtime function taking and
returning `Unit`, requiring no services but those of `Host.Live` (with a
runner, those its `Main` names, such as `Env` of `Runner.Cloudflare`) and
failing only with `AppError` (an empty error row is valid too). A `main` started
without a runner gets the live implementations of the `Host` services its row
names (`Console`, `Clock`, `Random`, `Environment`, `Arguments`, `Process`)
from the launcher, which imports only those, so a `main` that names none
carries none; on the Go target it gets all six. What `main` provides itself
wins over them. The playground's are the same, with no environment variables
and no arguments, and a child process cannot start there (see
[who provides them](../services/#who-provides-them)). Provide other required
layers and handle other errors inside `main`, not in the launcher.

A pure `main` is called directly. Normally its launcher imports no runtime;
`[target.js] schema-aot = true` still imports the schema installation helpers.
A runtime `main` is started through the entry runner, which observes its
final `Exit` (see [code generation](../codegen/)). Invalid signatures produce
`FLICK-P026` during project checking, or during a standalone file build.

```toml
[project]
kind = "app"
entries = { server = "App.Server", migrate = "App.Migrate" }
```

Entries of a web page are something else: a bundler such as Vite takes
JavaScript entry modules, which import the `.fl` modules they need (see
[codegen.md](../codegen/)); `entries` are the programs the runtime starts.

## Workspaces

A `flick.toml` with `[workspace]` groups projects, its members, by their
directories:

```toml
schema-version = 1

[workspace]
members = ["contract", "server"]
```

A root without `[project]` is no project itself, and takes only
`[workspace]` and `[scripts]`. There, `flick check`, `build`, `test`, `fmt`
and `clean` without paths, and `flick install`, go through every member, each
after the members it depends on by path, and fail if one does; `flick run`
runs a script, and `dev` and the other commands need a member, `--package <name>` (`-p`), the name of its directory.
In a member, commands run on that member as usual, and `--package` picks
another.

The root may give every member a plugin, as a dependency and its grants:

```toml
[[workspace.plugins]]
package = "mysql"
source = { path = "plugins/mysql" }   # relative to the root, or a git or url source
grants = { fs-read = ["schema/"], net = ["localhost:3306"] }
```

Each member but the plugin's own package then depends on `mysql`, and grants it
the root's `grants` on top of its own `[plugins.mysql]`; `fs-read` is from the
member's directory. A member that names `mysql` from another source is
`FLICK-P005`. The plugin's member comes before the others, and `flick pack`
refuses a library that gets a plugin this way: its published manifest would not
have it, so it names it in `[dependencies]`.

## Flick dependencies

A project compiles the Flick libraries it depends on from their sources.
`[dependencies]` names each with one source: a directory relative to the
`flick.toml`, a tag of a git repository (with the library's directory in it,
`subdir`), or a gzipped tarball with its sha256:

```toml
[dependencies]
contract = { path = "../contract" }
std = { git = "https://github.com/bondiano/flick-lang", tag = "std-v0.5.0", subdir = "packages/std" }
text = { url = "https://example.com/text-1.0.0.tgz", sha256 = "<64 hexadecimal digits>" }
```

An official package (one of the table below) may name only its release:
`std = "0.5.0"`, or `std = { version = "0.5.0" }`, is the git source of the
official repository at the tag `std-v0.5.0` with `subdir = "packages/std"`;
every official package of a release shares that tag. The version is three
numbers, and `version` goes with no other source key. Another name with a
version alone is `FLICK-P032`.

```toml
[dependencies]
std = "0.5.0"
http = { version = "0.5.0" }
```

Every module of a project that declares `std`, from any source, imports
`Std.Prelude` without writing it. That module exposes the modules `List`,
`String`, `Option`, `Result`, `Int`, `Float` and `Seq` as qualifiers; its
names stand below those of the module's own imports, and an `import` of one
of them is no clash. `prelude = false`, allowed only on `std` and beside any
of its sources, turns the import off:

```toml
[dependencies]
std = { version = "0.5.0", prelude = false }
```

A module of `std` that its `src/modules.txt` does not list, such as
`Monoids`, is an ordinary module of the package: a project that declares
`std` imports it (`import Monoids`). Naming it without the import is
`FLICK-R022`, and naming it without `std` in `[dependencies]` is
`FLICK-R021`; the safe fix of each adds the import or the dependency. A
module of the project named like a module of a library it declares is
`FLICK-R002`. One named like a module of an official package is a module of
its own: see [imports](../modules/#imports).
`FLICK_STD_PATH` stands for a declared `std` too, whatever its source.
`flick install` fetches an official package once, for the project: its
declaration serves the libraries that declare the package too, and while
`FLICK_STD_PATH` stands for the official packages it fetches none of them.

A module sees the modules of an official package when the manifest of its
project, or of the source package it belongs to, declares that package, and
those of the packages that package depends on, its Depends on column below:
each official package declares them in the `[dependencies]` of its own
manifest. Their Flick module names stay the same: `Stream`, `HttpApi` and
`Rpc` need no new import spelling. Naming a module of a package the manifest
does not declare is `FLICK-R021`, whose safe fix adds the package to
`[dependencies]`. Only the compiler's own language modules—`Prelude` and the
kernel modules (`Scope`, `Layer`, `Fiber`, `Exit`, `Instances`, `Numeric`,
`Row`, `Symbol`, `Record`, `Services`, `Errors`, `Enum`, `TypeEq`, `CallSite`,
`Fail`, `FuncRef`, `Flick.Defect`, `Flick.Debug`)—need no dependency; library
modules such as `List`, `String`, `Option`, `Result`, `Int`, `Float` and `Seq`
belong to `std` (exposed by `Std.Prelude` when `std` is declared).

Outside a project (standalone `.fl` files and the REPL without a `flick.toml`),
the host graph provides the language Prelude plus `std` alone (at the compiler's
default `std` version, read from `packages/std/flick.toml` independently of the
compiler version). Optional official packages (`stream`, `process`, `ui`,
`http`, `rpc`, `observability`, `cli`, `js`, `machine`, `vm-host`) require a project manifest
declaring them; using one without a manifest is `FLICK-R021`.

```toml
[dependencies]
std = "0.5.0"
http = "0.5.0" # also brings `stream`
```

`flick new` writes `std` of its release into the manifest, with the
packages its template uses.

| Package | Source modules | Depends on |
| - | - | - |
| `std` | values, effects, resources and concurrency | compiler core |
| `stream` | `Channel`, `Sink`, `Stream` and their parts | `std` |
| `process` | `ChildProcess` | `std`, `stream` |
| `ui` | MVU components, routes and forms, `Ui.Core`, `Ui.Router`, `Ui.Form` | `std` |
| `http` | `Http.*`, `HttpApi` and `Runner.Cloudflare` | `std`, `stream` |
| `rpc` | `Rpc`, `Server` and `Config` | `std`, `stream`, `http` |
| `observability` | `Otlp`, `Prometheus`, `DevTools` | `std`, `http` |
| `cli` | `Cli.Prompt`, `Cli` | `std`, `rpc` |
| `js` | `Js`, `Js.Array`, `Js.Buffer`, `Js.Shared`, `JsError` | `std` |
| `machine` | `Machine` | `std` |
| `vm-host` | `Vm.Host`, `Vm.Sqlite`, `Vm.Graphics`, `Vm.Window`, `Vm.Input` | `std` |

`Config` belongs with `Server` because secret configuration needs its
server-only capability. Source ownership does not select a runtime: a program
that uses only RT-supported bindings needs no Effect adapter. Stream and other
adapter-backed bindings still require `@flick-lang/effect-ts`: without it, a
reachable one is `FLICK-P064`, which names the package that binds it. A mixed
program, one on `rt` whose `package.json` declares the adapter, must match the
installed adapter manifest's runtime ABI and exact dependency versions, or the
build fails with `FLICK-P015`. Existing target restrictions and plugin
diagnostic codes still apply.

Each package carries what its bindings need. The Go tables of its `src/go/`
reach the go backend as resources of that package, named by package and file,
in a build and in a REPL session alike, and the content of each is part of the
build cache key.

`flick install` resolves the official packages the project declares, with those
their manifests declare, and pins each in `flick.lock`; the project builds in
only these. Release archives bundle a `seed/` directory (`seed/seed.json` and
the official packages) so `flick install --offline` and standalone runs seed
`<store>/<tree_hash>` and `<store>/official/<name>-<version>` without network
access or `git`. The compiler fetches no undeclared official package, and
naming a module of one is `FLICK-R021`. The project's own entry of a name picks
its source for the whole graph, as the `std` above does. Keep the complete lock:
`flick install --locked --offline` reuses its installed packages without
updating pins or reaching the network. A compiler built from a checkout takes
that checkout's packages instead of the default release unless
`FLICK_NO_CHECKOUT_STD` is set (to any non-empty value other than `"0"`). An
incompatible implicit module is `FLICK-P043`.

The compiler builds an official package in, and lets its modules declare
`@lang` items and bind `flick:` exports of the runtime, only from a trusted
source: an official release (whose files in the package store are re-hashed
against the expected SHA-256 tree hash on every load, rejecting symlinks or
modified files), `FLICK_STD_PATH`, or the checkout the compiler is built from
(when `FLICK_NO_CHECKOUT_STD` is not set). Any other source of it, such as a
copy or a fork by path, git or tarball, loads as an ordinary package, and so do
the official packages that use it; its `@lang` items and `flick:` bindings are
`FLICK-R016`.

Every official package declares its compiler version range (`flick = ">=0.5, <0.6"`)
and roles ABI version (`roles = 1`) under `[package]`. The compiler checks both
before checking any module: a compiler outside the `flick` range is
`FLICK-P033`, another `roles` version is `FLICK-P068`, and a broken set of
roles (such as a role declared twice or by a package that does not own it) is
`FLICK-P043`.

What an official package's plugin gives belongs to that package: its blocks,
such as `ui { … }`, `cli`, `server fn` or `test`, its derives, such as
`deriving Cli.Value`, and its checks of calls. They work in a project that
declares the package, and a block or derive of an undeclared one is
`FLICK-R021` with the fix that declares it. So is a runner of an undeclared
package, as `runner = "Runner.Cloudflare"` without `http`. A runner of a
declared package needs no import. The `result { … }` block is the language's
own.

For a source override, `FLICK_STD_PATH` names `packages/std`. The other
official packages a project uses must be its siblings, each with
`src/modules.txt`.
To override packages individually, give each its own path, git or tarball entry
in `[dependencies]`.

The library's directory holds a `flick.toml` of `kind = "lib"`; its
`source-dir` is where the modules are, and its own dependencies come along.
A project declaring `[package]` (a library others fetch, or an app packed as a
Flick source tarball, including Go projects) says what it is and which compilers
build it, the last a semver requirement:

```toml
[package]
name = "text"
version = "1.0.0"
flick = ">=0.5, <0.6"

[package.abi]
"flick.javascript-ffi" = "0.1.0"
```

The optional `[package.abi]` table maps a backend value-ABI identifier (such as
`"flick.javascript-ffi"` or `"flick.go-ffi"`) to an exact semver version or semver requirement
(`">=0.1.0, <0.2.0"`). During `flick check`, IDE analysis, and `flick build`,
every active package (the root package and any dependency whose `[package] when`
condition holds) has its matching entry checked against the active backend's
published `descriptor.value-abi`; an incompatible version fails with
`FLICK-F014` at the manifest entry instead of issuing a silent foreign call.
An official package built into the compiler is checked as well, at the
dependency that brings it in.

A library that provides a plugin names its WebAssembly component, a path
inside the library (see [plugins.md](../plugins/)):

```toml
[package]
name = "pairs"
version = "1.0.0"
plugin = "pairs.wasm"
```

`watch = ["Ui.Event.latest", "*.parse"]` beside `plugin` names the calls its
plugin is asked about in every module checked (see
[plugins.md](../plugins/#checks-of-calls)); an entry that is no
`Module.name`, `Module.Sub.name` or `*.name`, or a `watch` without a `plugin`,
is `FLICK-P032`.

`load = ["proto"]` beside `plugin` says its plugin turns the files of those
extensions into modules: `App/User.proto` is the module `App.User` (see
[plugins.md](../plugins/#files-of-other-languages)). Two libraries that load
one extension are `FLICK-P045`. `hooks = ["emit"]` lets its plugin rewrite the
files `flick build` writes (see
[plugins.md](../plugins/#rewriting-what-a-build-writes)), and `hooks = ["ir"]`
the IR a build compiles (see [plugins.md](../plugins/#rewriting-the-ir)).

A library that ships a plugin of the VM, which `flick run --target vm` links
before the program starts, names the directory inside the library that holds
its `component.wasm` and pin `vm-plugin.json` (see
[plugins.md](../plugins/#a-package-that-ships-one)); a directory outside the
library is `FLICK-P032`. It is apart from `plugin`, and a library may have both:

```toml
[package]
name = "vm-fixture"
version = "0.1.0"
vm-plugin = "package"
```

`flick install` fetches each git or url library the manifests name, directly
or through a library, into the package store (`FLICK_STORE`, else
`flick/pkg` in the user's cache directory), where each sits under the hash of
its files, and pins it in `flick.lock`: the commit of a git tag and that
hash. Commit `flick.lock`: a build reads the store through it and fetches
nothing. `flick install --offline` uses only the store, `--locked` fails
rather than change the lock, `flick update <name>` fetches a library again,
`flick add <name> --git URL --tag T [--subdir S]` (or `--url U --sha256 H`,
or `--path DIR`) adds one and `flick remove <name>` drops it.

The official backend a project builds with when it pins none (`flick/js`,
or `flick/go` with `[build] target = "go"` or `--target go`) is not part of the compiler either: it is a
release asset (see [Backends](../backends/)). `flick new`, the first build, or `flick install` takes the newest release
the compiler accepts from the backends index, keeps it in the package store
and pins it in `flick.lock` under `[[backend]]`; later builds work offline.
`flick update` moves the pin to a newer release. With `--offline` and no pin
in the store, or a component whose digest is not the pinned one, the build
fails with `FLICK-P056` and no other backend is used.

Projects created or initialized from a third-party template package with
`flick new --from` or `flick init --from` also record the verified template
source, tree checksum, component digest, and (for tarball URLs) archive digest
under `[[template]]` in `flick.lock`. `flick install` preserves `[[template]]`
entries without coupling `[dependencies]` to the template package.

A path library's plugin is built in place, so `flick.lock` also records the
hash of its component under `[[plugin]]`, and that of a VM plugin under
`[[vm-plugin]]`. A build is not held to it;
`flick install --locked` fails when the component is another build, and
`flick plugins` shows it.

`flick plugins` lists each plugin the project's manifests name, in the order
they name them: the project's `[dependencies]` and the `[[workspace.plugins]]`
a member inherits. A fetched library is shown by the source `flick.lock` pins,
not by its directory in the package store:

| source | `flick plugins` shows | pinned by |
| - | - | - |
| `path` | the component's path from the project's root | `[[plugin]]` in `flick.lock` |
| `git` | `git+<url>?tag=<tag>[&subdir=<dir>]#<commit> (<component>)` | the package's `[[package]]` checksum |
| `url` | `url+<url> (<component>)` | the package's `[[package]]` checksum |

The listing reads `flick.lock` and the package store and fetches or builds
nothing; a component a path library has not built is shown as missing. A
fetched dependency the lock does not pin, or the store does not hold, is
`FLICK-P034`. A library's own dependencies are compiled with it, but they are
not entries of the project's `flick.toml`, so the listing does not repeat them.

A library is compiled like a [source package](#packages): for the target the
project emits, without its warnings, after the project's own modules, as
another package, so instances of its classes and types are its own. A change
to a path library's sources or its `flick.toml`, or to `flick.lock`, rebuilds
the project, and `--watch` follows them.

### Foreign modules of a library

A module of a library binds a file beside it as a project's module does:
`foreign pad from "./pad.mjs" "pad"`. An `.mjs` or `.cjs` inside the library's
source directory ships with a js build: the output holds it beside the compiled
module, with the other `.mjs` and `.cjs` of the library it may import, so a JS
app packed by `flick/js`'s `pack` command has them and they find npm packages
from the project. A
file the `foreign` names that is not there, a link that leaves the library, or
two libraries with different files at one path are `FLICK-P041`. Any other
relative file, a `.js` or one outside the source directory, stays where it is
and the output refers to it there, as for the project's own modules, so it
ships with no tarball. On the go target the build copies `pad.go` beside the
same module into the Go module, and a helper it needs goes in that file.

### Target packages of a library

A project's own target-ecosystem dependencies stay in the backend's manifest
(for JavaScript, `package.json`). A library that needs target packages at run
time names them under `[target.<name>.dependencies]`; each backend defines and
validates its own syntax. For `flick/js`, entries under
`[target.js.dependencies]` are npm package versions or ranges from the
registry, not a path, a URL or a `workspace:` protocol:

```toml
[target.js.dependencies]
left-pad = "^1.3.0"
```

`flick install` and `flick update` gather `[target.<name>.dependencies]` from
the project's manifest and from each library it depends on, directly or through
another, check that declarations for the same `(target, package)` agree
(`FLICK-P040`), and pass the selected backend's slice to that backend. For
`flick/js` (with `[tools] "flick/js" = ["pnpm"]`), the backend adds what
`package.json` lacks to its `dependencies`, creating the file if the project
has none; `pnpm` then installs and pins them as the project's own, and
`flick/js`'s `pack` command ships them in the npm manifest of an app. `--locked` fails rather
than change `package.json`.

A js build without them fails with `FLICK-P034`, which says to run
`flick install`; a build for go ignores `[target.js.dependencies]` and needs
neither Node nor pnpm.

For `flick/go`, entries under `[target.go.dependencies]` declare Go module
paths pinned to canonical semantic versions (`vMAJOR.MINOR.PATCH`):

```toml
[target.go.dependencies]
"github.com/google/uuid" = "v1.6.0"
```

`flick/go` validates each module path and version (`FLICK-P032`), checks for
conflicts across packages and against any root `go.mod` (`FLICK-P040`), writes
the required modules into the generated program's `go.mod`, and generates (or
merges from a root `go.sum`) the program's `go.sum` during the Go build.

For `flick/native`, native build and link inputs are declared structurally under
`[target.native]`:

```toml
[target.native]
stubs = ["src/native_stub.c"]
include = ["include"]
link = ["m"]
pkg-config = ["sqlite3"]
cflags = ["-DFOO=1"]
ldflags = ["-Wl,--as-needed"]
```

- `stubs` and `include` declare project-relative C99 sources and header
  directories that the compiler stages as content-addressed inputs into
  isolated host `clang` steps; changing a stub invalidates the build and step
  caches, and undeclared files are not readable by the step.
- `link` and `pkg-config` accept structural library and module identifiers
  (no leading `-` or path traversal).
- `cflags` and `ldflags` are **root-only**: the root project may pass raw
  compiler or linker flags to the pinned host tool adapter, while any
  dependency package setting `cflags` or `ldflags` is refused with `FLICK-P058`
  naming that dependency.

Two packages must name one target dependency with the
same text, and the backend's manifest (such as `package.json` or `go.mod`) with it, or the
build and `flick install` report `FLICK-P040`. The old `[js.dependencies]`
table is removed and fails with `FLICK-P057`.

### Packaging (`flick pack`)

`flick pack [--target <name>] [--out-dir <dir>]` produces up to two kinds of
release artifacts, after checking that no `todo` or `echo` remains in the
project (`FLICK-P024`) and warning on stderr if the version is too low for the
API changes or comparison with the previous release fails. To enforce the
minimum in CI, use `flick diff <tag> --check-version`. The available artifacts follow.

1. **Flick source tarball (core, backend-neutral).** Whenever `flick.toml`
   declares `[package]` (`name` and `version`), core writes a deterministic
   `<name>-<version>.tgz` (normalizing `@scope/name` to `scope-name-<version>.tgz`)
   containing `flick.toml`, the project's `source-dir` (excluding test
   companions, `.git`, `.flick`, build outputs, and target package directories),
   any declared `[package] plugin` component, and root `README*` / `LICENSE*`
   files under `package/` with zeroed timestamps and fixed permissions. stdout
   prints `<sha256>  <path>` so a dependent project can install the tarball
   directly with `flick add <name> --url <url> --sha256 <sha256>`. A library
   inheriting `[[workspace.plugins]]` is refused (`FLICK-P032`), because those
   plugins would be missing from the published manifest.
2. **Optional backend ecosystem artifact.** If the selected target backend
   declares a `pack` capability, core runs a release build, verifies every
   emitted `.iface` file (`FLICK-P020`), and delegates target packaging to that
   backend inside `.flick/pack/`. For `flick/js`, an app with `package.json`
   and `[tools] "flick/js" = ["pnpm"]` stages a production `package.json`
   (without `devDependencies` or `scripts`, with `"type": "module"`,
   `"files": ["dist"]`, and entry `bin` fields), checks JS `.iface`/`.d.ts`
   companions and explicit `exports` (`FLICK-P020`; `[target.js] typescript = true`
   is refused), verifies the pinned `packageManager` (`FLICK-P016`), and runs
   `pnpm pack`. Libraries and JS apps with `[package]` and no `package.json`
   skip `pnpm` and emit only the Flick source tarball. When a backend artifact
   has the same filename as the Flick source tarball, core keeps the Flick
   source tarball at `<out-dir>/<name>-<version>.tgz` (matching stdout) and
   moves the backend artifact to `<out-dir>/<target>/<filename>`.

Backends without a `pack` capability (such as `flick/go`) run a target-aware
frontend check and write only the Flick source tarball without requiring Node
or pnpm; invoking `flick pack` on such a project without `[package]` fails with
`FLICK-P032`.

## Scripts

`[scripts]` names commands to run in order, each a shell command (`sh -c`,
`cmd /C` on Windows) in the directory of the `flick.toml`, with the `flick`
that runs them first on `PATH`. A step `@name` runs another script of the same
file:

```toml
[scripts]
lint = ["flick fmt --check", "flick check --warnings-as-errors"]
test = "flick test"
ci = ["@lint", "@test"]
```

`flick run ci` runs one, looking in the project's `flick.toml`, then in
the workspace root's; an entry of the project with the same name runs
instead. The steps stop at the first
that fails, with its exit code. Arguments after `--` are each step's `"$@"`.

## `flick check`

Without paths `flick check` checks every module of the source and test roots
except the test companions beside the sources (see
[testing](../testing/#test-companions)). With paths it checks those files and
directories, together with every module they import, transitively; of the
companions, only one that a path names. Outside a project paths are required.

## Packages

Target-ecosystem packages are discovered by the selected backend component,
not hardcoded in the compiler. For `flick/js`, npm packages live in
`package.json` and `pnpm` installs them; the JS backend inspects
`package.json` and `node_modules/<name>/package.json` and reports any package
whose manifest names Flick sources:

```json
{ "name": "@acme/contract", "flick": { "source-dir": "src" } }
```

Each dependent compiles its modules for the target it emits, js or go, as
modules of that package. Within a repository or across targets (such as a Go
server and a JS client), a [Flick dependency](#flick-dependencies) in
`[dependencies]` shares the library without needing `node_modules` or
`package.json` on the Go side. Its modules are checked for the target and
environment of the dependent, so on go a reachable use of a js-only module is
`FLICK-P064` (unused imports do not fail). The dependent does not report the
package's warnings. Its own
modules come first: a module the project declares is not looked up in the
package.

| Problem | Diagnostic |
| - | - |
| an imported module is found nowhere while a dependency is not installed | `FLICK-P009`: run `flick install` (exit code `2`) |
| an imported module is found nowhere | `FLICK-R003`: add the package with `flick add <package>` |
| a dependency names no source, or two, or `[package]` is not semver | `FLICK-P032` |
| a library's `flick` requirement leaves this compiler out | `FLICK-P033` |
| a git or url library is not in `flick.lock` or in the store | `FLICK-P034`: run `flick install` |
| a plugin a module imports cannot be found or loaded | `FLICK-P035` |
| a plugin gave no code for a block, or failed | `FLICK-P036` |
