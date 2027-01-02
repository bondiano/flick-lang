---
title: "Virtual machine"
---

The built-in `flick/vm` target (`--target vm`) compiles Flick programs into reference-counted ownership IR (`flick-ir/src/memory/`) and executes them in process on `flick-vm` without Node.js or Go. The same VM runtime powers native CLI execution, standalone `.fvm` images, self-contained `--exe` Quickbin executables, live REPL and `--attach` hot-swap sessions, Rust and C99 embedded hosts, and browser or Node.js `wasm32` hosts (`flick-vm-wasm`).

See [REPL reference](../repl/) for interactive commands and debugging, [HTTP servers on the VM](../backends/#http-servers-on-the-vm) for listener threading and timeouts, [Native C FFI](../ffi/#the-vm-target) for the `flick.c-ffi@0.1.0` value ABI, [Plugins of the VM](../plugins/#plugins-of-the-vm) for VM plugin authoring, and [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md) for the formal specification of tiers, sessions, hot swap, and images.

## Target, CLI, and Cargo features

Select the VM target with `--target vm`, `[build] target = "vm"`, or `[build] environment = "vm/native"`.

### CLI commands

| Command | Behavior on `--target vm` |
| - | - |
| `flick run --target vm [--runtime <name>] [entry\|file.fl\|app.fvm] [--vm-tier <tier>] [--native on\|off] [--attach [addr]] [--attach-token-file <path>] [-- args…]` | Runs a project entry, standalone `.fl` file, or `.fvm` image in process. Defaults to the Engine, with native code on builds with `native-regions` (interpreted otherwise). `--attach` opens an authenticated `flick-attach/0.1` listener (off by default). In `dev`, links [VM plugins](#vm-plugins) from dependencies or bundled inside `.fvm` images (including with `--attach`). Capability flags restrict both source and `.fvm` runs. |
| `flick test --target vm [--runtime <name>] [--vm-tier <tier>] [--native on\|off] [test flags]` | Executes project tests (pure, effectful, virtual-clock, and seeded 100-draw property tests) in process, linking one instance of each package [VM plugin](#vm-plugins) per test run under the configured capability flags, and checks for zero leaked heap slots and host handles after every suite. |
| `flick build --target vm [--runtime <name>] [--tier <tier>] [--native on\|off] [--exe] [--prepared] [sandbox flags]` | Writes `.fvm` images to `out-dir` (`--profile debug\|release`) embedding any verified `[package] vm-plugin` components in `dev`, with `--prepared` also a [prepared image](#prepared-images-fvb) of each, or packs each application entry into a standalone Quickbin executable `flick-<entry>` (`flick-<entry>.exe` on Windows) when `--exe` is set. |
| `flick doctor --target vm` | Reports built-in VM availability and the default tier without checking Node.js or Go. |
| `flick repl [--runtime <name>] [--vm-tier reference]` | Runs an interactive session on the in-process VM (on Reference, the only tier the REPL runs) or attaches to a running VM process with `--attach [addr]`. |

`flick dev --target vm` and `flick inspect --emit output --target vm` are not supported and exit with `FLICK-P012`.

### Pinned programs

`flick build --target vm --store <dir>` also pins each entry's program in the content store `<dir>` and prints one `<entry> <root>` line per entry. The root, 72 hexadecimal digits, names the program's manifest: the snapshot of every package it loads, the manifest of every module in initialization order and the entry point. The `.fvm` image is stored beside it as the result of that root built by this VM and profile. Pinning needs a project with a `[package]` name and version; a build with `--store` always compiles, without the build cache.

`flick run --target vm --store <dir> --program <root>` runs that program from the store alone, whatever the checkout holds now or after it is gone. It first checks the whole closure of the root; a missing object or an object of another kind is a `FLICK-P012` error that names it, and nothing runs. A root pinned by another VM build or profile has no image for this one; build it again with `--store`.

A build cut short by a crash or a power loss leaves a miss, never another program: the next build with `--store` writes what is missing and removes the staging files that killed builds left more than an hour ago.

Every object is checked against its address when it is read. A run that finds one damaged moves it to `cas/v1/quarantine` of the store, where it stays a week for inspection, and fails with `FLICK-P012` naming the object's place and the reason; the next build with `--store` keeps it anew. In a store the process cannot write, the damaged object stays in place and each run fails the same way.

A store can also read from a remote one. Set `FLICK_STORE_REMOTE_POLICY` to the absolute path of an operator-owned JSON file with `endpoint` (HTTPS, or HTTP on 127.0.0.1), `namespace`, an optional `upload` list of object kinds (`interface`, `body`, `artifact`, `manifest`; none by default) and an optional `token_env`, the variable that holds a bearer token. The server keeps objects at `<endpoint>/<namespace>/cas/v1/objects/…`, the places they have in a local store, so a static file server over a store serves reads. An object the local store lacks is fetched, checked against its address and only then kept locally; a damaged, cut short or misdirected answer stays a miss, which `--timings` lists. A build with `--store` sends the remote only the kinds `upload` names, after asking whether it has them. Without the policy, or with `--offline`, nothing is sent. A server that does not answer within five seconds is not asked again in that run, and the build goes on from local inputs. The records of images stay in the local store: a node needs them, and fetches the objects they name.

```json
{ "endpoint": "https://cache.example.com/flick", "namespace": "team",
  "upload": ["interface", "body", "artifact", "manifest"], "token_env": "FLICK_STORE_TOKEN" }
```

```sh
flick build --target vm --store ../pins      # main 01010f01…
flick run --target vm --store ../pins --program 01010f01…
```

The same edit always gives the same root, and an edit outside the sources (a README) keeps it. Any source edit, comments included, a changed dependency or a new `[package]` version gives a new root.

### Pinned code

Each value an entry's module defines and exports is also an entry point of its program when it has closed code: it and everything it calls have canonical bodies and reach no host primitive. The build prints a `<Module.value> <group>:<member>` line for each, where the group is the 72 hexadecimal digits of its recursive code group and the member its index there. `flick run --target vm --store <dir> --code <group>:<member> -- <args>` loads that code into a fresh VM from the store alone, calls it with the arguments, each a Flick literal (numbers, `true`, `false`, strings, `()`, and lists and tuples of them), and prints the result as one.

Nothing runs until the group, the program recorded with its image and that program's whole closure resolve, and the image exports the value under the contract the program pins. A missing object, an instance member, a member past the end of its group or another image's contract is a `FLICK-P071` error. Missing objects come from the remote store when one is set; the image is trusted only through this store's own record of it, made by this VM and profile, so a node without the record cannot run the code until it pins it. An edit to the value or to anything it calls gives a new reference, and an old one keeps running its old code. `--code` runs on the Reference tier; the `run` capability options apply to the value alone, not to the program's `main`.

```sh
flick build --target vm --store ../pins      # Main.answer 01010501…:0
flick run --target vm --store ../pins --code 01010501…:0 -- 41
```

### Collecting a store

A store keeps every program pinned in it until you give one up. `flick store gc --store <dir>` removes what no pinned program needs, such as the objects of a build that was cut short, and prints a `<root> <Module>` line for each program that stays. `--unpin <root>` gives a program up first: its objects go unless another program shares them, and its images go with it. When two programs share pinned code, `--code` keeps working while either stays.

```sh
flick store gc --store ../pins --unpin 01010f01…
# 01010f01… Main
# kept 412 objects, 1830211 bytes; removed 9 objects, 40112 bytes
```

`--max-size <bytes>` sets a limit for what stays. A pinned program is never removed to meet it: the command removes the rest, says how much the programs take and exits with 1.

Nothing is removed while another process uses the store. A build with `--store` holds the store from its first object to its last record, and a run holds it until the program is loaded. The command then says that the store is in use and exits with 1 without waiting. The operating system ends the hold of a process that crashes or is killed, so there is nothing to clean up by hand and no time limit. A program that already runs has everything in memory.

Nothing is removed either when a pinned program does not read whole, or when the store holds files of another version of Flick. The error is a `FLICK-P012` that names the program: build it again with `--store`, or give it up. Collect a store only when every Flick that uses it is newer than 0.5.0, since older ones do not hold it. A store on a network filesystem needs one that supports file locks between machines.

### Choosing a runtime

The `--runtime` flag overrides `runtime` in the `[target.vm]` table of `flick.toml`. The default is `dev`. The runtime limits the available services and acceleration. Select the build profile, execution tier and sandbox grants separately.

| Runtime | Cargo feature | Services |
| - | - | - |
| `server` | `dist-server` | HTTP listener and worker threads. Runs without a display. |
| `client` | `dist-client` | Graphics, windows, input and outbound networking. No HTTP listener. |
| `mobile` | `dist-mobile` | Embedded VM for iOS and Android. The app supplies drawing and touch input. |
| `dev` | `dist-dev` | Server and client services. The CLI provides the REPL, debugger, hot swap and opt-in attach. |

All four builds include Reference and the Engine. The `server`, `client` and `dev` builds also include native regions and C FFI. SQLite is opt-in. Opening a database without SQLite returns `Unavailable`. In `dev` (when built with `vm-plugins`), the embedded CLI links package VM plugins across `flick run`, `flick test`, `.fvm` images (`flick build` embeds verified components and `flick run app.fvm` re-verifies them under the active capability flags), `flick repl`, and `--attach` sessions. Standard `server`, `client`, and `mobile` builds omit `vm-plugins`.

Outbound `Http.FetchClient` calls use the existing Node.js 24 bridge and its worker files from the checkout. Run such an image with `flick-vm run --tier reference app.fvm` in an unrestricted sandbox. An explicit Engine selection never switches to Reference. A standalone Quickbin requires a program free of bridge dependencies. Pure applications and the native HTTP listener run without Node.js.

The embedded VM also enforces the selected service set on image loads, REPL evaluation and hot swap. Granting `net` cannot add an HTTP listener to a client. A server still respects a sandbox denial of `net`. A device error occurs separately when an available service tries to open a device.

Build each distribution in a separate Cargo invocation with one `dist-*` feature. Copy `flick-vm` into the selected distribution's directory before building the next one. Mixed features can yield a `custom` build. Run `just vm-runtime-matrix` to check all four distributions on the build host. The `--runtime-info` flag prints version 1 JSON with the platform, image format, host ABI, compatibility hashes, services and execution modes. It does not start an application, probe hardware or inspect permissions.

```sh
cargo build -p flick-vm --bin flick-vm --no-default-features --features dist-client
target/debug/flick-vm --runtime-info
flick run --target vm --runtime client
FLICK_VM_BIN="$PWD/target/debug/flick-vm" flick build --target vm --runtime client --exe
```

### Release archives and installation

Each compiler release publishes separate standalone VM archives for every desktop and server target triple (`x86_64` and `aarch64` on Linux, macOS, and Windows; `.tar.gz` on Unix, `.zip` on Windows), each with a companion `.sha256` checksum, `manifest.json`, and (on native host builds) `runtime-info.json`:

| Archive | Distribution | Contents and purpose |
| - | - | - |
| `flick-<target>.{tar.gz,zip}` | `dev` + CLI | `flick`, legacy sibling `flick-vm` (`dev`), `runtimes/dev/flick-vm[.exe]`, and `seed/` packages. |
| `flick-vm-server-<target>.{tar.gz,zip}` | `server` | Headless `flick-vm` (`dist-server`: HTTP listener + native host + FFI + native regions; zero `wgpu`/`winit`/window-system crates). |
| `flick-vm-client-<target>.{tar.gz,zip}` | `client` | Desktop `flick-vm` (`dist-client`: `wgpu` + `winit` graphics/windows/input + native host + FFI + native regions; no HTTP listener). |
| `flick-vm-dev-<target>.{tar.gz,zip}` | `dev` | Full development `flick-vm` (`dist-dev`: both server and client services). |
| `flick-vm-<target>.{tar.gz,zip}` | `dev` (legacy alias) | Byte-identical alias of `flick-vm-dev-<target>` for existing installers and scripts. |

Install multiple runtimes side by side under `<install-dir>/runtimes/<name>/flick-vm[.exe]` so `flick build --target vm --runtime server|client|dev --exe` finds the matching distribution automatically without setting `FLICK_VM_BIN`:

- **GitHub Action (`bondiano/flick-lang`):** pass `vm-runtimes: server,client` (the CLI archive already bundles `runtimes/dev/`).
- **Shell installer (`install.sh`):** set `FLICK_VM_RUNTIMES=server,client` alongside the normal install, or set `FLICK_VM_ONLY=server` (or `client`/`dev`) to install only a standalone VM distribution.
- **Local staging and verification:** run `just vm-release-verify` (uses `tools/release/vm-archives.mjs` and `tools/release/vm-archives-verify.mjs`) to stage all archives locally, unpack into a fresh directory, verify checksums, service admission/refusals, relocated Quickbins, normal dependency trees, and the `wasm32` audit without publishing. Verification reports keep **recording host** (`SimGpu`), **software adapter** (`FLICK_TEST_GPU=1` Lavapipe/WARP offscreen rendering), and **real presentation** (interactive desktop display) strictly separate.

Target restrictions: `mobile` (`dist-mobile`) is distributed as the `flick-vm-c` static library rather than a standalone executable archive; browser `wasm32` uses `flick-vm-wasm`; SQLite remains an opt-in source build (`--features sqlite`).

### Embedding on iOS and Android

[Starloom](https://github.com/bondiano/flick-lang/tree/main/examples/vm-mobile) is a game written entirely in Flick. You can connect the stars in one continuous stroke or tap them individually. One module exports `viewport`, `init`, `update` and `view`. The VM keeps the model and calls `view` to get a list of `Vm.Canvas` drawing commands. The iOS and Android views draw the cached frame with platform APIs.

The [mobile host](https://github.com/bondiano/flick-lang/tree/main/vm/mobile) passes single-finger events from `Vm.Touch` to `update` in logical coordinates. A tap produces `Tap x y`. A drag starts with `DragStart x y` at the original press, continues with `DragMove x y` and finishes with `DragEnd x y` or `DragCancel`. The release position can differ from the last move. Check the segment between samples to catch targets crossed during fast drags.

Run `just vm-mobile test` from the repository root to test all four levels and the host without mobile SDKs. After installing the platform toolchains, run `just vm-mobile both` to build an iOS Simulator app and an ARM64 Android APK under `target/mobile/starloom/`. The build verifies that both contain the same `main.fvm`. To package a different Flick library, pass its project directory and app name, for example `just vm-mobile both vm/mobile/tests/probe Counter`.

To embed Flick in your own app, build the image once and compile the C library for each target you need. Install the corresponding Rust targets and configure Xcode or the Android NDK first. Use `aarch64-apple-ios` for a physical iPhone.

```sh
flick build --project examples/vm-mobile --target vm --runtime mobile --out-dir target/vm-mobile/image
cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --target aarch64-apple-ios-sim --crate-type staticlib
cargo rustc --locked -p flick-vm-c --lib --features dist-mobile --target aarch64-linux-android --crate-type staticlib
```

`--runtime mobile` checks the image against the mobile service set. The Engine interprets bytecode and rejects `--native on`. Reference ignores the flag. The Cargo feature `dist-mobile` on `flick-vm-c` enables `flick-vm/dist-mobile` with `record-shapes`. It omits the native OS host, HTTP listener, Node.js bridge, VM plugins, dynamic C FFI and JIT. The C embedding API remains available. The app owns the window and input loop, so images that require `Vm.Window`, `Vm.Graphics` or `Vm.Input` fail the service check.

### Manifest options (`[target.vm]`)

All VM target flags are configurable persistently under `[target.vm]` in `flick.toml` (CLI flags override manifest values; invalid keys or values fail with `FLICK-P058`):

```toml
schema-version = 1

[project]
kind = "app"
entry = "App.Main"

[build]
target = "vm"
environment = "vm/native"

[target.vm]
runtime = "dev"
tier = "engine"
native = true
exe = false
prepared = false
capabilities = "all"
allow-capability = []
deny-capability = []
# Optional Quickbin (`--exe`) resource caps:
# fuel = "100000"
# heap-bytes = "16777216"
# wall-time = "5s"
# max-stack-depth = "512"
```

| Key | CLI flag (`verb`) | Values | Default |
| - | - | - | - |
| `runtime` | `--runtime` (`build`, `run`, `test`, `repl`) | `"server"`, `"client"`, `"mobile"`, `"dev"` | `"dev"` |
| `tier` | `--tier` (`build`, `run`, `test`), `--vm-tier` (`run`, `test`, `repl`) | `"reference"`, `"engine"` | `"engine"` (`"reference"` in `repl`) |
| `native` | `--native on\|off` (`build`, `run`, `test`) | boolean; the Engine only, Reference ignores it | `false` for `mobile`, otherwise `true` with `native-regions` and `false` without it |
| `exe` | `--exe` (`build`) | boolean | `false` |
| `prepared` | `--prepared` (`build`) | boolean; has no effect with `exe` | `false` |
| `capabilities` | `--capabilities` (`build`, `run`) | `"all"`, `"pure"`, `"untrusted"` | `"all"` |
| `allow-capability` | `--allow-capability` (`build`, `run`, repeatable) | list of `fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input` | `[]` |
| `deny-capability` | `--deny-capability` (`build`, `run`, repeatable) | list of capability names above | `[]` |
| `fuel` | `--fuel` (`build`) | positive integer string | unlimited |
| `heap-bytes` | `--heap-bytes` (`build`) | positive integer string (bytes) | unlimited |
| `wall-time` | `--wall-time` (`build`) | duration string (`"500ms"`, `"5s"`, `"2m"`, or ms) | unlimited |
| `max-stack-depth` | `--max-stack-depth` (`build`) | positive integer string | unlimited |

### Environment guards and `Vm.Host`

`flick/vm` publishes the tag `vm` and built-in host `native` (`vm/native`, also packaged in [`packages/vm-host`](https://github.com/bondiano/flick-lang/tree/main/packages/vm-host)). Gate packages with `[package] when = "vm"` or individual modules with `@when "vm"`. `Vm.Host` exports native Rust host layers (`live`, `console`, `clock`, `random`, `environment`, `arguments`, `process`, `file`, `file_system`):

```flick
@when "vm"
module App.VmMain exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "ready"
```

### Native windows

The native VM supports GPU buffers, textures, WGSL shaders, bind groups, render pipelines, pure Flick render-pass command recording, and native windows via [`Vm.Graphics`](../../api/vm.graphics/), [`Vm.Window`](../../api/vm.window/), and [`Vm.Input`](../../api/vm.input/) (`wgpu` 27 and `winit` 0.30). See [VM graphics and windows](../vm-graphics/) for the full guide, runtime/capability matrix, resource lifetime rules, and offscreen/Quickbin workflows.

Run the [triangle example](https://github.com/bondiano/flick-lang/tree/main/examples/vm-triangle) or [window clear example](https://github.com/bondiano/flick-lang/tree/main/examples/vm-window) on a graphical desktop (Space toggles colors; Escape or the close button exits):

```sh
flick run --project examples/vm-triangle --runtime client
```

The `server` and `mobile` runtimes reject graphics programs before `main` with `FLICK-P012`, JS/Go targets report `FLICK-P064`, and the WebAssembly host has no native graphics or window services. Rust embedders use `flick_vm::run_with_windows` on the main thread.

### SQLite (`Vm.Sqlite`)

`Vm.Sqlite` in `packages/vm-host` gives a program one SQLite connection through the `Sqlite` service. It needs a `flick` or `flick-vm` built with the `sqlite` Cargo feature, which compiles SQLite from source and links it statically; official releases do not enable it. Without it, on the deterministic host and on `wasm32`, opening a database fails with the reason `Unavailable` and a message saying why. On the JS and Go targets the module is gated by `@when "vm"`, so a use of it is `FLICK-P064`.

- `memory`, `file path` and `layer config` open the connection, and the end of their `provide` closes it. `config path` is read-write, creates a missing file and has no timeout; `":memory:"` is a private database in memory.
- `query sql params` returns the column names and rows of one statement, and `execute sql params` how many rows it inserted, updated or deleted. Parameters are positional (`?`, `?NNN`). Values are `Null`, `Integer Int64`, `Real Float`, `Text String` and `Blob Bytes`, as SQLite stores them. A statement is prepared, run and finalized within the call, so nothing of it outlives the call.
- `fetch query`, `fetch_read query` and `apply query` run checked `Sql.Query Sql.Sqlite c r` queries and statements in a project whose `[sql] dialect` is `"sqlite"` (`fetch` for `HasRows`, `fetch_read` for `Read` + `HasRows`, `apply` for `Write`), decoding each row by its inferred result types and reporting mismatches as `Sql.EncodeError` or `Sql.DecodeError` (see [SQLite](../sql/#sqlite)).
- `transaction body` commits when `body` succeeds and rolls back when it fails or is interrupted. Inside another transaction it is a savepoint, so its failure undoes only its own writes. Statements other fibers run on the connection wait until the transaction ends.
- A failure is `SqliteError { reason, code, message }`: `reason` is `Unavailable`, `AccessDenied`, `Interrupted`, `Busy`, `Constraint` or `Failed`, and `code` is SQLite's extended result code, or `0` when the host refused before SQLite ran.
- A database file needs the `fs` capability, which the host checks before SQLite opens or creates anything; a database in memory needs none. A statement cannot open another file: `ATTACH` of a file, `VACUUM INTO`, the `temp_store_directory` and `data_store_directory` pragmas and `load_extension` fail with `AccessDenied` before SQLite touches the file. `ATTACH ':memory:'` and a plain `VACUUM` work.
- Statements run on the VM thread. A long one stops when the VM's host interruption is raised (`SIGINT` or `SIGTERM` under `flick run` and Quickbins, or an embedder's flag) when `statement_timeout_ms` of its `config` passes, or when the sandbox's `wall_time` budget runs out; the VM then interrupts its fiber or ends, and an open transaction rolls back. `Fiber.interrupt` or a `timeout` from another fiber cannot stop a statement that is running and takes effect when it returns. A connection waits up to 5 seconds for a lock another connection holds, then fails with `Busy`.

```flick
# import Bytes exposing (Bytes)
# type Value = Null | Integer Int64 | Real Float | Text String | Blob Bytes
# instance Show Value =
#   let show _ = "value"
# type alias Rows = { columns : List String; rows : List (List Value) }
# type alias Failure = { code : Int; message : String }
# type error SqliteError = SqliteError Failure
# service Sqlite =
#   run_query : String -> List Value ->{Async; SqliteError} Rows
#   run_execute : String -> List Value ->{Async; SqliteError} Int
# file : String -> Layer none {SqliteError} {Sqlite}
# let file _ = Layer.effect Sqlite (task { Fail.fail (SqliteError { code = 0; message = "" }) })
# query : String -> List Value ->{Async, Sqlite; SqliteError} Rows
# let query = Sqlite.run_query
# execute : String -> List Value ->{Async, Sqlite; SqliteError} Int
# let execute = Sqlite.run_execute
# transaction : (Eff {Sqlite | r} e a)^c ->{Async, Sqlite | r; SqliteError | e} a
# let transaction body = await body
#
@when "vm"
module App.Notes exposing (main)

import Host
import Platform

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  try
    provide file "notes.db" {
      ignore (execute "CREATE TABLE IF NOT EXISTS notes (body TEXT)" [])
      transaction (task { ignore (execute "INSERT INTO notes VALUES (?)" [Text "hello"]) })
      Platform.stdout_line (show (query "SELECT count(*) FROM notes" []).rows)
    }
  with
  | SqliteError failure -> Platform.stdout_line failure.message
```

### Cargo features

| Crate & feature | Default | Capability |
| - | - | - |
| `flick-vm`: `native-host` | yes | Native OS services (`rustix`, filesystem, child processes, attach sockets, live wall clock). Disabled on `wasm32`. |
| `flick-vm`: `record-shapes` | yes | Structural record shape tables and shape-transition caches. Enabled in `flick-vm-wasm`. |
| `flick-vm`: `http` | yes | Native `Http.Server` listener and worker threads (implies `native-host`). Without it, `Http.Server.serve` fails at target check (`FLICK-P012`). |
| `flick-vm`: `graphics` | yes | Native GPU device and queue through `wgpu`. Implies `native-host`. |
| `flick-vm`: `window` | yes | Native windows, frame presentation and input through `winit`. Implies `graphics`. |
| `flick-vm`: `sqlite` | no | `Vm.Sqlite`: SQLite 3.54 compiled from source by `rusqlite` and linked statically (implies `native-host`; needs a C compiler; about 2 MB of the binary). Without it, opening a database fails with `Unavailable`. |
| `flick-vm`: `ffi` | yes | In-process C shared library FFI on Linux, macOS and Windows (`libloading`, `libffi`, `flick.c-ffi@0.1.0`; implies `native-host`). Without it or on `wasm32`, C FFI bindings fail at target check (`FLICK-P012`). |
| `flick-vm`: `wasm-region-emit` | via `native-regions` | Pure-Rust `wasm-encoder` emitter and pluggable `RegionBackend` seam for the Engine's native loops and pure regions (no `wasmtime`/`wasmparser` dependency). Enabled in `flick-vm-wasm`. |
| `flick-vm`: `native-regions` | yes | The Engine's native code on native hosts via `wasmparser` validation and `wasmtime` + Cranelift compilation (implies `wasm-region-emit`). |
| `flick-vm`: `vm-plugins` | no (`flick` enables via `vm`) | `flick:vm-plugin@0.1.0` component host (`wasmtime` component model on native; JS-transpiled `jco` bridge in `flick-vm-wasm`). |
| `flick`: `vm`, `http`, `graphics`, `window`, `ffi`, `native-regions`, `sqlite` | `vm`, `http`, `window` (default) | CLI integration for `--target vm`; `sqlite` turns on `flick-vm`'s `sqlite` for `flick run --target vm`, while a Quickbin takes SQLite from the `flick-vm` it is packed onto. A `flick` built with `--no-default-features` excludes the VM and reports `FLICK-P013` on `--target vm`. |

### Workspace crates

`flick-vm` is a facade crate that re-exports the public VM API and forwards all Cargo features above over seven internal workspace crates with Cargo-enforced acyclic boundaries:

| Crate | Path | Responsibility and safety boundary |
| - | - | - |
| `flick-vm-heap` | `vm/heap/` | The Engine heap's word buffer, which can be pinned at a fixed address and serve as the memory of WebAssembly instances (`unsafe` isolated to `vm/heap/src/reserve.rs`; `wasm32`-clean without pinning). |
| `flick-vm-core` | `vm/core/` | Shared values, reference-counted `Heap`, Engine NaN-boxed 8-byte `FlatVal`/`FlatHeap` (`vm/core/src/flat/`), interned tags/fields/shapes, causes, record shapes, heap snapshots, debugger state, and sandbox capability/limit types (`#![forbid(unsafe_code)]`, `wasm32`-clean). |
| `flick-vm-stdlib` | `vm/stdlib/` | Tier-neutral hooks, pure primitives, CLI command engine, cooperative runtime helpers, safe FFI ABI types, and pure/deterministic host seams (`#![forbid(unsafe_code)]`, `wasm32`-clean). |
| `flick-vm-kernel` | `vm/kernel/` | Shared runtime semantic kernel (fibers, groups, handlers, continuations, layers, scopes/arenas, generators, coordinators, recovery, unwinding, lazy cells, resources, scheduler, cleanup, debugger, sandbox, and foreign-call hooks) parameterized over tier representation traits (`#![forbid(unsafe_code)]`, `wasm32`-clean). |
| `flick-vm-reference` | `vm/reference/` | Reference AST/CFG executor and Lean rule tracing; depends only on `flick-vm-core`, `flick-vm-stdlib`, and `flick-vm-kernel` (`#![forbid(unsafe_code)]`, `wasm32`-clean). |
| `flick-vm-engine` | `vm/engine/` | Engine register bytecode compiler, preparation passes, verifier, register machine, and `native/` emitter/Cranelift backend; depends only on `flick-vm-core`, `flick-vm-stdlib`, and `flick-vm-kernel`, and with `native-regions` on `flick-vm-heap` (`#![forbid(unsafe_code)]`, `wasm32`-clean under `wasm-region-emit`). |
| `flick-vm-host` | `vm/host/` | Native OS host services (`http`, `graphics`, `window`, `sqlite`, filesystem/process/clock/env/random, Node `HostBridge`), HTTP worker VM, and C FFI (excluded on `wasm32`; `unsafe` isolated to `vm/host/src/ffi/raw.rs`). |
| `flick-vm` | `vm/flick-vm/` | Public facade, `VmSession`, `.fvm` image codec/verifier, `--attach`, `embed`, `repl_host`, `plugins`, Quickbin packaging, and standalone `flick-vm` executable (`#![forbid(unsafe_code)]`). |

### Native vs. browser `wasm32` runtime

| Aspect | Native (`flick-vm` / `flick`) | Browser & Node `wasm32` (`flick-vm-wasm`) |
| - | - | - |
| Native code | `wasmtime` + Cranelift (`native-regions`), `wasmparser`-validated | `wasm-region-emit` + `RegionBackend` synchronous host `WebAssembly.Module`/`Instance` (`native: true` default) |
| Native compile trigger & stack cap | `flick run`, `flick test` and `flick-vm run` without limits or `--stats-json`: loops at prepare time, functions after the interpreter ran `4` calls, or turns of loops with calls, for each instruction of the program. Other runs: everything at prepare time | Functions after the same number of calls, loops from a span of `64` or `4` hits; call-frame stack budget capped at `512` (`MAX_BROWSER_STACK_BUDGET`) |
| Native bailout fallback | The interpreted Engine goes on from the place where native code stopped; after a trap or a full stack it runs the call again with its original inputs. Neither leaks | The same |
| Wall-clock limit | `SystemWallClock` (`std::time::Instant`) | JS `performance.now()` monotonic clock |
| OS services (`http`, `graphics`, `window`, `ffi`, `fs`, `process`, `wasmtime`) | Available when feature-enabled | Absent (`wasm32` pulls zero OS or Cranelift dependencies); host supplies JS `HostCallbacks` (console, clock, random, env, and `Capability::Net`-gated `fetch`) |

## Execution tiers

For architecture diagrams, the boundary between Lean proofs and differential checks, measured performance charts, runtime comparisons, and guidance on choosing flags, see [VM execution tiers](../../handbook/vm-tiers/).

Reference executes over the counted `reference::Heap`, whereas the Engine executes over the compact NaN-boxed `FlatVal` (`<= 8` B) and `FlatHeap` (`vm/core/src/flat/`) via `vm/kernel` representation traits (checking zero live objects on `finish` without a tracing GC), marshaling to and from cold `Heap`/`Value`/`Data` at FFI, plugin, host-service, session, and `.fvm` image boundaries while delegating standard-library and host primitives to `flick_vm::stdlib`. The `.fvm` image format, CLI flags, and external embedding contracts are unchanged (`--vm-tier reference` keeps `reference::Heap` verbatim). Select a tier with `--vm-tier reference|engine` (`--tier` on `build`, `tier` in `[target.vm]`); `--native on|off` (`native` in `[target.vm]`) decides whether the Engine also runs native code. Each value from before the rename fails with `FLICK-P058` naming its replacement: `0` and `tier0` became `reference`, `1` and `tier1` became `engine --native off`, `2` and `tier2` became `engine`.

| Tier | Mechanism | Guarantees and boundaries |
| - | - | - |
| **Reference** (`vm/reference/src/`) | Reference-counted AST/CFG stepping interpreter directly executing `flick_ir::memory::Program` (`dup`/`drop`/`reuse`, C0–C6 scope close, LIFO finalizers, cooperative fibers) over `Heap`/`Value` | The executable specification: its rules are one to one with the Lean memory machine. Default for `flick repl` and the oracle of differential suites and Lean trace certificates (`just model-certs`). |
| **Engine** (`vm/engine/src/`) | Flat register bytecode VM over contiguous 8-byte NaN-boxed `FlatVal` registers (`<= 8` B, including unboxed nullary constructors via `FlatVal::nominal`), `FlatHeap` compact inline headers/slots with interned `TagId`/`FieldId`/`ShapeId` tables (zero string allocations on construct/match/field hot paths; debug-only generation validation), lists that keep the fields of up to 8 per record, tuple or single-constructor value side by side, inline `IntBit` bitwise/shift instructions (`Int` and `Int64`, zero frame push or heap allocation on `Int` bitops), batched inner dispatch (`run_fast_batch`) including `MatchBranch`, `MatchFlag`, `SwitchTag`, and `UnpackOwned`, and lean `Frame` windows: `prepare_base` translation, seventeen preparation passes (closed dictionary pooling `LoadPool`, closure capture/dictionary specialization `ClosureSpec`, direct multi-argument calls and in-place tail calls `CallDirect`/`TailCallDirect` including pooled static closures, scalarized aggregate arguments and multi-register returns `ReturnMulti` (including 2-tag sum returns for `Option`/`Result` across direct calls via `opt_tagged_return`), short pure application splicing `GuardInlined` + tail forwarding, owned projection elision `UnpackOwned` + `Reuse` cell retagging, scalar integer `OpClass::Tail` register handlers `PerformScalar`, fused `try` calls `TryCall` + pure `Unit` tail-arm memoization `PerformUnitMemo`, intra-frame join-call splicing `join_calls` for non-escaping helper branches, `Option` / `Result` combinator chain fusion `adt_fuse` (splicing standard `Option.{map,filter,bind,with_default,is_some,is_none}` and `Result.map`, folding constructor-to-match sites, promoting `Project`+`Drop` to `ProjectOwned`, inlining single-def callbacks, and folding constant boolean branches), fused `List.at` (including `List.head` and `List.last`) and `String.{char_code_at, code_point_at, char_at, at}` + `Option` match / `Option.with_default` lowering `ListGetBranch` / `StringCharCodeAtBranch` (skipping one-unit string materialization on unused `Some _` presence checks), fused list-iterator advancement and pattern binding `SeqNextBranch` with generator fallback, pooled-dictionary recursive worker specialization and forwarding-stub folding `dict_spec`, constructor-match unpacking plus fused 3-way `PrimitiveCompare` + `Ordering` branching `CompareOrdBranch` for allocation-free `OrderedMap.get` lookups, fused canonical primitive-key `HashMap.lookup` + immediate `Option` consumer lowering `HamtGetBranch` with custom-witness fallback, and O(1) indexed multi-way tagged constructor dispatch `SwitchTag`), plus intra-block peephole fusion (including `Literal`/`ReadCell` operands in `IntBit`) | Never falls back silently to Reference: any reachable unsupported operation fails `engine::prepare` up front with `FLICK-P012` and its source span. Every optimization guard miss falls back cleanly to unspecialized bytecode. With `--native off` the Engine only interprets this bytecode. |
| **Engine, native code** (`vm/engine/src/native/`) | Compiles only `verify_bytecode`-verified eligible 32-bit integer loops (including `Int` bitwise/shift ops, structured forward `if`/`match` branches with mutable slot updates, period unrolling `2..=8`, exact `numeric-policy`) and eligible pure regions — including `Int` and `Int64` arithmetic/negation/bitwise/shift/comparisons (`IntBit`), unboxed `i64` fast paths, `OBJ_I64`/`OBJ_U64` inline unboxing/comparisons, inline `ListGetBranch` bounds-checked reads over `$list` and `OBJ_LIST_SLICE`, inline `StringCharCodeAtBranch` bounds-checked UTF-16 code-unit, code-point (surrogate-pair), and one-unit string reads (`char_code_at`, `code_point_at`, `char_at`, negative-indexed `at`) over ASCII `OBJ_STRING` and `OBJ_UTF16` (skipping string allocation on presence-only reads, with zero-alloc UTF-8 host fallback), inline `SeqNextBranch` list-iterator advancement over `OBJ_LIST_ITER` (guarding before advancing), inline 3-way `CompareOrdBranch` (`Int` fast path with `PrimitiveCompare` fallback), O(1) `BrTable` `SwitchTag` dispatch over `TAG_NOMINAL` and `OBJ_TAGGED` constructors, and fixed-width conversions/bitwise ops (`ToInt8`..`ToUInt64`, `ToFloat32`, `ToFloat64`, `Int64Bit*`, `Int64Shift*`) under exact `numeric-policy` — into core WebAssembly importing only from `"flick_vm"`. Regions run over the VM heap itself: they read its objects in place and make new ones there, which the heap takes over when the call returns or is left, so nothing is copied. They also compute with `BigInt`, raise typed errors and catch them with `try`, and read and write variables and `Ref`; where a call has to run again, the older ones get back what they held. The Engine goes on with an error that leaves the region. A loop of a function that is not native itself runs in a region of its own. In `wasm32` they share the memory of the VM. | On by default for `flick run`, `flick test`, `flick build --target vm --exe`, `flick-vm run` (builds with `native-regions`), and `flick-vm-wasm` (`native: true`). Runs via `wasmtime` + Cranelift natively or host `WebAssembly` in `wasm32`. A run starts in the interpreter, which counts its calls; once there are enough of them for the size of the program, the Engine compiles all of it, on another thread or, in `wasm32`, in place. A run with limits or `--stats-json` compiles it before it starts. On a guard miss or at a fuel boundary the interpreted Engine goes on from the same place; after a trap or at the stack cap it runs the call again with the original inputs. Neither leaks. While other fibers or timers wait, a call runs natively for less than a millisecond at a time; with a virtual clock, as in tests and in the browser, it stays interpreted then. Region entries that repeatedly bail out or do too little work per call back off for the rest of the run. |

### Functions that do not allocate

The Engine confirms [`@no_alloc`](../syntax/#functions-that-do-not-allocate) on
the bytecode it is about to run, after every preparation pass and with every
function the marked one enters. `flick check`, `flick build`, `flick run` and
`flick test` stop with `FLICK-T145` at the place that allocates, and an image or
a session is checked again when the Engine prepares it.

While a confirmed function runs, the VM asks the system for no memory. It takes
the stack for the whole call on entry, before the first instruction, and
interprets the function: a marked function is not compiled to native code.

| In a marked function, or in what it calls | On the VM |
| - | - |
| `Int`, the narrow integers, `Float`, `Float32`, `Bool`, constructors without fields | confirmed |
| reading fields and the parts of tuples and constructors, also by `match` | confirmed |
| `List.length` and `List.get`, `Bytes.length` and `Bytes.get`, `Buffer.Local.length` and `set`, `Ref.get` and `Ref.set` | confirmed |
| `match List.at i xs with` an arm for `Some x` and one for `None`, whose `Some` is never built | confirmed |
| calls of known functions with up to eight arguments, recursion as the last step | confirmed |
| comparing with a text, `BigInt` or 64-bit literal, in a pattern or with `==` | confirmed |
| a record, tuple, list, closure, `Some x` or another constructor with fields | refused |
| arithmetic on `Int64`, `UInt64` and `BigInt`, which the VM keeps in objects | refused |
| a text or `BigInt` literal as a value | refused |
| `let mut`, `while` and `for` | refused: write the loop as a recursion |
| `==` on records, tuples, lists and constructors with fields | refused: compare the fields |
| a list pattern, or alternatives, that give names | refused |
| recursion before the last step | refused: its stack has no bound |
| a function value, a partial application, a method of an instance not known here | refused |
| an arena or a buffer pool, also `acquire`, `release` and access to a leased slot | refused: the lease comes in an object of its own, and reading an element may make one |
| other effects, host functions, plugins and C functions | refused |
| a top-level value that is computed at its first read | refused if computing it allocates |

Outside the demand are a defect, running out of fuel or of another limit, the
debugger and the profiler. A call that a release build computes at compile time
runs nothing, so it demands nothing.

A list of records can keep their fields side by side instead of an object for
each, and then an item taken out as a whole needs a new object. So when a marked
function takes items out with `List.at`, all lists of the program keep objects.

Reference is the executable specification and allocates freely, so it refuses to
call a marked function: `flick run --vm-tier reference`, `flick repl` and the
Rust and C embedding APIs, which run on Reference, answer with an error that
names `@no_alloc`. The rest of the program works there. Write
`@no_alloc when wasm` if only direct WebAssembly has to give the guarantee.

## Guarantee matrix

Every guarantee below states its exact verification status:

- **Proved in Lean** — mechanized in [`formal/`](https://github.com/bondiano/flick-lang/blob/main/formal/README.md) (`just lean`, zero `sorry`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only, pinned in [`Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean)). **A Lean theorem proves a property of the formal mathematical model, not of the Rust compiler (`flick-core`), the Rust VM (`flick-vm` / `flick-vm-wasm`), or the JS and Go runtimes.**
- **Proved with Aeneas** — [Aeneas](https://github.com/AeneasVerif/aeneas) translates the Rust itself to Lean, where every function of it is proved against specifications that import `formal/` (`just aeneas`, the `Aeneas` CI job). The translation and its models of the Rust library are trusted.
- **Differential** — Rust VM execution cross-checked against Reference, `flick-model`, per-program Lean certificates (`just model-certs`), or other targets; never a mechanized proof of the implementation.
- **Tested** — established by unit, integration, CLI, browser E2E, fuzz, or performance-budget test suites.

| Guarantee | Status | Proof or test |
| - | - | - |
| Reference memory-IR determinism, validated progress, LIFO C0–C6 finalization, one-shot continuation defect/discontinuation, exhaustive op/instruction rules, and sound trace replay | **Proved in Lean** | [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/Formal/MemoryMachine.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/MemoryMachine.lean), [`formal/Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean) |
| Engine unfused bytecode translation (`translate_correct`), seventeen modeled preparation passes (`optimizeAll_sim`, `optimizeAll_translate_correct`), and `FlatHeap` value/heap refinement (`flatBytecode_run_refines`) | **Proved in Lean** | [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md), [`formal/Formal/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode.lean), [`formal/Formal/Bytecode/Opt/Pipeline.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Bytecode/Opt/Pipeline.lean), [`formal/Formal/FlatHeap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/FlatHeap.lean), [`formal/Formal/Axioms/Bytecode.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Bytecode.lean), [`formal/Formal/Axioms/Memory.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms/Memory.lean) |
| Hot-swap scheme subsumption (`SchemeSubsumes`), two-version frame typing preservation, progress, and atomic migration rollback | **Proved in Lean** | [`docs/formal/hot-swap.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/hot-swap.md), [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md), [`formal/Formal/HotSwap.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/HotSwap.lean), [`formal/Formal/Axioms.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/Axioms.lean) |
| `Int` `+`, `-`, `*`, `/`, `%` (`wrap 32`, `safeDiv` and `safeRem` of the numeric policy), the NaN-boxed value word (tags, payloads, nominal packing), and the header words and block sizes of heap objects (`flick-scalar`) that the flat heap and native regions use | **Proved with Aeneas** | [`docs/formal/aeneas.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/aeneas.md), [`flick-scalar/proof/Spec.lean`](https://github.com/bondiano/flick-lang/blob/main/flick-scalar/proof/Spec.lean), [`formal/Formal/NumericPolicy.lean`](https://github.com/bondiano/flick-lang/blob/main/formal/Formal/NumericPolicy.lean) (`just aeneas`) |
| Rust Reference trace certification in Lean & exhaustive IR op-to-rule coverage | **Differential** | [`flick-model/tests/memory_certs.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/memory_certs.rs), [`vm/flick-vm/tests/lean_rules_coverage.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/lean_rules_coverage.rs) (`just model-certs`) |
| Engine vs. Reference, base translation certificates, preparation-pass guard fallbacks & `flick-model` / kernel conformance | **Differential** | [`flick-model/tests/bytecode_certs.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/bytecode_certs.rs), [`vm/engine/src/lean_cert_tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/engine/src/lean_cert_tests.rs), [`flick-model/tests/model/memory_tier1_diff.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_tier1_diff.rs), [`flick-model/tests/model/memory_tier1_diff_gen.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_tier1_diff_gen.rs), [`vm/flick-vm/tests/engine_opt_benches.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_opt_benches.rs), [`vm/flick-vm/tests/engine_numeric.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_numeric.rs), [`vm/flick-vm/tests/engine_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_effects.rs), [`vm/flick-vm/tests/list_sort_native.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_sort_native.rs), [`vm/flick-vm/tests/list_sort_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_sort_effects.rs), [`vm/flick-vm/tests/list_ops_native.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_ops_native.rs), [`vm/flick-vm/tests/list_ops_effects.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_ops_effects.rs), [`vm/flick-vm/tests/list_get_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/list_get_fused.rs), [`vm/flick-vm/tests/ordered_map_lookup.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/ordered_map_lookup.rs), [`vm/flick-vm/tests/tagged_sum_returns.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/tagged_sum_returns.rs), [`vm/flick-vm/tests/option_chain_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/option_chain_fused.rs), [`vm/flick-vm/tests/result_map_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/result_map_fused.rs), [`vm/flick-vm/tests/hamt_get_fused.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hamt_get_fused.rs), [`vm/flick-vm/tests/engine_async_scopes.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_async_scopes.rs), [`vm/flick-vm/tests/engine_unwinding.rs`](https://github.com/bondiano/flick-vm/tests/engine_unwinding.rs), [`vm/flick-vm/tests/engine_generators_layers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_generators_layers.rs), [`vm/flick-vm/tests/engine_race_timeout.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_race_timeout.rs), [`vm/flick-vm/tests/kernel_primitives.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/kernel_primitives.rs) (`just language-vm`, `just vm-cases`, `just kernel`) |
| Engine native Cranelift loops & pure regions vs. Reference & `flick-model` (including `Int64` numeric-policy boundaries, forced/natural bailouts, adaptive backoff & zero heap leaks) | **Differential** | [`vm/flick-vm/tests/native_loops.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_loops.rs), [`vm/flick-vm/tests/native_regions.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_regions.rs), [`vm/flick-vm/tests/native_region_backoff.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_region_backoff.rs), [`flick-model/tests/model/int64_native_diff.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/int64_native_diff.rs), [`flick/tests/cli/vm_native.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_native.rs) |
| Engine browser WebAssembly regions vs. interpreted Engine / Reference (bailouts, invalidation & handle cleanup) | **Differential** | [`vm/tools/wasm/index.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/tools/wasm/index.mjs), [`vm/tools/wasm/regions_checks.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/tools/wasm/regions_checks.mjs), [`docs/test/repl-wasm-parity.test.ts`](https://github.com/bondiano/flick-lang/blob/main/docs/test/repl-wasm-parity.test.ts), [`docs/e2e/repl-regions.spec.ts`](https://github.com/bondiano/flick-lang/blob/main/docs/e2e/repl-regions.spec.ts) (`just vm-wasm`) |
| `.fvm` save/load roundtrip equivalence vs. uninterrupted Reference (350 generated seeds, DAG sharing, `Ref` cycles, zero leaks) | **Differential** | [`flick-model/tests/model/memory_image_roundtrip.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/memory_image_roundtrip.rs), [`vm/flick-vm/src/image/tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/image/tests.rs), [`vm/flick-vm/src/image/tests_modules.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/image/tests_modules.rs) |
| Hot-swap & migration runtime parity against `flick-model` session oracle | **Differential** | [`flick-model/tests/model/hotswap_vm_diff/mod.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap_vm_diff/mod.rs), [`flick-model/tests/model/hotswap.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap.rs), [`flick-model/tests/model/hotswap_migrations.rs`](https://github.com/bondiano/flick-lang/blob/main/flick-model/tests/model/hotswap_migrations.rs) |
| `Vm.Sqlite`: parameters, memory and file databases read by a fresh `flick-vm` process and Quickbin, transactions, interruption and timeouts, file policy, checked queries (`fetch`/`apply`), and the runtime without the feature | **Tested** | [`vm/flick-vm/tests/sqlite.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sqlite.rs) |
| HTTP server, connection/timeout limits, worker certification, graceful shutdown & keep-alive relink on hot swap | **Tested** | [`vm/flick-vm/tests/http_server.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/http_server.rs), [`vm/flick-vm/tests/http_limits.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/http_limits.rs), [`flick/tests/cli/vm_http.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_http.rs), [`flick/tests/cli/vm_http_hot_reload_guide/mod.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_http_hot_reload_guide/mod.rs) |
| Warm `.fvm` image execution on Reference and the Engine, with and without native code, & CLI image loading | **Tested** | [`vm/flick-vm/tests/warm_image_tiers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/warm_image_tiers.rs), [`flick/tests/cli/vm_image.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_image.rs) |
| Runtime hot-swap invalidation, two-version execution, atomic migration rollback & REPL `:redef` / `:migrate` | **Tested** | [`vm/flick-vm/tests/hot_swap.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap.rs), [`vm/flick-vm/tests/native_pauses.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_pauses.rs), [`vm/flick-vm/tests/hot_swap_migrations.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_migrations.rs), [`vm/flick-vm/tests/hot_swap_invalidation.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_invalidation.rs), [`vm/flick-vm/tests/hot_swap_handlers.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_handlers.rs), [`vm/flick-vm/tests/hot_swap_edge_cases.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/hot_swap_edge_cases.rs), [`flick/tests/cli/repl_redef.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/repl_redef.rs) |
| Attach protocol (`flick-attach/0.1`), peer UID / token auth, attach fuel cap, `saveImage` & `Ctrl-C` isolation | **Tested** | [`vm/flick-vm/src/attach/tests_eval.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/attach/tests_eval.rs), [`flick/tests/cli/repl_attach.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/repl_attach.rs) |
| Sandbox capabilities, resource limits, CBOR/image/bytecode verifier caps & malformed-input fuzzing | **Tested** | [`vm/flick-vm/tests/sandbox.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sandbox.rs), [`vm/flick-vm/tests/sandbox_limits.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/sandbox_limits.rs), [`vm/flick-vm/tests/engine_sandbox.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/engine_sandbox.rs), [`vm/flick-vm/tests/fuzz_vm.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/fuzz_vm.rs) |
| Standalone `flick-vm` runtime & `--exe` (`FLKQ`) Quickbin packaging and policy enforcement | **Tested** | [`vm/flick-vm/src/quickbin_tests.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/src/quickbin_tests.rs), [`flick/tests/cli/vm_exe.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_exe.rs), [`flick/tests/cli/vm_exe/policy.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_exe/policy.rs) |
| Native C FFI (`flick.c-ffi@0.1.0`) on Linux, macOS and Windows, load-time symbol resolution, `@c` structs/finalizers & `FuncRef` trampolines, `Bytes` and plain-data `@c` structs by `pointer` lent in place with Engine copy counters | **Tested** | [`vm/flick-vm/tests/c_ffi_sample.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_sample.rs) (a Rust `cdylib`, all three platforms in CI), [`vm/flick-vm/tests/c_ffi_copies.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_copies.rs), [`vm/flick-vm/tests/c_ffi.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi.rs), [`vm/flick-vm/tests/c_ffi_callbacks.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_callbacks.rs), [`vm/flick-vm/tests/c_ffi_safety.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/c_ffi_safety.rs), [`flick/tests/cli/vm_c_ffi.rs`](https://github.com/bondiano/flick-lang/blob/main/flick/tests/cli/vm_c_ffi.rs) |
| Rust & C99 embedding APIs, host scheduler, `catch_unwind` safety & zero-leak handle counters | **Tested** | [`vm/flick-vm/tests/embed_rust.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/embed_rust.rs), [`vm/flick-vm/tests/embed_scheduler.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/embed_scheduler.rs), [`vm/c/tests/header_and_abi.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/c/tests/header_and_abi.rs) |
| Browser/Node `wasm32` cooperative stepping & OS-dependency exclusion | **Tested** | [`vm/flick-vm/tests/cooperative_step.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/cooperative_step.rs), [`vm/flick-vm/tests/wasm_deps.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/wasm_deps.rs) |
| VM plugins determinism, double-run verified passes & native hot intrinsics | **Tested** | [`vm/flick-vm/tests/vm_plugins.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/vm_plugins.rs) (`just vm-wasm-plugins`) |
| VM debugger breakpoints, stepping & frame inspection across tiers | **Tested** | [`vm/flick-vm/tests/debugger.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/debugger.rs), [`vm/flick-vm/tests/native_pauses.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/native_pauses.rs) |
| VM runtime binary size, dispatch/HTTP throughput & deterministic `--stats-json` counter budgets | **Tested** | [`vm/flick-vm/tests/stats_json.rs`](https://github.com/bondiano/flick-lang/blob/main/vm/flick-vm/tests/stats_json.rs), [`tools/perf/budgets.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/budgets.json), [`vm/bench/perf/vm-benches.mjs`](https://github.com/bondiano/flick-lang/blob/main/vm/bench/perf/vm-benches.mjs), [`tools/perf/index.test.mjs`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/index.test.mjs), [`.github/workflows/perf.yml`](https://github.com/bondiano/flick-lang/blob/main/.github/workflows/perf.yml) |

## Images (`.fvm`)

A `.fvm` image is a self-framing little-endian binary container (`flick_vm::image`) storing compiled modules, closed interfaces, and optional snapshotted live state.

### Container layout and compatibility hashes

An `.fvm` file begins with an 80-byte header followed by a directory of up to `16` non-overlapping sections, CBOR except where the table says otherwise (`20` bytes per directory entry):

| Offset | Field | Value / size | Role |
| - | - | - | - |
| `0..4` | `IMAGE_MAGIC` | `b"FLKM"` (`4` bytes) | Fixed container magic header. |
| `4..8` | `IMAGE_FORMAT_VERSION` | `3` (`u32`, `4` bytes) | Container binary framing version. |
| `8..40` | `compiler_hash` | `32` bytes (SHA-256) | Compiler version, `IFACE_VERSION` (`53`), `IMAGE_FORMAT_VERSION`, and optional `FLICK_COMPILER_REV`. |
| `40..72` | `memory_ir_hash` | `32` bytes (SHA-256) | Memory-IR opcode/schema version, heap snapshot version, HTTP/C-FFI schema tags, and `IFACE_VERSION` (`53`). |
| `72..76` | `section_count` | `u32` (`4` bytes, `<= 16`) | Number of `20`-byte directory entries (`tag: u32`, `offset: u64`, `length: u64`) starting at byte `80`. |
| `76..80` | `reserved` | `0` (`u32`, `4` bytes) | Reserved padding; decoders reject non-zero values. |

| Section tag | Name | Contents |
| - | - | - |
| `1` | `manifest` | Optional entry and root service layer, ordered module list, external import fingerprints, and `CodeId` ownership. |
| `2` | `interfaces` | Closed `Interface` records, one after another, import fingerprints, and module-private `foreign_schemes` (validated as closed interfaces so embedders can check private `from "host"` bindings). |
| `3` | `memory-ir` | Parts of a `flick_ir::memory::Program`, one after another. Each counts its codes, loops and files from zero, so a definition that did not change has the same bytes in the next build; loading gives them numbers of their own and validates the whole. Types and fields are numbers, whose meaning belongs to the format version. |
| `4` | `memory-ir-digest` | The SHA-256 of the `memory-ir` section: `32` bytes, not CBOR. Loading refuses an image whose code does not match it. |
| `5` | `globals` (optional) | Values of the globals that have one in a warm snapshot. |
| `6` | `heap-snapshot` (optional) | DAG-sharing and cycle-preserving snapshot of heap values (closures, partial applications, ADTs, canonical/shaped records, `Ref` cycles, and `Lazy` cells with exact reference counts). |
| `7` | `repl-meta` (optional) | Session phrase metadata for REPL `:image save\|load`. |
| `8` | `vm-plugins` (optional) | The components of the VM plugins that the build bundled. |

All three runtimes share format v3. Rebuild applications of an earlier format; saved sessions of one can no longer be loaded. The VM finds the services a program needs in the verified code reachable from the entry, including initializers. A warm image also requires the services used by every restored closure, task and generator, even if the selected entry never calls them. An unused import alone requires no service. Overriding the entry or linking partial images triggers a fresh check of reachable code before `main` or any change to the live session.

`VmImage::decode` requires both `compiler_hash` and `memory_ir_hash` to match the running build bit-for-bit, reporting `ImageError::CompilerHashMismatch` or `ImageError::MemoryIrHashMismatch` with both 64-hex digests (no cross-version binary migration is performed). **These digests are structural/ABI compatibility checks only — never cryptographic authentication or a security boundary.** Untrusted `.fvm` bytes are gated by CBOR depth/item budgets, `verify_image`, and `verify_bytecode`.

### Per-module loading, RC-safe unload, warm images, and host resources

- **Per-module linking and `unload_module`:** `load_image_into_session` verifies that every external import is already loaded with an identical interface fingerprint before remapping `CodeId` and `ObjectId` tables monotonically (rolling back atomically on error). `unload_module` removes the module's exported names and globals, reports loaded dependents, keeps code and heap objects referenced by live closures alive via reference counting, and reclaims retired cells, lazies, and dead `CodeId`s to zero live slots once the last closure drops.
- **Warm `.fvm` execution on every tier:** images carrying pre-initialized globals and live heap objects (such as migrated `Ref` state saved with `:image save`) boot directly on Reference and on the Engine, with or without native code. Engine preparation disables compile-time folding of pre-initialized globals and keeps warm HTTP callbacks on the owner VM so restored state is always observed.
- **Host resources are never serialized:** live OS resources — TCP listeners (`Http.Server.listener`), accepted client sockets, open OS files (`$vm_file`, `$vm_fs_file`), child processes (`$vm_process`), timers, native/foreign handles, and transient fibers, continuations, arenas, frame vars, or sequence iterators — belong to the kernel process table and cannot be written into `.fvm` bytes. Saving a global that reaches one fails with `ImageError::UnserializableHostResource { global, path, kind }` naming the root global and exact field/index path (while REPL and `--attach` `:image save` omit active host resources, report them in the save summary, and reopen them when `main` runs on restart).

### Prepared images (`.fvb`)

Each start of a `.fvm` image checks its ownership IR and prepares the Engine's bytecode from it. `flick build --target vm --prepared` does this once, on the machine that builds, and writes the result as `<entry>.fvb` next to `<entry>.fvm`:

```sh
flick build --target vm --prepared
flick-vm run dist/main.fvb
```

The program does the same as from its `.fvm` image: output, exit code, steps of fuel, allocations. The file has no IR, interfaces or state, so it is smaller, and a start reads and verifies it instead of preparing it. Only `flick-vm run` starts one, on the Engine with or without native code.

A program has a prepared image when it starts with `main` and the Engine runs all of it. The build fails with `FLICK-P012` for a library, a program with VM plugins, C functions or C structs, and a program that calls JavaScript. `--vm-tier reference` and an `--entry` other than the one it was prepared for are errors: the first needs the IR, the second its own preparation.

With `--lazy-code` the code stays in the file until a call needs it:

```sh
flick-vm run --lazy-code dist/main.fvb
```

A start still verifies all code, but one function at a time, and keeps none of it. A function is read when the program first calls it and stays in memory from then on; those under `@no_alloc` are read at the start, because their calls may not allocate. A server of 867 functions starts with 0.4 MB of code and tables instead of 1.7 MB, and needs 8 ms to start instead of 2. The program does the same as without the option. Native code needs all code in memory, so it is off, and `--native on` is an error.

The VM keeps the file open and compares each function it reads with what it verified. `flick build` and a rename put another file in its place, which does not touch a program that runs. Writing into the file or cutting it does: at the next function that it reads, the program ends with an error that it cannot catch. A Rust host gives `PreparedImage::open` an `ImageFile` or an `ImageSource` of its own.

A prepared image fits only the version of Flick that built it, on any processor and with pointers of any width. Integers in the header, the directory and the section `functions` are unsigned, 32 bits wide and little-endian:

| Offset | Value | Role |
| - | - | - |
| `0..4` | `b"FLKB"` | How such a file starts |
| `4..8` | `1` | Version of the layout in these tables |
| `8..12` | `1` | Version of what the sections hold |
| `12..16` | length of the file | |
| `16..20` | `5` | Number of sections |
| `20..32` | zeros | |
| `32..64` | `compiler_hash` | As in a `.fvm` image |
| `64..96` | SHA-256 of all that follows | A file with a damaged byte is refused. Like the other hashes, it is no signature |
| `96..176` | 5 entries of 16 bytes | Tag, offset in the file, length and alignment (`8`) of each section |

| Tag | Section | Contents |
| - | - | - |
| `1` | `manifest` | The entry, the capabilities and services it needs, each with the first place that does, and the sizes of static areas |
| `2` | `tables` | Registers of each function, globals, tags, names of fields and operations, constant dictionaries |
| `3` | `functions` | 20 bytes for each function: offset and length of its code in `code`, the same for `positions`, and the number of its instructions |
| `4` | `code` | Instructions |
| `5` | `positions` | Places in the source for error messages, once for each run of instructions with the same place |

The sections come in this order, each at the first aligned offset after the one before, with zeros between them, and functions follow each other in the same way. So a file has one form: nothing overlaps, and no byte is left unread. All sections are read-only. What a run changes is in the heap, frames and registers of the VM.

A file may come from anywhere, so nothing in it is trusted. Before `main`, the loader checks the header and the bounds of every section, function and instruction, and runs `verify_bytecode` over all code. What follows from the code is not in the file and is derived again: the lengths of blocks, the lookup tables, which objects end with their frame, and the stack and the proof of each [`@no_alloc`](#functions-that-do-not-allocate) function. The manifest lets a host refuse a program by its capabilities and services early; an image whose code uses one that the manifest leaves out is corrupt. A file may have at most 64 MiB, 2,000,000 values and 4,096 functions under `@no_alloc`, values may nest 256 deep, and a function may have 8 registers for each byte of its code.

`flick_vm::image::image_parts` gives the sections of either kind of image with their sizes, and [`--memory-report`](../cli/#memory-profile-and-report) shows them.

## Hot swap and migrations

Live `VmSession` instances (used by REPL `:redef`, `:migrate`, `:reload`, `--watch`, and `--attach`) swap definitions and evolve state in place without restarting the process.

- **Scheme subsumption (`σ_new ≤ σ_old`):** replacing a global `g : σ_old` with `v_new : σ_new` requires `flick_core::types::hot_swap::check_scheme_subsumes`. Generalizing type parameters, narrowing effect or error rows, and widening contravariant parameter capture/region qualifiers succeed; narrowing polymorphism, widening effect rows, or narrowing contravariant parameter qualifiers are refused atomically with the full list of transitively dependent bindings.
- **Typed pure migrations (`Old -> New`):** `:redef type ... with <fn>` and `:migrate <cell> <fn>` migrate both REPL phrases and project-loaded module `Ref` globals using a closed transitively pure function `Old -> New`. Duplicate cells in a batch are rejected; if any migration raises, defects, hits a disallowed side effect, or exhausts fuel, the entire batch rolls back atomically with zero heap leaks:

```flick
type alias OldState = { visits : Int }
type alias NewState = { visits : Int; label : String }

migrate_state : OldState -> NewState
let migrate_state s = { visits = s.visits; label = "warm" }
```

- **Safe points and two-version execution:** swaps commit only at VM safe points after replacement bytecode passes `verify_bytecode`. Active call frames, suspended continuations, parked fibers, and pre-swap closures retain their captured `CodeId` (`v_old`), and pre-migration `Ref` cells remain typed at `Old` for in-flight frames, while subsequent global reads and migrated cells resolve to `v_new` / `New`.
- **HTTP server decertification and keep-alive relinking:** when any swap commits on a server running `Http.Server.serve`, `relink_http_handlers` decertifies HTTP worker VMs so subsequent requests run on the owner VM and replaces the listener's active callback slot. Open HTTP/1.1 keep-alive connections stay open and dispatch the next request to the new handler.
- **Engine cache invalidation:** swaps, rollbacks, and module unloads evict affected fused Engine bytecode and dictionary pools and notify `RegionInvalidator` hooks (`NativeRegionCache` on native builds and JS handle teardown in `flick-vm-wasm`), invalidating any compiled native region that transitively references a changed binding. A paused task keeps its old frames, and gets native code of the new definitions once it is hot again.

See [Projects, live reload, hot-swap, persistence, and profiling](../repl/#projects-live-reload-hot-swap-persistence-and-profiling) for REPL workflow details and [`examples/http-hot-reload`](https://github.com/bondiano/flick-lang/tree/main/examples/http-hot-reload) (walked through step by step in [Hot-reloading an HTTP server on the VM](../../handbook/hot-reload-http/)) for a runnable end-to-end HTTP server example.

## Attach protocol and sandbox

### Authenticated process attach (`--attach`)

Process attach is **opt-in and disabled by default** in both debug and release builds, and is absent from standalone `flick-vm run` and `--exe` Quickbin binaries. Start an attachable process with `flick run --target vm --attach [addr]` and connect with `flick repl --attach [addr]`:

- **Authentication:** by default, `--attach` binds an owner-only `0600` Unix domain socket in the user runtime directory and verifies kernel peer UID credentials on every connection. Passing an explicit TCP address (`127.0.0.1:<port>` or `tcp://host:port`) generates a startup 256-bit random token written to an owner-only `0600` file (`--attach-token-file <path>`) and verifies it with constant-time comparison before processing any request. Only one attach session may be active at a time; concurrent connections are refused.
- **Wire protocol (`flick-attach/0.1`):** `Content-Length` framed JSON-RPC messages carrying Base64 CBOR payloads across the methods `describe`, `listGlobals`, `showValue`, `eval`, `hotSwap`, `saveImage` and `interrupt`, and `debug/claim`, `debug/command`, `debug/state` and `debug/release` for control of the program.
- **Control:** an attached client may [stop the program](../repl/#stopping-a-running-program) at breakpoints, which pauses all of it. The program runs on by itself when the client leaves or sends no command for five minutes. A Rust host sets that limit with `AttachConfig::with_pause_limit` and refuses control with `AttachConfig::with_control(false)`; the switch from `AttachServer::control_switch` allows or withdraws it later, and `AttachConfig::with_sources` gives the lines for breakpoints and reports.
- **Isolation and logging:** the REPL client compiles phrases locally against interfaces reported by `describe`; the process runs CBOR budget checks, sandbox capability checks, and `verify_bytecode` before executing at a VM safe point under a bounded attach fuel budget (`DEFAULT_ATTACH_FUEL = 5_000_000` steps). Pressing `Ctrl-C` in the attached REPL sends `interrupt` to cancel only the attach evaluation task, never the host process. Server `[flick-attach]` logs record connections, refusals, and swapped symbol names, and never log tokens or runtime values.

### Sandbox capabilities, resource limits, and verifier caps

Pure computation and console output (`Host.Console`) are always permitted. All eleven external host capabilities are denied under `CapabilitySet::default_untrusted()` / `CapabilitySet::pure()` unless granted:

| Capability | Covered host surfaces |
| - | - |
| `fs` | `File`, `FileSystem`, `Host.File`, `Host.FileSystem` |
| `net` | `Http.Server`, `Http.Client`, `Rpc.Server`, TCP/UDP/WebSocket, browser `host_fetch` |
| `process` | `Host.Process`, `ChildProcess` |
| `env` | `Host.Environment`, `Host.Arguments` |
| `clock` | `Host.Clock` |
| `random` | `Host.Random` |
| `ffi` | Native C FFI (`from "<lib>" "<sym>"`) and bridged foreign calls (not required for embedder `from "host"` callbacks) |
| `plugins` | Loading and calling `flick:vm-plugin@0.1.0` VM plugins (`from "plugin:<id>"`) |
| `graphics` | Open and query GPU devices, borrow queues and clear frames |
| `window` | Open and close windows, acquire and finish frames. Opening a window and working with frames also require `graphics`. |
| `input` | Read keyboard, pointer and window events |

Four host-owned resource limits bound untrusted execution (`ResourceLimits::sandbox_defaults()` shown alongside CLI names):

| Limit (`flick.toml` / CLI) | Rust field (`ResourceLimits`) | Untrusted default | Typed `LimitKind` |
| - | - | - | - |
| `fuel` | `fuel` | `1_000_000` steps | `LimitKind::Fuel` (`"fuel"`) |
| `heap-bytes` | `heap_bytes` | `16 MiB` (`16_777_216` bytes) | `LimitKind::HeapMemory` (`"heap_memory"`) |
| `wall-time` | `wall_time_ms` | `5_000 ms` | `LimitKind::WallTime` (`"wall_time"`) |
| `max-stack-depth` | `max_stack_depth` | `512` frames | `LimitKind::StackDepth` (`"stack_depth"`) |

`heap-bytes` counts the live objects and what they hold. It is the same number
in every run of a program, so it does not count what the VM itself takes from
the system. `EmbeddedVm::storage` and `storage` in `--stats-json` do, each part
at the most it had:

| Part | What it is |
| - | - |
| `objects` | The blocks of the objects, used and free. Bytes, strings and arrays are beside them, and so is everything that an object of Reference holds |
| `metadata` | The tables that find objects |
| `backing` | What arenas, buffer pools and static areas reserve. A range, a view or a second handle adds nothing |
| `machine` | The buffers of the Engine: `frames`, `registers`, `arguments` and `scratch`, and in `fibers` the same four of all fibers that wait. `null` on Reference |

Untrusted `.fvm` images and Engine bytecode pass structural verification before loading or execution under fixed verifier caps:

| Verifier cap | Constant | Bound |
| - | - | - |
| Maximum `.fvm` container size | `MAX_IMAGE_BYTES` | `64 MiB` (`67_108_864` bytes) |
| Maximum container sections | `MAX_SECTIONS` | `16` |
| Maximum CBOR nesting depth | `MAX_CBOR_DEPTH` | `96` |
| Maximum CBOR items per section | `MAX_CBOR_ITEMS` | `2_000_000` |
| Maximum Engine tail-call arguments / synthesized functions | `MAX_TAIL_ARGS` / `MAX_SYNTH_FUNCTIONS` | `8` / `1_024` |

`verify_bytecode` checks every function table, slot/register bound, branch target, terminator, constant/global/loop index, call arity, and handler frame invariant before the Engine executes it or compiles it to native code.

Loading an image checks its memory IR and prepares no bytecode. Each run prepares the bytecode of its entry and verifies it before the first instruction, so bytecode that does not pass is an error of the run, not of the load.

Violations produce structured typed outcomes rather than panics: `SandboxError::CapabilityDenied { capability, binding, span }`, `SandboxError::ImageVerification(ImageVerifyError)`, `SandboxError::BytecodeVerification(BytecodeVerifyError)`, `EvalOutcome::CapabilityDenied`, `EvalOutcome::LimitExceeded { kind: LimitKind, .. }`, and embedder `CallOutcome::CapabilityDenied` / `CallOutcome::LimitExceeded(LimitKind)`. Hitting a resource limit unwinds open scopes and runs LIFO finalizers cleanly with zero heap leaks while leaving the session intact.

## Standalone runtime, Quickbins, and perf counters

### Standalone `flick-vm` binary and `--stats-json`

Release distributions ship `flick-vm` beside `flick` without the compiler, parser, checker, or backend components:

```sh
flick-vm run [--vm-tier <reference|engine>] [--native <on|off>] [--lazy-code] [--entry <Module>] [--deny <cap>] [--stats-json <PATH|->] <app.fvm|app.fvb> [-- <args>...]
```

- Executes verified `.fvm` images (cold or warm) with the same `Platform.args ()`, environment, live stdio streaming, and exit codes as `flick run --target vm`, refusing hash mismatches with both 64-hex digests on stderr.
- `--stats-json <PATH|->` writes deterministic `RunStats` counters to a JSON file or stderr (`-`): `tier` (`"reference"` or `"engine"`), `native` (whether the Engine ran with native code), `instructions_dispatched`, `allocations`, `frees`, `dups`, `drops`, `reuses`, `frames`, `native_calls`, `region_calls`, `loop_bailouts`, `region_bailouts`, `guard_fallbacks`, and [`storage`](#sandbox-capabilities-resource-limits-and-verifier-caps).
- Tracked VM performance and zero-tolerance deterministic counter budgets live in [`tools/perf/budgets.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/budgets.json) (`vm.runtime.binary`, `vm.dispatch`, `vm.plugin.call` — the µs of a VM plugin call from a program on the Engine, the bytes sample mixing 1 KiB in place — `load.json.vm.*`, and `vm.bench.{numeric,validation,mtl,rows}` plus their `.dispatches`, `.allocations`, `.frames`, and `.native_calls` counters) and run in CI via [`.github/workflows/perf.yml`](https://github.com/bondiano/flick-lang/blob/main/.github/workflows/perf.yml) (`just perf`).
- The [flick-bench](https://github.com/bondiano/flick-bench) corpus, pinned in [`tools/perf/bench-pin.json`](https://github.com/bondiano/flick-lang/blob/main/tools/perf/bench-pin.json), adds `bench.vm.ns_per_instr` (nanoseconds per interpreted instruction, from the slope between its `small` and `small2` scales), `bench.{vm.interp,vm.native,go,js}.ratio` (geometric means of Flick's CPU time relative to hand-written Rust) and the deterministic `bench.vm.dispatches`. The corpus also measures Go, JavaScript, Java, OCaml, Erlang, Python and Lua on GitHub-hosted runners and publishes the results at [bondiano.github.io/flick-bench](https://bondiano.github.io/flick-bench/).
- `just profile-vm <image.fvm> [tier] [native]` (default `engine off`) builds `flick-vm` in the `profiling` Cargo profile (symbols, frame pointers) and records a `perf` CPU profile of the image.

### What a run took

`flick-vm run`, and an executable made with `--exe`, write what the run took to
the file that `FLICK_MEMORY` names. `flick.toml` names it for
[`flick build --memory-report`](../cli/#memory-profile-and-report):

```sh
flick build --target vm
FLICK_MEMORY=run.json flick-vm run dist/main.fvm
```

```toml
[target.vm.memory]
version = 1
measured = "run.json"
```

| In the report | What it is |
| - | - |
| `heap at most` | the blocks of the objects and the tables that find them |
| `buffers at most` | what arenas, buffer pools and static areas reserve, with the table the VM keeps for each. So it is more than `static` of the image, which has the budgets alone |
| `frames`, `registers`, `arguments`, `scratch` | the buffers of the Engine |
| `scheduler` | the same buffers of all fibers that wait |
| `bytecode` | the image once it is decoded, and the code prepared from it |
| `verifier` | what reading, checking and preparing the image took above that. The program starts without it |
| `allocator at most` | the most the whole process had from the allocator of the system |
| `heap after the run` | what it still had when the run was over |

The parts were at their most at different moments, so their sum is not the peak
of the process. With native code the pages of the heap and of the compiled code
are mapped beside the allocator, whose number leaves them out.

What nothing measures is shown as unknown, with the reason: the stack of the
thread, the pages of native code, and on Reference the frames and registers,
which it does not have. `flick run dist/main.fvm` writes a log too, but the
compiler is in the same process, so `allocator`, `bytecode` and `verifier` are
unknown. An embedder asks `EmbeddedVm::memory_log`. A run from source has no
built file, so it writes nothing.

With `--lazy-code`, `bytecode` is what the start left in memory, and a function
that the program reads later counts in `allocator at most` alone.

The log holds for one file, by its SHA-256, and names the tier. Nothing is
counted unless `FLICK_MEMORY` is set, and a run that a signal ends writes no log.

### Quickbin executables (`--exe` / `FLKQ`)

For `--exe`, a nonempty `FLICK_VM_BIN` selects the binary directly. Otherwise the compiler looks for `runtimes/<runtime>/flick-vm` relative to the directory containing `flick`, then for a sibling `flick-vm`. On Windows the filename is `flick-vm.exe`. Lookup is offline and never searches `PATH`. The binary must match the requested distribution exactly, even for pure code. An unqualified build requires `dev`.

`flick build --target vm --exe` appends three regions to the selected binary and creates a self-contained executable `flick-<entry>` (`flick-<entry>.exe` on Windows) for each application entry.

1. Serialized CBOR `QuickbinMeta` (at most `64 KiB`): tier and native-code choice, capability set, and resource limits.
2. The compiled `FLKM` `.fvm` image bytes.
3. A fixed 136-byte little-endian `FLKQ` trailer (`QUICKBIN_FORMAT_VERSION = 1`): section offsets/lengths, `payload_sha256` over `meta || image`, `compiler_hash`, and `memory_ir_hash`.

Before packing, the compiler checks the embedded runtime identity, platform, ABI, compatibility hashes and required services. The cache key includes the selected runtime and the binary's SHA-256 digest. Replacing a binary at the same path changes the key when its bytes change. Executing a Quickbin runs the embedded image directly, forwards `argv[1..]` to `Platform.args ()`, and enforces the embedded sandbox policy with no attach listener.

## Embedding the VM

**Stability promise:** Rust (`flick_vm::embed`), C99 (`flick-vm-c` / `flick_vm.h`), and WASM (`flick-vm-wasm`) embedding API/ABI stability is promised **only within the current Flick version**. Rebuild host binaries and `.fvm` images together when upgrading Flick.

### Host callbacks (`from "host"` and `from "host:<ns>"`)

Flick modules embedded in a host application declare host callbacks with `from "host"` or `from "host:<namespace>"`:

```flick
module Game.Rules exposing (apply_turn)

turn_bonus : () ->{IO} Int
foreign turn_bonus from "host" "turn_bonus"

apply_turn : { score : Int; points : Int } ->{IO} Int
let apply_turn turn = turn.score + turn.points + turn_bonus ()
```

Host callbacks require no `Capability::Ffi`, exchange arbitrary closed Flick data (`Unit`, `Bool`, `Int`, `Int64`, `Float`, `String`, `Bytes`, `List`, `Tuple`, `Record`, `Variant`), validate closed signatures against the loaded image's `interfaces` and module-private `foreign_schemes` at load/registration time (`SignatureMismatch`), reject bindings that take class dictionaries, and report missing callbacks as `UnboundHostFunction`.

### Rust embedding API (`flick_vm::embed`)

Available on non-`wasm32` targets under `#[forbid(unsafe_code)]` (see [`examples/embed-rust`](https://github.com/bondiano/flick-lang/tree/main/examples/embed-rust)):

- **Core types:** `EmbeddedVm`, `ExportedFunction`, `EmbedValue`, `HostCallContext`, `HostTaskId`, `HostCallOutcome` (`Ready`, `TypedError`, `Suspend`, `Fault`), `CallHandle`, `CallOutcome` (`Returned`, `TypedError`, `LimitExceeded`, `CapabilityDenied`, `Fault`), `EmbedStepOutcome` (`Yielded`, `Idle`, `Completed`), `HostLease`, and `EmbedError`.
- **Synchronous and non-blocking execution:** construct with `EmbeddedVm::new(SandboxConfig)` or `with_host_mode`, register callbacks with `register_host_fn(from, name, signature, callback)`, load images with `load_image` / `load_image_bytes` / `load_image_file`, resolve exports with `lookup_export(module, name)`, and invoke synchronously with `call` or cooperatively without blocking host threads via `start_call`, `step(fuel)`, `run_until_idle`, `pending_host_tasks`, `wake_host_task`, `fail_host_task`, `abandon_call`, and `shutdown`.
- **Services of a board:** `flick_vm::embed::device` has the functions of the package `device` and the manifest of the services and memory a host offers; see [Devices](../devices/).
- **Buffer pool leases:** a host function may take a `BufferPool.Lease`, declared with `retention call` and `reviewed "<fingerprint>"`. It arrives as `EmbedValue::Lease` with a copy of the slot's bytes. When the function suspends, the slot belongs to the host operation until `complete_lease(&lease, received)`, which writes `received` to the start of the slot. The task cannot be answered before that. If the program stops waiting, gives the lease back or closes the arena, the slot stays taken and its memory stays charged until `complete_lease`, and the bytes received are dropped. Call it only when the device has surely stopped. A second call, a call for an earlier operation and a lease from before a reset return `EmbedError::StaleLease` and change nothing. A lease inside another value is refused, and the C API takes none.
- **Next application:** a VM has storage of its own, and nothing of it is visible in another one. Load the next application in a second VM, let it ask for its memory, and shut the first one down only when it has it.
- **Bounded drop work per frame:** configure a per-drop work cap with `set_drop_budget(Some(n))` (`None` keeps eager freeing) so dropping large structures defers plain memory frees to a LIFO queue instead of stalling a frame. Drain queued frees between frames with `drain_drops(budget)` and inspect remaining work with `pending_drop_count()`. Active continuations and foreign handles drain eagerly to preserve LIFO finalizer order (C0–C6), heap byte limits drain deferred frees on demand before tripping, and `shutdown()` drains the queue before checking for zero leaks.

```rust
use flick_vm::embed::{CallOutcome, EmbedStepOutcome, EmbedValue, EmbeddedVm, HostCallOutcome};
use flick_vm::sandbox::SandboxConfig;

let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
vm.register_host_fn("host", "turn_bonus", "() ->{IO} Int", |_ctx, _args| {
    Ok(HostCallOutcome::Ready(EmbedValue::Int(1)))
})?;
vm.load_image_file("dist/Game.Rules.fvm")?;

let apply_turn = vm.lookup_export("Game.Rules", "apply_turn")?;
let turn = EmbedValue::record([("score", EmbedValue::Int(0)), ("points", EmbedValue::Int(2))]);
if let CallOutcome::Returned(EmbedValue::Int(score)) = vm.call(&apply_turn, &[turn])? {
    assert_eq!(score, 3);
}

// Cooperative non-blocking loop:
let _handle = vm.start_call(&apply_turn, &[EmbedValue::record([("score", EmbedValue::Int(3)), ("points", EmbedValue::Int(4))])])?;
loop {
    match vm.step(100)? {
        EmbedStepOutcome::Yielded { .. } => continue,
        EmbedStepOutcome::Idle { pending_host_tasks, .. } => {
            for id in pending_host_tasks {
                vm.wake_host_task(id, &EmbedValue::Int(1))?;
            }
        }
        EmbedStepOutcome::Completed(outcome) => break outcome,
    }
}
vm.shutdown()?;
```

### Packed integer columns

Repeated calls to the same export reuse the successful static checks of its
reachable functions. Loading an image, setting a sandbox or manifest, changing
a host binding or shutting down invalidates this result. The VM still checks
arguments and enforces execution limits on each call.

To process many integers without a callback per element, call
`flick_vm::embed::int_columns::register(&mut vm)?` before loading the image.
If you set a manifest, include `int_columns::SERVICE`. Existing hosts need
no changes. This optional Rust service uses `foreign pure` bindings from
`"host:int-columns"` in Flick. Each column is a `Bytes` value containing
up to 65,536 consecutive little-endian signed 32-bit integers.

| Binding | Flick type | Operation |
| --- | --- | --- |
| `range` | `Int -> Int -> Bytes` | Ascending from the first bound up to the exclusive second bound |
| `add`, `multiply`, `remainder` | `Int -> Bytes -> Bytes` | Apply Flick integer arithmetic to each element with the scalar as right operand |
| `sort` | `Bytes -> Bytes` | Sort in ascending signed order |
| `select` | `Bytes -> Bytes -> Bytes` | Keep elements of the second column where the first is nonzero |
| `sum` | `Bytes -> Int` | Add all elements with wrapping, starting at zero |
| `decimal_pairs` | `Bytes -> Bytes -> Bytes` | Zip keys and values into a byte stream of four-byte keys, each followed by a one-byte length and that many ASCII digits including any minus sign |

Malformed, oversized or unequal-length inputs to paired operations fault
the call. Each synchronous host operation runs to completion within one VM
step. The interpreter's fuel counter does not meter individual elements.
The VM accounts for returned bytes on its heap. Temporary host buffers are
outside that heap. The service does not change ordinary list execution.

### C99 embedding ABI (`flick-vm-c`)

`flick-vm-c` builds as `cdylib`, `staticlib`, and `rlib` with header [`vm/c/include/flick_vm.h`](https://github.com/bondiano/flick-lang/blob/main/vm/c/include/flick_vm.h) (see [`examples/embed-c`](https://github.com/bondiano/flick-lang/tree/main/examples/embed-c)):

- **Opaque handles:** `flick_vm_t`, `flick_config_t`, `flick_fn_t`, and `flick_val_t` (each released with its matching `*_free`). Container mutators borrow and copy values; inside `flick_host_fn_t`, `argv` elements are borrowed while writing `*out_result` transfers ownership to the VM.
- **Status codes (`flick_status_t`, 14 codes):** `FLICK_OK` (`0`), `FLICK_ERR_INVALID_ARG` (`1`), `FLICK_ERR_IMAGE` (`2`), `FLICK_ERR_MISSING_EXPORT` (`3`), `FLICK_ERR_SIGNATURE_MISMATCH` (`4`), `FLICK_ERR_TYPE_MISMATCH` (`5`), `FLICK_ERR_CAPABILITY_DENIED` (`6`), `FLICK_ERR_LIMIT_FUEL` (`7`), `FLICK_ERR_LIMIT_HEAP` (`8`), `FLICK_ERR_LIMIT_WALL_TIME` (`9`), `FLICK_ERR_LIMIT_STACK` (`10`), `FLICK_ERR_TYPED_ERROR` (`11`), `FLICK_ERR_IDLE` (`12`), and `FLICK_ERR_INTERNAL` (`13`).
- **Capability bitmasks:** `FLICK_CAP_PURE` (`0`), `FLICK_CAP_FS`, `FLICK_CAP_NET`, `FLICK_CAP_PROCESS`, `FLICK_CAP_ENV`, `FLICK_CAP_CLOCK`, `FLICK_CAP_RANDOM`, `FLICK_CAP_FFI`, `FLICK_CAP_PLUGINS`, and `FLICK_CAP_ALL` (`0xFF`).
- **Non-blocking stepping & host callbacks:** `flick_vm_start_call`, `flick_vm_step`, `flick_vm_run_until_idle`, `flick_vm_wake_task`, `flick_vm_fail_task`, and `flick_vm_abandon_call` populate `flick_step_result_t` (`FLICK_STEP_YIELDED`, `FLICK_STEP_IDLE`, `FLICK_STEP_COMPLETED`). `flick_host_fn_t` returns `FLICK_HOST_READY`, `FLICK_HOST_SUSPEND`, `FLICK_HOST_TYPED_ERROR`, or `FLICK_HOST_FAULT`.
- **Bounded drop work:** `flick_vm_set_drop_budget(vm, budget)` (`0` restores eager freeing), `flick_vm_pending_drops(vm)`, and `flick_vm_drain_drops(vm, budget, &out_drained)` let frame-driven C hosts spread large memory-release cascades across frame boundaries.
- **FFI safety & leak tracking:** every `extern "C"` entrypoint wraps execution in `catch_unwind` so Rust unwinding never crosses the C ABI boundary (`FLICK_ERR_INTERNAL` or `NULL`). `flick_vm_global_live_handles()` and `flick_vm_live_handles(vm)` track every live handle for leak assertions.

```c
#include "flick_vm.h"

flick_config_t *cfg = flick_config_new();
flick_config_set_capabilities(cfg, FLICK_CAP_PURE);
flick_vm_t *vm = flick_vm_new(cfg);
flick_config_free(cfg);

flick_vm_load_image_file(vm, "dist/Game.Score.fvm");
flick_fn_t *fn = NULL;
flick_vm_lookup_export(vm, "Game.Score", "apply_turn", &fn);
/* ... call fn, free values and fn ... */
flick_fn_free(fn);
flick_vm_shutdown(vm);
flick_vm_free(vm);
/* flick_vm_global_live_handles() == 0 */
```

### Browser and Node.js WASM API (`flick-vm-wasm`)

`flick-vm-wasm` exposes `VmSession` and `ReplVmSession` via `wasm-bindgen` (`#[forbid(unsafe_code)]`, `flick-vm` with `record-shapes` and `wasm-region-emit`):

- **Configuration and regions:** `new VmSession(configJson)` defaults to the untrusted sandbox preset with `native: true`. Toggle the Engine's native code (browser WebAssembly regions) with `set_native_enabled(bool)` / `native_enabled()`, inspect counters and cache state with `region_stats()` and module-level `active_region_handles()`, and hot-swap live definitions with `swap_definitions_from_image(bytes, targetsJson)`.
- **Images, CBOR programs, host callbacks, and stepping:** `load_image(bytes)`, `load_program_cbor(cbor, rootModule?, rootName?)`, `save_image(entryModule?, entryName?)`, `unload_module(module)`, `set_host_callbacks(callbacks)`, `host_fetch(requestJson)` (gated on `"net"`), `start_eval(module, name, mainProtocol)`, `step(fuel)`, `abandon()`, `run_loaded_test_suite(module, name, seed, fuelPerTest, skipGroupsJson?, filter?)`, and `shutdown()`.
- **Playground whole-program VM execution:** the browser [playground](../../play/) lets you switch its execution engine between **JS** and **VM** without downloading LLVM or running the JS backend component. In **VM** mode, `flick-wasm` lowers the module directly to CBOR memory IR (`Session.build_vm` + `take_prepared_vm_blob`), and a dedicated worker (`vm-runner.worker.ts`) lazy-loads `flick_vm_wasm.js` on the first VM run, resets heap, timers, output, and capabilities per run, and steps cooperatively in bounded fuel slices so **Stop** unwinds cleanly. Programs that import DOM/UI modules or JS-only foreign bindings are refused with an explicit message before execution (switch Engine to **JS** for interactive UI previews), and shared links never auto-run on either engine.

```ts
import init, { VmSession, active_region_handles } from "./flick_vm_wasm.js";

await init();
const session = new VmSession(JSON.stringify({ preset: "untrusted", native: true, fuel: 500_000 }));
session.load_image(fvmBytes);
session.start_eval("App.Main", "main", true);
while (true) {
  const step = JSON.parse(session.step(10_000));
  if (step.status !== "yielded") break;
}
const stats = JSON.parse(session.region_stats());
session.shutdown();
// active_region_handles() === 0
```

## VM plugins

VM plugins extend `--target vm` with custom intrinsics, host functions, and Engine preparation passes by implementing the WebAssembly Component Model world `flick:vm-plugin/vm-plugin@0.1.0` ([`flick-plugin/wit/vm/vm-plugin.wit`](https://github.com/bondiano/flick-lang/blob/main/flick-plugin/wit/vm/vm-plugin.wit)):

- **Value ABI (`flick.vm-plugin@0.1.0`):** exchanges `Unit`, `Bool`, signed/unsigned 8–64-bit integers, `Float32`, `Float` and `String` by copy, and `Bytes` as buffers in the plugin's memory, which the Engine lends or moves to a call without copying them; a parameter record of scalar fields crosses as its fields in label order; lists, tuples, variants, closures and other records are rejected at plugin load time. Flick code binds intrinsics with `foreign pure … from "plugin:<id>" "<name>"` and host functions with `foreign … from "plugin:<id>" "<name>"`.
- **Double-run verified passes:** each preparation pass receives and returns the CBOR encoding of `engine::Prepared`. The VM runs every pass twice on the same input, rejects non-deterministic outputs where the two byte streams differ, and checks the result with `verify_bytecode`.
- **Hot intrinsics:** an intrinsic over `Int`s and records of `Int`s (each record as its fields, in label order) may supply a pure core WebAssembly module (types, functions, and exports only) spliced into the Engine's native regions under a per-call budget, bailing out to the interpreted Engine on exhaustion.
- **Sandboxing and hosts:** loading or invoking any VM plugin requires `Capability::Plugins`; each component runs in an isolated instance capped at `64 MiB` memory with per-call fuel. Embedders link plugins via `flick_vm::plugins` (native `vm-plugins` feature) or `flick-vm-wasm`'s `run_image_with_plugins` (`vm-plugins` feature, Reference and the interpreted Engine). See [Plugins of the VM](../plugins/#plugins-of-the-vm) for authoring and component pinning details.
- **Packages:** a library ships a plugin with `[package] vm-plugin = "<dir>"`, a directory holding `component.wasm` and `vm-plugin.json`. Under `--runtime dev`, `flick run`, `flick test`, `flick build` (embedding verified plugins into `.fvm` images and Quickbin executables), `flick repl`, and `--attach` check each dependency's plugin against its pin, exported world and imports, link it before execution, and refuse a failed check with `FLICK-P035` naming the package. Git and url dependencies are pinned in `flick.lock`; path dependencies are guarded by their `vm-plugin.json` SHA-256 pin (see [A package that ships one](../plugins/#a-package-that-ships-one)).
