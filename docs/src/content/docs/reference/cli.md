---
title: "Command line"
---

`flick` is one binary over the compiler core. Every command takes the
global options `--project <path>`, `--package <name>` (`-p`, a member of the
[workspace](../project/#workspaces)), `--diagnostics human|json`,
`--warnings-as-errors`, `--color auto|always|never`, `--quiet` (alias `--silent`)/`--verbose`,
`--timings` ([what took the time](#timings)),
`--offline` (no network: [plugins](../plugins/#reaching-outside) answer
from the project's snapshots, which `CI` set means too, and `install`
installs from the store), `--allow-tool <tool>` (lets the selected backend
run a host tool in a build outside a project; a project allows
its tools in [`[tools]`](../project/#flicktoml), and the flag there is
`FLICK-P051`), `--session <socket>` (routes `check` and `build` to a running
local compiler session started with `flick session serve`, or `FLICK_SESSION`,
falling back to a standalone process if the socket is absent) and `--help`; `flick help <command>` prints a command's help and
`flick --version` the compiler's version (`flick doctor` shows the rest).

Built-in plugins, the project's backend and the plugins of its dependencies may
add commands of their own. `flick --help` lists them by contributor, and they
run as `flick <command>` or `flick <contributor>:<command>` (see
[Plugin-contributed commands and backends](#plugin-contributed-commands-and-backends)
and [Contributed commands](../commands/)).

## Commands

| Command | What it does |
| - | - |
| `new <dir> [--target <name>] [--template <name>] [--from <source> [--tag <tag> [--subdir <dir>] \| --sha256 <hex>]]` | creates a project from a template contributed by the selected target backend (see [Project templates](#project-templates-new-and-init)) or a third-party `--from` package (local path, tarball URL with `--sha256`, or git repository with `--tag` and optional `--subdir`); every template file, including `flick.toml`, comes from the contributor, `--from` pins the template under `[[template]]` in `flick.lock`, an unsupported template is `FLICK-P060` listing the available ones, and an unknown `--target` is `FLICK-P059` |
| `init [--target <name>] [--template <name>] [--from <source> [--tag <tag> [--subdir <dir>] \| --sha256 <hex>]]` | adds the template files to the working directory while keeping existing unrelated files; every colliding template file is reported before anything is written (`FLICK-P019`), except an existing `AGENTS.md`, which is kept, and `flick.lock`, into which new pins are merged |
| `check [paths] [--target <name>] [--environment <backend/platform>] [--watch] [--fix [--only codes]]` | checks Flick sources and standalone `.fln` files; without paths the source and test roots; `--target <name>` and `--environment <backend/platform>` override the target profile for environment preflight (`FLICK-P064` / `FLICK-E020`) and backend `check-target` validation (`FLICK-P059` on unknown target, `FLICK-P065` on malformed or mismatched environment); `--fix` applies the fixes that keep the program's meaning (such as removing a type annotation the value already has, `FLICK-T021`) to those files and reports what is left; `--only E002,F001` applies only the fixes of those codes, for a migration that changes nothing else |
| `prove [paths] [--against <rev>] [--watch]` | verifies the proof modules of the proof root (`project.proof-dir`) and the function contracts (`where require ... ensure ...`) of the project's source and test modules, or of the files given, with the code they name. `check`, `build` and `test` type-check contracts and reject [known precondition violations](../proofs/#function-contracts) without proving or lowering contracts or reading the proof root (see [the proof contract](https://github.com/bondiano/flick-lang/blob/main/docs/formal/proofs.md)). `--against <rev>` compares the functions of a Git revision with those of the working tree instead: whether each still accepts what it accepted, promises what it promised and gives the same result; `paths` then select modules of either revision (see [checking a refactoring](../../handbook/verified-refactoring/)) |
| `spec check\|test\|verify [names]`, `spec export [names] --out <dir>`, `spec replay\|trace <file>` | checks state machines against the [`spec` blocks](../machine-spec/) of the project: `test` runs their scenarios, `verify` searches for a state or a run that breaks a condition, `trace` compares a recorded run with its machine, `replay` repeats what `--json` wrote, `export` writes [modules of TLA+](../machine-spec/#checking-a-spec-with-tlc), and `check` lists the code that cannot be checked. None builds the program |
| `build [paths] [--target <name>] [--runtime <name>] [--profile debug\|dev\|fast\|release\|max] [--labels all\|components\|none] [--emit-ir[=json\|cbor]] [--memory-report[=text\|json]] [--out-dir] [--watch] [--backend-fuel <n>] [--no-native-overrides] [<backend options>]` | compiles the project with the selected target backend; `--profile` selects `debug` (reference, default), `dev` (VM bytecode when `--target` is omitted — no LLVM required), `fast` (native `-O1`, no LTO, full debug info), `release` (standard `-O2`, line tables, default optimized profile; supports opt-in `--lto thin`), or `max` (`-O3` + ThinLTO on native ELF, optional `--pgo-profile`); native LLVM backends also accept orthogonal `--llvm-opt`, `--llc-opt`, `--debug-info`, `--lto`, `--vm-profile <path>` (explicit CBOR `flick.vm-profile` v1 artifact guiding specialization priority and LLVM `!prof` metadata on native ELF and `wasm32`, distinct from native instrumentation PGO), and `--pgo-profile <path>` (explicit LLVM `.profdata` for `-fprofile-instr-use` on native ELF) overrides (refusing unsupported `wasm32` LTO/PGO with `FLICK-P012`), and every profile/option (including attached `--vm-profile` and `--pgo-profile` content digests) enters the build cache key; target-specific flags are declared by the selected backend (see [Target and backend options](#target-and-backend-options)); `--emit-ir` adds `program.ir.json` (or `program.ir.cbor`): the IR the backend gets, optimized in a release build, with the version of the IR it is written in; `--memory-report` shows where the built program uses memory (see [Memory profile and report](#memory-profile-and-report)); `--no-native-overrides` lowers Flick fallback bodies instead of `@native` overrides for conformance testing; shows build phases on stderr, then the module count and entry runners, or error counts and locations; `--silent`/`--quiet` and `--diagnostics json` suppress progress and the summary |
| `build [paths] --freeze` | runs the plugins that rewrite the IR, writes what each gives with evidence to the file `frozen` of its table in `flick.toml`, and builds (see [A result in a file](../plugins/#a-result-in-a-file)) |
| `build [paths] --inputs` | prints a conservative JSON input inventory (`key`, `files`, `roots`, `modules`) without writing build artifacts or cache entries |
| `run [name] [--target <name>] [--runtime <name>] [--vm-tier <tier>] [--native on\|off] [--attach [addr]] [--attach-token-file <path>] [--entry M] [--profile] [--backend-fuel <n>] [--no-native-overrides] [--resources] [<backend options>] -- args` | builds with the selected target backend and runs the `main` of the entry `name` (the only one when left out), or with `--target vm` runs a project entry, standalone `.fl` file, or built `.fvm` image in process on the VM (with optional `--attach` opening an authenticated `flick-attach/0.1` REPL socket — off by default in all profiles); a `name` that is not an entry runs a script of [`[scripts]`](../project/#scripts), its shell commands in order until one fails, with `args` as their `"$@"`; a client entry (`target = "client"`) delegates to the selected backend's client runner (`FLICK-P067` if the backend has none); `--resources` prints on stderr, after the app ends, [the regions it opened and the resources of each](../resources/#seeing-what-a-run-acquired), with the same stdout and exit code, on a target whose runtime writes the runtime trace |
| `dev [name] [--target <name>] [--entry M] [--profile] [--backend-fuel <n>] [--no-native-overrides] [<backend options>] -- args` | rebuilds on changes and replaces the running app; in a project with several entries and none named, it runs every non-client entry and, if any entry has `target = "client"`, delegates the client runner to the selected backend |
| `test [paths] [--target <name>] [--runtime <name>] [--vm-tier <tier>] [--native on\|off] [--filter] [--list] [--forbid-only] [--jobs] [--seed] [--timeout] [--reporter human\|json] [--watch] [--no-cache] [--profile] [--backend-fuel <n>] [--no-native-overrides] [<backend options>]` | runs the tests of the test root with the selected target backend, or shows [the same run that passed](../testing/#repeated-runs) (see [testing](../testing/)) |
| `fmt [paths] [--check] [--layout-only] [--stdin --stdin-filepath f]` | writes Flick sources in their canonical form: first the shorter function forms `[lint] short-functions` asks for and the provider lists `[lint] provider-lists` asks for (the safe fixes of `FLICK-T097` and `FLICK-T141`, checked again in the project until none is left, in at most 10 passes; `FLICK-P003` reports forms that do not settle, and the files are then only laid out), then the canonical layout ([formatting](../syntax/#formatting)); `--layout-only` lays files out only, `--check` writes nothing and fails on either difference, and `--stdin-filepath` checks the editor's text in its project in place of the file; explicit `.fln` files (or `--stdin --stdin-filepath *.fln`) are laid out; without paths the source and test roots |
| `migrate numbered-placeholders [paths] [--write] [--json]` | renames names spelled `_1`, `_2`, … from before they became numbered placeholders, with their uses, to fresh names such as `legacy_1`; a free `_1` in an expression is a placeholder and stays, an exposed name is reported for coordination with its dependents, and parentheses mixing both are reported as ambiguous; prints the edits, writes them with `--write` and then reports what still spells a name `_1`; without paths the source and test roots |
| `migrate explicit-std [--write\|--dry-run] [--json]` | idempotent 2-pass migration for explicit `std`: Pass 1 adds minimal direct official `[dependencies]` pinned to the default `std` release (none for Prelude-only projects, preserving existing declarations), refreshes `flick.lock` (honoring `--offline`), and reloads the package world; Pass 2 inserts sorted, deduplicated `import` declarations for `FLICK-R022` modules and `Std.Base` moved names when `prelude = false`; previews without modifying files by default (or with `--dry-run`), writes with `--write`, and refuses unsafe rewrites on homonymous local modules (`FLICK-R002`), qualifier shadowing (`FLICK-R010`), parse errors, or untrusted official sources (`FLICK-R016`) |
| `clean [--cache]` | removes the build artifacts; `--cache` also the build cache and the records of test runs |
| `store gc --store <dir> [--unpin <root>]… [--max-size <bytes>]` | removes from a store what none of its [pinned programs](../vm/#collecting-a-store) needs and lists the programs that stay |
| `install [--locked]` | installs Flick `[dependencies]` from `flick.lock` and delegates target package installation to the selected backend; at a workspace root, each member's |
| `upgrade` | updates `flick` and `flick-vm` to the latest compiler release for an `install.sh` installation on macOS or Linux. Runs outside a project too |
| `add <pkg>… [--dev]`, `remove <pkg>…`, `update [pkg]…` | manages Flick `[dependencies]` (`--path`, `--git`, `--url`) and delegates target-ecosystem package operations to the selected backend (`FLICK-P063` if the backend manages no packages of its own) |
| `deps [--why <pkg>]` | shows the Flick dependency graph and delegates target package inspection to the selected backend |
| `plugins` | the plugins of the project's path, git and url dependencies, the compiler's own first: where each comes from, the hash of its component and whether `flick.lock` pins that build |
| `pack --out-dir <dir> [--target <name>]` | writes a deterministic Flick source tarball (printing `<sha256>  <path>` on stdout, installable via `flick add --url --sha256`) and any optional artifact from the selected backend's `pack` command; refuses `todo` and `echo` (`FLICK-P024`), and warns if the declared version is too low for the API changes |
| `diff [ref] [--check-version] [--prove] [--json]` | the public API changes since a git revision (the previous package release by default), each `MAJOR` (removed or changed) or `MINOR` (added), and the version they call for |
| `doc --out-dir <dir> [--source-base-url <url>] [--check-examples] [--target <name>] [--std]` | Markdown pages of the public API: types, kinds, variances, constraints, effects, captures; with `--check-examples`, compiles and executes examples on the selected backend (or `--target <name>`) |
| `explain <code>` | the explanation of a diagnostic code, a plugin's too, as `std/L001` |
| `expand [paths]` | the code each [plugin](../plugins/) block of the project or of the files stands for |
| `doctor [--target <name>]` | checks the compiler, package store, git, plugins, and the selected target backend's environment and package checks |
| `inspect <M> --emit ast\|typed-ir\|defects\|output\|iface\|machine\|deps\|system\|variance\|mapping\|vm-profile [--target <name>] [--profile debug\|release] [--backend-fuel <n>] [--no-native-overrides] [<backend options>]` | one representation of a module; `--emit output` asks the selected backend for the module's emitted code, in debug unless `--profile release` asks for the release output; `--emit iface` inspects the typed interface without loading any backend; `--emit machine` prints [the rules of a state machine](../machine/#reading-the-rules) as JSON, and `--emit system` what [each `spec` of the module is checked on](../machine-spec/#checking-a-spec-with-tlc); `--emit deps` prints [what the last check of the module read](#dependencies-of-a-module) and what reads it, as JSON, and checks nothing; `--emit variance` prints inferred parameter variances of exported types and classes (including installed packages and built-in modules, reporting unknown metadata as `inv (unknown)`); `--emit vm-profile` decodes a CBOR `flick.vm-profile` v1 file given as `<M>` and prints its canonical SHA-256 digest and structured JSON without compiling |
| `agent context <target> [--symbol <name>] [--depth <n>] [--limit <n>]` | the signatures, types, effects and direct dependencies of a module or of one declaration, for [coding agents](../agents/) |
| `agent init [--claude] [--dry-run]` | creates or refreshes the Flick section in the `AGENTS.md` of the workspace or the project, and changes nothing else in it; `--claude` also adds the MCP server and a hook that [fixes each edited file](../agents/#in-claude-code) to the project's settings of Claude Code; `--dry-run` prints the diffs and writes nothing (see [the section](../agents/#the-section-in-agentsmd)) |
| `agent fix <file> [--preview]`, `agent fix --hook` | applies the [safe fixes](../agents/#safe-fixes-after-an-edit) of one file, all or none, and checks it again; `--preview` prints the diff and writes nothing; `--hook` reads the file from the JSON of a Claude Code hook on stdin and answers in its form |
| `lsp --stdio` | the [language server](../editor/#language-server) for `.fl` and `.fln` files; stdio is its only transport |
| `mcp --stdio [--allow-fix]` | the [MCP server](../agents/#mcp-server) that answers coding agents from the language server; `--allow-fix` adds the one tool that writes a file, `flick_fix` |
| `session serve --socket <path> [--idle-secs <n>] [--max-projects <n>]`, `session status --socket <path>`, `session stop --socket <path>` | runs, inspects, or stops a bounded local compiler session over a private Unix domain socket that reuses warm built-ins, loaded backend images, and per-project module caches across `check` and `build` invocations (`--idle-secs` defaults to `300`, `--max-projects` defaults to `16`) |
| `repl [--target <name>] [--runtime <name>] [--vm-tier <tier>] [--eval <phrase>]… [--eval-file <path>] [--type <expr>\|--doc <name>\|--complete <input>\|--search <query>\|--deps <name>\|--impact <name>\|--test-affected] [--format human\|json] [--timeout <duration>] [--keep-going] [--watch] [--replay <file>] [--store <dir>] [--capabilities all\|pure\|untrusted] [--listen [stdio\|<path>\|tcp]] [--connect [<path>\|tcp] [--start] [--file <path> --line <n>\|--interrupt\|--restart\|--status]] [--attach [addr]] [--attach-token-file <path>]` | starts an interactive Flick REPL session (see the [REPL reference](../repl/)) on the in-process VM (`--target vm`, default), attaches to a running VM process started with `--attach` (`flick repl --attach`), or runs on any target backend exporting `flick:backend/session@0.1.0` (`live` or `replay` mode, with `:set replay-effects <warn\|refuse>` for `replay` backends; see the target sections below); automatically loads the active project (or `--project <path>`) on the VM target; evaluates declarations, expressions, and REPL-only `let! <pattern> = <expr>` effectful bindings with persistent state, `Host.live` services, auto-awaited `Eff` tasks, `<repl:N>` input-mapped diagnostics, typed holes (`_`), `SIGINT` interruption with scope finalization (restarting unresponsive runners after a 2 s grace period), panic-recovering worker restarts, automatic dead-child crash detection (exit status, closed pipe, failed heartbeat) and recovery, bounded value/stdout printing (`:output`, `:set print-depth`, `:set print-width`), per-phrase `:set timeout <dur\|off>`, interactive TTY editing (semantic highlighting, live-session `Tab` / `Shift-Tab` IDE completion menu, multi-line editing, per-project history, Emacs/Vi modes, `:paste`, `:set editmode <emacs\|vi>`), `--watch` auto-reload on file save, `--replay <file>` checked transcript replay in a fresh temporary project (see [Replaying transcripts](../repl/#replaying-transcripts)), `--store <dir>` and `--capabilities all\|pure\|untrusted` for sessions on code pinned by hash (see [Replaying pinned code](../repl/#replaying-pinned-code)), non-interactive `--eval` (60s default timeout) and piped stdin reading with zero ANSI escapes (exiting `1` on error unless `--keep-going` continues before exiting `1`), and session commands (`:?`, `:t`, `:k`, `:i`, `:ls`, `:browse`, `:doc`, `:search`, `:ir`, `:bc`, `:tui`, `:debug`, `:break`, `:breaks`, `:delete`, `:continue`, `:step`, `:next`, `:finish`, `:stack`, `:frame`, `:locals`, `:abort`, per-backend code views, `:fix`, `:fix!`, `:handle`, `:provide`, `:bg`, `:jobs`, `:kill`, `:backend [name]`, `:restart`, `:rerun <n>`, `:compare [--backends <list>] [--pure] <expr>`, `:time [--runs <n>] <expr>`, `:alloc [--check-leaks] <expr>`, `:profile [--interval <n>] [--folded <file>] <expr>`, `:save <file.fl> [Module]`, `:stash <file>`, `:load <file>`, `:reload`, `:reload!`, `:module [M\|-]`, `:redef <decl>`, `:migrate <cell> <fn>`, `:set redef-mode <shadow\|hotswap>`, `:edit [n]`, `:image save\|load <file.fvm>`, `:quit`); `--listen` serves one shared project session over the versioned `flick-repl/0.1` Content-Length JSON-RPC protocol (`0600` Unix domain socket in the project cache directory by default, localhost TCP with a random bearer token in a `0600` discovery file on Windows or `--listen tcp`, or `--listen stdio` for editor-spawned processes; a second `--listen` attaches to the running server, and `--connect` attaches a streaming terminal/one-shot client with optional `--start` auto-launch, `SIGINT`-to-`interrupt` forwarding, `--file <path> --line <n>`, `--eval-file <path>`, `--interrupt`, `--restart`, and `--status`), supporting `describe`, `eval` (`{ text }` or `{ file, range }` preserving file spans on values and diagnostics), `evalBuffer`, `phraseAt`, `complete`, `signatureHelp`, `typeAt`/`hover`, `inspect`, non-blocking cross-client `interrupt`, `restart` (applying the 3-step restore policy and broadcasting `state` with `lostBindings`), `setBackend`, `history`, `shutdown`, and the session's watches through `watch/add`, `watch/list` and `watch/remove`, plus `output`, `result`, `diagnostics`, and `state` notifications and `watch/changed` for clients that asked for watches (with `--watch`, saved project files reload the shared session) (returning JSON-RPC `-32601` for unknown methods without crashing); `:backend` lists available engines with their mode (`live`/`replay`), version, and current marker, while `:backend <name>`, `:restart`, and automatic crash/interrupt recovery all apply one unified 3-step policy — imports, declarations, `:handle`, and `:provide` replay, serializable plain-data `let!` bindings restore as pure literals without re-running effects, and non-data `let!` bindings stay in scope for `:t`/completion marked lost with an actionable `:rerun <n>` hint; `:time` measures wall time on every engine (reporting median and interquartile range for `--runs <n>`, VM dispatch/frame/native-region counts on VM, and separate build vs run times on `replay` engines), `:alloc` measures exact Reference VM allocations, frees, FBIP reuse, RC increments/decrements, peak live objects, and optional `--check-leaks` verification, and `:profile` deterministically samples the VM frame stack at a fixed instruction interval to print a source-mapped self/total table and optional `--folded <file>` flamegraph stacks (engines without VM counters report `not available on <backend>` instead of zeros); `:compare` runs session declarations across selected or available `vm`/`live`/`replay` backends, passes plain-data `let!` values as literals without re-running earlier effects, refuses non-data `let!` dependencies naming binding, type, and phrase, prints an aligned comparison table with separate replay build time and difference highlighting (respecting float SameValueZero and exact integer rules), refuses effectful expressions under `--pure`, and exits non-zero in `--eval` mode when backends disagree; `:save` writes deduplicated imports, the latest version of each declaration in dependency order (synthesizing missing top-level signatures and dropping shadowed definitions), and `let!` phrases inside a generated `session` function with inferred effects/errors so the saved `.fl` passes `flick check` and runs once; `:stash` writes every phrase and command verbatim (commenting failed ones) for sharing or `:load` replay (which also loads `.fl` modules into the session); `:edit` opens phrase `n` (default: last phrase) in `$VISUAL`/`$EDITOR` as a temp `.fl` file and submits only when saved with non-empty changes; `:image save\|load` persists and restores the live VM heap, bytecode, and closed interfaces in `.fvm` format (restoring `let!` data without re-running effects, marking unserializable host resources lost with `:rerun <n>`, and rejecting mismatched compiler/IR hashes naming both hashes) |

At the root of a workspace without `[project]`, `check`, `build`, `test`,
`fmt` and `clean` without paths, `install`, and `migrate explicit-std` run on
every member, dependencies first.

`check`, `build` and the build steps of `run`, `dev` and `test` install
nothing, run no `main` and load no foreign module. An installed runtime
dependency of another version than the selected backend pins stops them with
`FLICK-P015` (exit code 2).

`test` streams human results after each test's cleanup, with success/failure markers, completion counts, timings, and the declaration `Module:line` under every failure, then prints a summary. Backends share the format and honor `--color`; auto color checks stdout, `NO_COLOR` and `TERM=dumb`. `--reporter json` writes one final object in declaration order (with `"place"` on failed entries only), without color or timings.

## Potential defects

`flick inspect App.Trip --emit defects` checks definitions in the module
without running the program. For each known defect source it finds, it shows
a shortest chain of references through the compiled modules. For example,
if `check_route` calls `first` and the project allows `first` to use
`let assert`, the report can include this line.

```text
App.Trip.check_route -> App.Trip.first -> let assert (App.Trip:6)
```

The command looks for `let assert`, `todo`, `Effect.die`, `Flick.Defect.defect`,
`Effect.or_die`, `Layer.or_die` and integer `unsafe_div` and `unsafe_rem`.
It includes a line number when available. Typed failures such as `Fail.fail EmptyRoute` stay out of the report.

References inside deferred computations and handlers count even if the code
never runs or the defect is caught. The analysis cannot see into foreign code
or follow every call through a function parameter. An empty report does not
guarantee freedom from defects. Findings leave the command's exit status and
the function's error row unchanged.

## Target and backend options

`check`, `build`, `run`, `dev`, `test`, `pack`, `doctor`, `inspect` and `doc` (when
checking examples) take `--target <name>` to select which backend component
runs (an official backend short name, the short name of a pinned
`[build.backend]`, or a short name discovered on `FLICK_BACKENDS_PATH`);
`check` also takes `--environment <backend/platform>` to check against a
specific target-support profile without editing `flick.toml`.
Without `--target`, the target comes from
`[build.backend]`, then `[build] target`, then the backend prefix of
`[build] environment`, and otherwise the default target backend (see
[Plugin-contributed commands and backends](#plugin-contributed-commands-and-backends)).
Outside a project, `flick doctor` without `--target` runs only the core checks
(compiler, store, git, plugins) and notes that no backend was selected; pass
`--target <name>` to include a backend's checks. An unknown target is
`FLICK-P059` (exit code `2`).

Backend-specific flags are declared by the selected backend component itself,
per command. `flick <cmd> --help` and `flick help <cmd>` display only the
selected backend's options for that command under ``Options of `<id>`:`` (pass
`--target <name> --help` to inspect another target's options). Options are also
configured persistently in `flick.toml` under `[target.<name>]`; CLI flags
override `flick.toml` (boolean flags accept `--<flag>=false` to override `true`
in `flick.toml`).

Passing an unknown option, a wrong-verb option, a cross-backend option or an
invalid value fails with `FLICK-P058` (exit code `2`). Legacy hardcoded target
flags (`--emit <target>`, `--emit-dts`, `--rt`) are removed with no
compatibility aliases and fail with `FLICK-P057` (exit code `2`), naming their
`--target` and `[target.<name>]` replacement (see the backend sections under
[Plugin-contributed commands and backends](#plugin-contributed-commands-and-backends)).

Arguments after `--` (such as `flick run app -- --rt`) are passed straight to
the program or script and are never parsed by `flick`.

### Code generation budget

If a build reports `FLICK-P013` with `generation: ran out of its fuel`,
increase the generator's budget. For example, this release build allows
150 billion units.

```sh
flick build --profile release --backend-fuel 150000000000
```

On `build`, `run`, `dev`, `test` and `inspect --emit output`, `--backend-fuel <n>`
overrides `build.backend-fuel` in `flick.toml`. Use a positive integer for `n`.
Wasmtime grants 50 billion units by default to each `generate` call, including
the replay that checks determinism. Preflight, plugin and memory limits stay
the same. The `flick/vm` flag `--fuel` limits execution of the program itself.

### Memory profile and report

`flick build --memory-report` prints where the built program uses memory; `--memory-report json` prints the same as JSON on standard output. It needs no board and no tools of a platform.

```sh
flick build --target vm --memory-report
```

```text
Memory of the debug build for `vm`

App.Main: main.fvm, VM image, 87437 bytes, sha256 0c5fd21eef08
  In the files
    header                               220  a section of the image
    interfaces                         20273  a section of the image
    code                               61058  a section of the image
    …
  In the memory of the target
    image                              87437  the built file
    static                                70  the built file
    heap                                   ?  unknown: `target.vm.limits.heap` is not set
    …
```

Every figure says what it counts and what it rests on:

| `basis` | Meaning |
| - | - |
| `exact` | counted in the built file, or fixed by it |
| `limit` | set by an option or by `[target.<name>.limits]`; the program may need less |
| `measured` | the most a run of this very file took |
| `unknown` | nothing says it; `bytes` is `null`, never zero |

| `stage` of the file | What it is | Known from the build |
| - | - | - |
| `vm-image`, `packed-image` | an image a VM loads, alone or in one file with the VM | each section of the image; the bytes of every `Static.area` |
| `web-assembly` | a module or component | code, data and names; the linear memory it declares and, for `native`, the stack in it; the bytes of every `Static.area` the program or the exports of a library reach; for each function at the edge of a component, what its canonical adapter copies through the memory |
| `linked-binary` | an executable a linker made | its size, not its sections; the bytes of every `Static.area` it reaches; `toolchain`, the compiler and its settings, when the file says them |
| `generated-source` | source that an engine compiles when it runs | the size of the sources, maps and declarations of all entries together; `runtime`, the packages the programs load; `program`, the identity of all modules; the bytes of every `Static.area`, as a limit, because a program reserves those of the modules it loads |

An adapter that copies nothing through the memory is `0`. One with a `memory` or `realloc` option is unknown, since a list or a string takes what its length needs, and the report names the options. Both are about the component around the module: what the module's own code asks of its allocator only the counters of a run show.

The size of a file is not the memory of the process that runs it, so the report has no figure for the process, nor for the call stack an engine keeps outside a WebAssembly module. The heap limit of the VM (`heap-bytes`) counts values, not the memory they are kept in. No target proves a bound in bytes; [`@no_alloc`](/reference/syntax/) proves that a function takes none.

A project may describe the memory of its target. Then every build, also one from the cache, checks that the program fits, and `FLICK-P073` names the region that is too small and what takes the most of it:

```toml
[target.vm.memory]
version = 1
firmware = "firmware.json"  # optional
measured = "peaks.json"     # optional

[target.vm.memory.regions.flash]
size = "4MiB"
origin = 0x42000000
access = "read-only"

[target.vm.memory.regions.sram]
size = "320KiB"
origin = 0x3FC88000
align = 16
reserve = "16KiB"
features = ["dma"]

[target.vm.memory.uses]
image = "flash"
static = "sram"
heap = "sram"
task-stack = "sram"

[target.vm.limits]
heap = "128KiB"
task-stack = "8KiB"
```

- The uses are `image`, `bytecode`, `constants`, `static`, `heap`, `frames`, `registers`, `arguments`, `scheduler`, `task-stack`, `scratch`, `buffers` and `verifier`. `verifier` is given back before the program runs.
- A use counts with its limit, or with its exact size when it has no limit. A use with neither leaves the free space of its region unknown.
- Sizes are integers or strings with `KiB`, `MiB` or `GiB`. Each use is rounded up to `align` of its region; the report shows the sum as `padding`.
- `alias-of` names the region that another one is a view of. Its uses count once, in the region it shows.
- `board = "boards/one.toml"` reads `[memory]` and `[limits]` from a file of the board. Then `flick.toml` places uses and lowers limits, and may not define regions.

The profile only plans: a build does not place anything in these regions.

`firmware` names a manifest of what the program runs beside. A section with `load` also takes its size in the region that stores its initial values:

```json
{
  "schema": 1,
  "name": "app",
  "identity": "build-17",
  "sections": [
    { "name": ".text", "region": "flash", "bytes": 200000 },
    { "name": ".data", "region": "sram", "bytes": 1024, "load": "flash" }
  ]
}
```

`"map": "firmware.map"` reads the sections from a link map of GNU `ld` or LLD instead; with both, they have to agree.

`measured` names the peaks of a run. They are shown only when `target`, the SHA-256 of the file and the `identity` of the firmware are those of this build:

```json
{ "schema": 1, "target": "vm", "artifact": "4f0c…", "firmware": "build-17", "peaks": { "heap": 90112 } }
```

For a program that an engine loads from several files, `artifact` is the `program` of the report instead of the hash of one file. More fields are optional: `allocations`, how many objects the run put on the heap; `retained`, the bytes the heap still held at its end, and `backing`, those of buffers among them; `used`, how much of `buffers` was given out; `made`, what the runtime made itself, by kind; `engine`, what ran it; `allocator`, the most the whole process had from the allocator of the system; `unmeasured`, what nothing measured, by name with the reason, which the report shows as unknown. The VM writes such a file ([how](../vm/#what-a-run-took)), and so do the programs of two other targets ([the first](../codegen/#what-a-run-took), [the second](../codegen/#what-is-known-about-memory-on-go)).

The JSON report has `schema` (now `1`), `target`, `build`, `profile` and `firmware`, and for each entry in `programs` the `artifact`, the `figures`, the `allocations` of a run with what the runtime `made` of them, the `regions` with their `entries`, and the `overruns`. `at_start` counts all uses of a region, `running` leaves out what is given back before the program runs, and `unassigned` is `null` when a use has no known size.

### Project templates (`new` and `init`)

`flick new <dir>` and `flick init` take their project templates from the
selected target backend (`--target <name>`, or the default target backend when
omitted) or from a third-party package named by `--from` (which conflicts with
`--target`). When `--template <name>` is omitted, `flick` picks `app` if the
contributor declares one, or the sole template if it declares only one.
Requesting an unsupported template fails with `FLICK-P060` (exit code `2`) and
lists every available template with its summary.
The `app`, `cli`, `lib` and `fullstack` templates of the official backends
declare `std` pinned to the default `std` release in `[dependencies]`
(decoupled from the compiler version), with the official packages their modules
use: `cli` for `cli`, and `ui`, `http` and `rpc` for `fullstack`. The `plugin`
and `prelude` templates declare zero `[dependencies]` and check and build
offline with the language `Prelude` alone.

Third-party template packages (`--from <source>`) accept a local directory
(`--from ./my-templates`), a gzipped tarball URL with its digest
(`--from https://example.com/tpl.tgz --sha256 <64-hex>`), or a git tag
(`--from https://example.com/repo --tag v1.0.0 [--subdir pkg]`), using the same
verification and package store as `flick add`. Remote `--from` URLs without
`--sha256` or `--tag` are refused (`FLICK-P032`). The generated project records
the verified source and component digest under `[[template]]` in `flick.lock`
(preserved by `flick install`). Official release-asset backends are pinned
under `[[backend]]` in `flick.lock` so later builds work offline. For the
templates bundled by official backends, see
[Plugin-contributed commands and backends](#plugin-contributed-commands-and-backends).

Template plans are pure file plans: any template returning host tool steps,
`resume`, `needs`, or escaping paths is refused with `FLICK-P055` before
anything is created. `flick init` keeps unrelated files and any existing
`AGENTS.md`, merges new lockfile pins into an existing `flick.lock`, and
refuses any other colliding file with `FLICK-P019` before writing.
[`flick agent init`](../agents/#the-section-in-agentsmd) adds a Flick section to
an existing `AGENTS.md`.

Every bundled template starts the project with the strict policy
`[lint] short-functions = "require"` and the canonical workflow as
scripts, which the generated `AGENTS.md` explains with the function forms,
and which agents, hooks and CI run alike:

```toml
[scripts]
fix = "flick fmt"
lint = ["flick fmt --check", "flick check --warnings-as-errors"]
test = "flick test"
ci = ["@lint", "@test"]
```

`flick run lint` then rejects a function written longer than its shorter
form, and `flick run fix` writes the shorter one.

## Outputs and the cache

In the `build --inputs` inventory, each item in `modules` has a `path` and
a `name`. Only a configured browser entry includes `"client": true`.

A build writes into `build.out-dir` (or `--out-dir`) and records the files
it wrote in `.flick/artifacts.json`. After successful publication, obsolete
manifest-owned files are removed, including after an emit-mode change or a
cache hit. `clean` removes the remaining owned files and empty directories;
other files in a shared output directory stay. Files built alone, outside a
project, list what the build wrote in `.flick-files` of the output instead,
and the next build into it removes the listed files it no longer writes.

Each executable produced by a host tool can be up to 256 MiB.
Other tool outputs and artifacts returned directly by
the backend component have a 32 MiB limit per file. If a tool exceeds its
output limit, Flick reports `FLICK-P050` and keeps the previous build.

The cache keeps the files of each build in the store of the user cache, and a
small record of them in `.flick/cache/` of the project, by a key over the
normalized selected roots separately from the available sources of the
project, its effective configuration, the profile, target options
and output settings, the compiler (version and binary), the backend component
and its pinned runtime graphs, and the package inputs reported by the selected
backend (its manifests, lockfiles, and the Flick sources of installed
packages). Any change of these is a miss; a hit writes exactly the files the
build would. A hit loads no backend component: the component's descriptor
and its answers about the project's packages are kept in the package store
by the component's digest and the exact files they were asked about. The
digest of a host tool, and that of an installed runtime package,
are kept there too, and computed again when a file's path, size,
modification time or inode differs. A miss starts loading the component
while the modules compile.

Only a build the cache may keep, a clean one in a project without
`--emit-ir`, asks the backend for its output twice, at the same time, and is
stored only when both answers are equal. `run`, `test`, `inspect`, the REPL's
`:js` and `:go`, `--emit-ir` and builds outside a project ask once. The
backend checks its target beside these calls, and its refusal is what the
build reports, whatever they answered.

A backend may emit a profile
[in units](https://github.com/bondiano/flick-lang/blob/main/docs/backends/contract.md#optional-emission-in-units).
A build that misses the cache then emits again only the modules whose code the
edit can have changed and takes the others from the package store, checked by
their digests. Only the emitted ones are asked for twice. The files are those of
a clean build.

For the VM the unit is a definition: a build lowers again those that read
something the edit changed, and the image is that of a clean build too. In
release it also optimizes only the modules that read such a thing, and keeps the
copies of generic functions. A program with `foreign` functions of its own, an
HTTP server, `@no_alloc`, or a module named like one of the library is lowered
as a whole.

Checked packages can also come from a read-only replica. Set
`FLICK_PACKAGE_CACHE_POLICY` to the absolute path of an operator-owned JSON
file containing `endpoint`, `namespace`, `builder` and `catalog_sha256`.
Flick verifies the pinned catalog, the compiler binary, the locked package
action and the object's digest before reuse. A miss builds from local
inputs. `--offline` uses previously admitted objects from the same policy.
The [replica protocol](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/checked-package-replica.md)
describes the catalog and its publication. Pinned VM programs can fetch
missing objects from a remote store that `FLICK_STORE_REMOTE_POLICY` names;
the [VM reference](../vm/) describes its policy. `flick run --target vm
--store <dir> --code <group>:<member> -- <args>` calls one value of a pinned
program by its code reference, its arguments written as Flick literals
([pinned code](../vm/#pinned-code)).

Watch commands compare individual paths and their state, including file
creation and deletion; one unrelated timestamp cannot hide another edit.
They wait for a notification of the file system and build once it has sent
none for 10 ms and two looks at the files agree. Where notifications do not
come, as on some network drives, they look at the files every 200 ms and
wait 50 ms between the two looks. After a change they follow the source
roots and path dependencies `flick.toml` has then.

## Running and replacing an app

`run` and `dev` build with the selected target backend. Each build
goes into an atomically reserved generation `.flick/run/<pid>-<n>/`, never
written again once its process starts, so a running program always sees the
files it started with. The CLI owns the generation from construction through
shutdown; `clean` preserves live construction reservations and running
children. The generation is removed after shutdown.

`dev` builds the next version while the current one runs. A failed build
leaves the current version running. A successful one first stops the
current version as SIGTERM does: the runner interrupts `main`, joins its
fibers and runs its finalizers. The new version starts only after that. A
shutdown that fails (any exit code but 143) stops the restarts with
`FLICK-P021`, and the runner's report of the cause stays on stderr.

SIGINT and SIGTERM reach the app; `flick` exits only after it, with its
exit code.

## Dependencies

`install` and `update` first fetch the Flick libraries `flick.lock` pins,
and `add` with `--git`, `--url` or `--path` and `remove` change
`[dependencies]` (see [project.md](../project/#flick-dependencies)). The
target-ecosystem portion of `install`, `add`, `remove`, `update` and `deps` is
delegated to the project's selected backend, along with the closure's
`[target.<name>.dependencies]` for that backend. When the selected backend
manages no packages of its own, `flick install` handles Flick `[dependencies]`
alone without invoking a target package manager, while target package
operations such as `flick add <pkg>` (without `--path`, `--git` or `--url`)
fail with `FLICK-P063` (exit code 2) naming the backend and suggesting those
source options. Target-specific package managers and version checks are
documented under
[Plugin-contributed commands and backends](#plugin-contributed-commands-and-backends).

After `flick update`, the summary on stderr lists the previous and new
versions of Flick libraries and the official backend recorded in `flick.lock`.
It also marks additions, removals and libraries fetched again without a change.
For two commits of the same GitHub repository, the summary links to their
comparison. If the files under the same Git tag changed, Flick warns even
when the version stayed the same. `--diagnostics json` reports that warning
as a `log` event and omits the summary. `--quiet` suppresses both.

`pack` checks or release-builds the project for the selected target, refuses any
`todo` or `echo` left in it (`FLICK-P024`), and warns on stderr if the declared version is
too low or a previous release could not be compared. Whenever `flick.toml` declares `[package]`
(`name` and `version`), core writes a deterministic Flick source tarball
`<name>-<version>.tgz` containing `flick.toml`, the source directory (excluding
test companions), any declared `[package] plugin` component, and readme/license
files under `package/`, without timestamps or owners so the same sources give
the same bytes; stdout prints `<sha256>  <path>` for `flick add --url --sha256`.
A library inheriting `[[workspace.plugins]]` is refused (`FLICK-P032`). If the
selected backend also declares an optional `pack` command, core verifies emitted
`.iface` files (`FLICK-P020`) and delegates target packaging to that backend
(if a backend artifact collides with the Flick source tarball filename, it is
placed under `<out-dir>/<target>/`). Backends without a `pack` command run a
target-aware frontend check and write only the Flick source tarball.

## Comparing the public API

`flick diff [ref]` checks both revisions. The suggested version starts from
the version declared in the Git revision, even if you have already changed
the working tree's version. Flick reads `[package].version` or, in its
absence, the version reported by the backend.

With no `ref`, both `diff` and `pack` use the highest stable SemVer tag
reachable from `HEAD` for this package, such as `std-v0.5.0`. A standalone
package at the repository root can use `v0.5.0` if it has no package tags.
A clean tagged release compares with its predecessor. Local edits to the
sources or manifest compare with the tag at `HEAD`. Use an explicit revision
such as `flick diff HEAD` to choose another baseline.

When the package's `when` or the module's `@when` changes, Flick compares
their combined conditions across the backend and host environments of
both revisions. Losing any
previously supported environment is a major change, even if the current
build still works. Gaining support without a loss is a minor change.
Reordering `js || go` to `go || js` leaves the API unchanged. If Flick cannot
verify a changed condition, it reports a conservative major change.
The comparison does not detect changes to host or backend definitions alone.

The API determines a minimum. An addition requires a minor release,
a removal or an incompatible change a major release, and an unchanged
API a patch release. Before 1.0, both additions and breaking changes require
a minor release. A larger increase is fine. Build metadata alone never
increases a version. A prerelease sorts below the corresponding stable version.

`flick diff v1.2.3 --check-version` exits with 1 if the declared version is
too low or the versions cannot be checked, for example when the baseline
has no stable version. Without this flag the comparison is advisory.
Both modes require a revision and two projects that check successfully.

`--json` writes one object to stdout, including when a version check fails.
It has `schema-version` (1), `revision`, `previous`, `declared`, `required`,
`sufficient`, `bump` and `changes`. Unavailable versions and an undecidable
`sufficient` are `null`. Each change has `module`, `kind` (`added`, `removed`
or `changed`), `name` and `bump`. Changed entries also have `was` and `now`.
Diagnostics for a missing revision or a failed build go to stderr.

### Comparing behavior

`flick diff v1.2.3 --prove` compares the contracts and results of public
functions on inputs the earlier version accepted. It uses the same revision,
working tree snapshot and proof engine as `flick prove --against`. Private
helpers can affect a public function, but their own contracts do not set the
package version.

- `BREAKING` raises the minimum to a major release under the rules above.
  A function may reject an input it accepted before, allow a result it
  previously ruled out, or break its contract on a previously valid input.
- `CHANGED` gives a counterexample when the results differ. Review it before
  releasing. A bug fix can change a result without breaking the contract.
- `INCOMPLETE` leaves compatibility open, for example when the prover cannot
  compare an effectful body. It does not by itself raise the minimum.

With `--json`, the same object gains a `behavior` field with the comparison
outcome, counts, affected functions, proof obligations and available
counterexamples. Its `breaking` flag records confirmed breaks. The top-level
`changes` still lists structural changes. `--check-version` checks the combined
minimum. To require a completed proof of preservation, run
`flick prove --against v1.2.3` separately. Ordinary `diff` and `pack` skip
the proofs.

## Checked package documentation

`flick doc --out-dir api --check-examples` writes documentation from the checked
public interface and its `///` comments, and checks their fenced Flick examples
with the package imports available. By default it emits Markdown (`--format markdown`);
pass `--format json` to emit a structured `api.json` catalog with tokenized
signatures, member comments, effect summaries, and cross-module typeclass instances.

Runnable examples compile in memory and execute through the project's selected
backend (or `--target <name>`), using that target's own toolchain and runtime.
Short pure examples may use `// => expected` assertion comments without writing
`let main () = …`; `flick doc --check-examples` wraps, batches, and runs them in
parallel. Pass `--examples-cache <path>` to reuse verified example hashes across
runs. Parse, type, undeclared-import (`FLICK-P062`), unsatisfied `fail`
(`FLICK-P062`), and runtime (`FLICK-P061`) failures report diagnostics with
source spans inside the original `///` comment and write no files. Pass
`--check-coverage` (optionally scoped with repeatable `--coverage-package <name>`)
to fail when any non-hidden public module or declaration lacks a `///` comment.
Private declarations are not separate API entries. A public re-export uses the
original declaration's documentation.

`--source-base-url https://host/repo/blob/REV/package` links declarations to
paths relative to the project root and their original source lines. Choose a
fixed revision for reproducible links. Without this option, no remote URL is
guessed. `--std` documents the compiler's checked built-in modules and declared
official source packages instead of compiling the standard library as a user
project. With `--std`, the source URL maps the repository root (`packages/core`,
`packages/std`, and sibling official packages).

The site's [standard library API](../../api/) consumes the structured
`flick doc --std --format json` catalog directly, providing package and category
navigation, clickable signatures, typeclass instance tables, and instant symbol
and type-signature search. API declarations and source comments are shared
between English and Russian navigation. See
[Your own typed DSL](../../handbook/typed-dsl/) for generated declarations and
the boundary between compilation errors and domain errors.

## Streams and exit codes

stdout carries only the result: the app's output, the test reporter, a
printed representation. Diagnostics and service messages go to stderr.
With `--diagnostics json` stderr is NDJSON, one event per line, every event
with `schema-version`: `diagnostic`, `log` (service messages),
`application-stderr` (the app's or the tests' stderr) and
`package-manager-output` (target tool output), the last three as
`{ "type", "channel", "text" }` without ANSI codes. `prove --against` adds one
[`comparison`](../../handbook/verified-refactoring/#use-the-report-in-a-tool). A `diagnostic` has
`code` (`FLICK-…`), `severity` (`error`, `warning`, `note`), `message`, `path` and
`range` (`start`, `end`: UTF-8 byte offsets, end exclusive; both `null`
without a location), then `related` locations with their messages and
`fixes` (a message, `safe` when `check --fix` applies it, and edits, each a
`path`, a `range` and a `replacement`). Where `flick prove` finds values with
which a contract fails (`FLICK-T087`, `FLICK-T088`, `FLICK-T089`), the event has
`counterexample`: `arguments`, the value of each parameter by its name, and
`calls`, each a `function` and a `result` that its contract allows. A result of
a call is no input, and the function may never return it. Values are strings,
written as in the message. A parameter that is missing may have any value, `_`
stands for any value of a field, and `calls` is missing when there are none. A
canonical rewrite (`FLICK-T097`)
also has `rewrite`: its stable `rule` (`canonical.reference`,
`canonical.accessor`, `canonical.operator`,
`canonical.partial-application`, `canonical.operator-section`,
`canonical.application-hole`, `canonical.anonymous-section`,
`canonical.numbered-section`), its `safety`
(`desugaring-equivalent` and `proven-safe` are applied without asking,
`manual-refactoring` and `unsupported` never), the `costs` of the written
form and of the replacement (`tokens`, then the `rank` of the form's family;
the second is strictly less) and `before`, the text the edit replaces as it
was checked. `check --fix`, `fmt` and the editor skip a rewrite whose file
no longer reads `before` there, and `check --fix` writes no file that
changed while it was checked (`FLICK-P004`).
`fmt`, `agent init` and `agent fix` stage each change beside the original. They refuse to
replace a symbolic link. On Unix they also refuse files with multiple hard
links and preserve the owner, group and permission bits on replacement. If they
cannot do so, they leave the file in place and report `FLICK-P004`.
In human mode the app's stderr passes through as it is.
`test --reporter json` writes its object to stdout, and the stdout of
`flick lsp` and `flick mcp` carries only the protocol.

`--silent` is an alias for `--quiet`, accepted before or after the command.
It suppresses service output, not warnings or errors, and leaves useful stdout
(such as `build --inputs` JSON or the app's output) intact. It conflicts with
`--verbose`; `--warnings-as-errors` still promotes warnings and changes the exit code.

### Timings

`--timings` reports on stderr, after the diagnostics, how long the command's
phases took, the work measured inside them (such as checking the built-in
modules), the ten modules that took longest to check and, when the build
cache missed, the inputs that differ from the build cached last. What a
command spends in a process it starts, the app or the tests, is the phase
`Running a child process`. A watching command reports each run: `check` and
`build` after it, `test --watch` and `dev` after its build. With `--diagnostics json` the report is one event of type
`timings` with `stages` and `phases` (each a `label` and `micros`), `metrics`
(each a `label` and `bytes`), `modules` (each a `module` and `micros`, the
slowest first), `cache-misses` and `test-runs`, why `flick test` ran the
tests instead of [reusing a run](../testing/#repeated-runs). The measurements are no input of the build
cache.

A build through a backend component names its work by phase. While it
resolves the project and checks the build cache: `project resolved`,
`backend component read`, `backend component digest`, `backend component
init`, `backend descriptor cache`, `backend component tools discovery`,
`backend packages report` (once for each report of the project's packages,
all the rounds of files it asks the component for together) and `build cache
key`. A build that missed the cache loads the component and reads the lowered
built-in modules on other threads while its modules compile, so those phases
overlap the stages around them. While it emits: `backend prepare
request`, with its parts `backend prepare: …` (preflight and pruning, the
program, its CBOR encoding, foreign bindings and exports, source inputs,
interface inputs, the facts of each projection the backend asks for,
resources and environment);
then `backend handshake`, `backend host input snapshot` and the request
validation, which runs beside the program's CBOR encoding; each component
call, `backend check-target`, `backend generate #1` and `backend
determinism replay generate #2`, all three at once, with their parts `host
inputs & request`, `instantiate` and `guest call`; the validation of each
result, `backend cache key`, `backend external tool steps`, `backend
outputs`, and `backend emission residual`, the time no phase names. A backend that emits
in units has `backend units: read`, `generate` and
`write` in place of the validation, the encoding and the component calls, and
the report counts the modules it summarized and the units it emitted. Phases
that run at once overlap, so they add up to more than the stage. `Sizes`
in the human report, and `metrics` in the event, give the bytes the backend
request carries: `program_bytes` (the CBOR program), `inputs_bytes` and that
of each kind of input (`source_bytes`, `interface_bytes`,
`target_facts_bytes`, `foreign_bytes`, `resource_bytes`, `lockfile_bytes`),
and `request_bytes`, both together.

`Generation` is the work of the backend component for one build, with the time
that passed and the time a processor worked on its calls. The calls run at once, so the second
number may be larger than the first; it is smaller when a call waited for a
processor. Below it are the phases that the component names, such as `optimizer:
inline` and `print`, each with its own time, without the phases inside it, and by
how much the memory of the component grew in it. With `outside the phases` they
add up to all its calls but the replays. A build in units has one call for each
module that is summarized or emitted, and the phases of all of them are
together. Then come counts, among them why the
optimizer stopped: at a limit of its rounds, its work or the size of the code.
Not every component names phases. With `--diagnostics json` they are
`generations`, each with its `run`, `micros`, `cpu-micros` (`null` where the
system does not measure it), `calls` by operation with their `count`, `phases`
and `counters`. Runs with the same
beginning of `run` had the same request. What is measured cannot change what is
built: the component gets no time, and the replay of each call, which nobody
listens to, has to give the same.

The report also says what the module cache did with each module of the
run: `reused` (kept in memory by a watching command), `taken from the store`
(saved by an earlier process), `not storable` (a module that every process
checks, such as one with inline modules), `no earlier entry` (another compiler
wrote it, too), `value not kept` (its saved result is gone or damaged), or the
first thing its check read that differs now: `source`, `file`, `config`, `mode`
(a build after a check needs its code too), `project modules` (another module
answers to a name it looked up), `implicit packages`, `plugin inputs`, `plugin
output`, `module arguments`, `proof inputs`, `observed interface` (of a module
it does not import) and `import M`, followed by what changed in `M`
(`import App.Base ← source`). Of `M` a check reads the values that its text
names, and types, classes and instances; a change of another value of `M` is no
reason. A text that comes back, by an undone edit or
another branch, is taken from the store as well.
The human report counts them and lists the modules checked again, at most
twenty; with `--diagnostics json` the event has `module-cache`, each entry a
`module` and its `reason`, ordered by module. A reason names an input, never
its value. `cache-misses` explains why a whole build was not taken from the
build cache; these reasons explain the checking of each module.

#### What a check did

A check is a set of questions: the text of a module, its check, what it
exports, what another module sees of it. Each answer is kept with what it was
made from, and a later run asks again only what changed. The human report sums
this up:

```text
Inputs: 1 new or changed of 744
Queries: 5 ran, 2 of them gave the answer of before; 531 confirmed, 0 returned to an earlier answer; 62 values loaded
  interface of App.Base: +added ~changed -removed
```

With `--diagnostics json` the event has `checks`, one for each check of a
project in the run, with three lists in the order of names:

- `queries`: for each kind of question its name `query`, whether it is an
  `input` (it reads a file or a setting, so every run asks it), and the counts
  `ran`, `same` (it ran and gave the answer of before, so nothing ran because
  of it), `confirmed` (what it was made from is the same, so it did not run),
  `returned` (an earlier answer came back, as after an undone edit) and
  `loaded` (values read from the store).
- `renewed`: each question whose answer of before did not stand: `query`, `of`
  (a module or a setting), `by` when the answer is for one module alone,
  `because` (the first thing it read that changed, absent for an input) and
  `gave`: `changed`, `same` or `returned`.
- `interfaces`: each `module` that others see otherwise, with the names of the
  values `added`, `changed` and `removed`, and `types` when a type, a class or
  an instance changed.

`counters` tells what the command read from the store of the user cache and
gave it, in objects and in bytes: `store: objects read`, `store: objects
written`, and `store: objects shared` for results the store had already.
`store: records missing` counts inputs without a saved result, and `store:
objects missing` and `store: objects damaged` results that a record names but the
store no longer has whole. [The list of all
counters](https://github.com/bondiano/flick-lang/blob/main/docs/architecture/user-cache.md#counters)
has their units. The steps of a toolchain and the remote store have counters and
messages of their own too.

`status` is `completed`, `failed` (the command found an error; the report has
what it did until then) or `canceled` (a signal ended it). A zero was counted.
What was not counted is not there: `checks` is empty when the build cache
answered the whole build, or when modules import each other in a circle. The
report has no path of the machine, no text and no value of a setting. It
changes neither what the command makes nor its exit code.

`schema-version` stays the same while fields are only added, so skip those you
do not know. It grows when one is removed or means something else.

#### Dependencies of a module

`flick inspect App.Base --emit deps` prints what the last check of the project
recorded about a module. It reads the user cache, checks nothing and writes
nothing. If the text changed since, run `flick check` first.

```json
{
  "schema-version": 1,
  "module": "App.Base",
  "reads": [
    {
      "id": "module App.Base",
      "of": "App.Base",
      "query": "module",
      "edges": ["source App.Base", "setting config", "…"]
    }
  ],
  "read-by": [
    { "id": "module App.Base", "of": "App.Base", "query": "module",
      "edges": ["exported App.Base", "said App.Base"] },
    { "id": "exported App.Base", "of": "App.Base", "query": "exported",
      "edges": ["values App.Base"] },
    { "id": "values App.Base", "of": "App.Base", "query": "values",
      "edges": ["named App.Base by App.Main"] }
  ],
  "truncated": false
}
```

`reads` goes from the module to what its check stands on, `read-by` to
everything that stands on the module; the nearest come first, and a question
that several others lead to is there once. `edges` names the next questions by
their `id`: in `reads` in the order they were read, in `read-by` by name. The
`query` at the end of an edge says what was read: `source` is the text,
`exported` the whole interface, `named … by …` the values that one module names
in another. `absent` marks a look for a module that is not there: one of that
name would change the answer. Each list ends after 2000 questions, and
`truncated` says so.

Every saved build, module and file of the built-in modules carries a
checksum over its kind, its key and its bytes, and so does every kept
result of a plugin, descriptor of a backend, answer of a backend about
packages and digest of a tool or runtime. An entry with a changed
byte, one cut short and one saved under another key are never used: the
command does that work again and its next save replaces the entry.
`Rejected as damaged:` in the human report, and `rejected` in the event,
names each such entry and why, as it does an object of a `--store` that a
run of the VM [set aside](../vm/).

Explicit `build` and `build --watch` show one updating line with the current
phase and elapsed time when stderr is a TTY, `TERM` is not `dumb`, and `CI` is
unset. Pipes, CI and dumb terminals get one line per phase, without animation.
Color follows `--color` and `NO_COLOR`; disabling color does not disable animation.
The live line is cleared before diagnostics and the final summary. Internal builds
in `run`, `dev` and `pack` do not show this progress. `build --inputs` prints only
its JSON inventory on success, without progress or a summary.

| Code | Meaning |
| - | - |
| `0` | success; for `fmt --check`, every file is formatted |
| `1` | errors in the code, failed tests, an unformatted file, a failed app or cleanup |
| `2` | a wrong invocation or configuration, a missing or wrong dependency or toolchain |
| `3` | an internal error of Flick |
| `130` / `143` | SIGINT / SIGTERM stopped the app and its cleanup succeeded |

## Plugin-contributed commands and backends

Everything above describes the backend-neutral core of `flick`. Built-in
plugins and official target backends contribute their own commands, target
options, project templates, dependency managers, packaging steps, and
environment checks (see [Contributed commands](../commands/)).

### Built-in `std`

| Command | What it does |
| - | - |
| `schema export <M.codec> --target json-schema-2020-12 --out <file>` | a command of `std` (`std:schema export`): exports the strict JSON Schema of a `PureCodec Json a` by running through the project's selected backend |
| `schema export <M.api> --target openapi-3.1 --out <file>` | a command of `std` (`std:schema export`): exports an `HttpApi.Api` value as an OpenAPI 3.1 document, the same document `HttpApi.openapi` makes, running through the project's selected backend (see [Clients and documents](../http-api/#clients-and-documents)) |

`schema export` (also invocable as `flick std:schema export`) compiles an
in-memory exporter module against the project and runs it through the project's
selected backend in an isolated temporary generation, writing no generated
modules to the project tree. A schema that cannot be exported strictly fails
with `FLICK-D008` pointing at the exported declaration.

### `flick/js` backend (`--target js`, default)

Selected by `--target js`, `[build] target = "js"`, or as the default target
backend when no target is configured.

| Command | What it does |
| - | - |
| `ffi import <pkg> --out <dir> [--select a,b]` | a command of the JavaScript backend (`js:ffi import`): reads the `.d.ts` of an installed package and writes `<dir>/<Pkg>/Generated.fl` with a coverage report; `--select` imports only the named exports (see [Importing a package's `.d.ts`](../ffi/#importing-a-packages-dts)) |
| `ffi check [paths]` | a command of the JavaScript backend (`js:ffi check`): checks generated and reviewed bindings and their policies against the installed packages; without paths the source root |
| `content-mapper [--declarations <paths>…]` | a session command of the JavaScript backend (`js:content-mapper`): serves TypeScript's [Content Mapper](../editor/#content-mapper) requests for `.fl` files on stdio, started by `@flick-lang/content-mapper`; `--declarations` instead writes the projection of each `.fl` file under the paths beside it as `Name.d.fl.ts` and exits |

- **Options (`[target.js]`)**: `--typescript` (`build`, `inspect`),
  `--declarations` (`build`), `--promise-facade` (`build`), `--schema-aot`
  (`build`; runs a `node` toolchain step, requiring `"node"` in `[tools]` or
  `--allow-tool node` outside a project), `--runtime rt|effect` (`build`,
  `run`, `dev`, `test`, `inspect`; default `rt`), and `--devtools[=url]` (`run`,
  `dev`; sends server entry spans to the Effect DevTools, default URL
  `ws://localhost:34437`, see [observability](../observability/#devtools)).
- **Project templates**: `app`, `cli` (a [`cli` block](../cli-dsl/) entry),
  `fullstack` (server and client entries sharing a [`server fn`](../server-fn/)
  module with Vite), `lib`, `plugin` (a Prelude-only library with a
  [plugin](../plugins/) crate in `plugin/` and zero Flick dependencies), and
  `prelude` (a minimal Prelude-only library with zero Flick dependencies).
- **Client runner**: client entries (`target = "client"`) run through Vite via
  the backend's `run-client` / `dev-client` commands (requiring `"node"` in
  `[tools]`).
  In development the Vite plugin reads `"client": true` from `build --inputs`
  and removes unused server implementations before sending the module to
  the browser.
- **Build cache inputs**: `package.json`, `pnpm-lock.yaml`, and the manifests
  and Flick sources of installed packages.
- **Dependencies**: dependency commands run `pnpm` (requiring
  `[tools] "flick/js" = ["pnpm"]` in `flick.toml`, else `FLICK-P051`). Every
  command that changes `package.json`, its lockfile or the tree first checks
  that `pnpm --version` is the version `packageManager` pins (`FLICK-P016`,
  exit code 2, nothing changed); the message names the pinned version and how
  to activate it, and `flick doctor` prints both versions. `install --locked`
  without `pnpm-lock.yaml`, or with one out of date, is `FLICK-P017` with exit
  code 2.
- **Packaging (`pack`)**: stages `package.json` with entry `bin` fields, checks
  JS `.iface`/`.d.ts` companions and `exports`, and optionally runs pinned
  `pnpm pack` to produce an npm tarball for apps with `package.json`.
- **REPL for scripts and agents**. Locally or with `--connect`, use `--type` to check a type, `--doc` for documentation, `--complete` for completions, `--search` for search, `--deps` and `--impact` for dependencies, and `--test-affected` to run affected tests. Add `--format json` for one JSON object or `--timeout 5s` to bound the execution of each phrase. See [examples and exit codes](../repl/#automation).
- **Interactive REPL (`repl`)**: supports `--target js` and `:backend js` in a
  persistent Node.js process on Flick's `rt` runtime (`live` mode) with
  incremental ES module chunks, `<repl:N>` source maps, cooperative fiber
  interruption, and automatic crash/grace-period restart under the unified
  3-step restore policy (`:restart`, `:rerun <n>`).
- **Environment checks (`doctor`)**: reports Node.js, pnpm,
  `@flick-lang/runtime`, `effect`, the Content Mapper, and optional adapters
  without checking Go.
- **Interactive REPL (`repl`)**: supports `--target js` and `:backend js` in a
  persistent Node.js process on Flick's `rt` runtime with incremental ES module
  chunks, `<repl:N>` source maps, cooperative fiber interruption, `:js` code
  views, and `:compare --backends …,js`.

Removed legacy flags (`FLICK-P057`) for `flick/js`:

| Removed flag | Replacement |
| - | - |
| `build --emit js` / `test --emit js` | `--target js` (or omit; `js` is default) |
| `build --emit ts` | `--target js --typescript` (or `[target.js] typescript = true`) |
| `build --emit-dts` | `--declarations` (or `[target.js] declarations = true`) |
| `build\|run\|dev\|test --rt` | `--runtime rt` (default on `flick/js`; use `--runtime effect` for Effect) |
| `inspect <M> --emit js` | `inspect <M> --emit output --target js` |
| `inspect <M> --emit ts` | `inspect <M> --emit output --target js --typescript` |

### `flick/go` backend (`--target go`)

Selected by `--target go` or `[build] target = "go"`. The 256 MiB executable
limit applies to the linked binary that `go build` creates, such as `flick-main`.

| Command | What it does |
| - | - |
| `ffi import <pkg> --out <dir> [--select a,b] [--dir <mod>]` | a command of the Go backend (`go:ffi import`): inspects a Go package via `go/types` using pinned `go` and writes `<dir>/<Pkg>/Generated.fl` with a coverage report; `--select` imports only the named exports and `--dir` points at a local Go module directory (see [Importing a Go package](../ffi/#importing-a-go-package-goffi)) |
| `ffi check [paths] [--dir <mod>]` | a command of the Go backend (`go:ffi check`): checks generated and reviewed Go bindings and their policies against their Go packages; without paths checks the source root |

- **Options (`[target.go]`)**: `--cgo` (`build`, `run`, `dev`, `test`; enables
  `CGO_ENABLED=1`, default `false`), `--sources-only` (`build`; emits Go
  source files under `go/<entry>/` or `go/lib/` without running `go build` or
  requiring `go` on `PATH` or a `main` entry, default `false`), and `--kind`
  (`build`; `app` or `library`, default `app`).
- **Project templates**: `app`, `cli`, `lib`, `plugin` (Prelude-only, zero
  Flick dependencies), and `prelude` (minimal Prelude-only library with zero
  Flick dependencies), all with `[build] target = "go"`,
  `[tools] "flick/go" = ["go"]`, and no `package.json`.
- **Dependencies**: manages no foreign packages of its own; `flick install`
  handles Flick `[dependencies]` without needing Node or pnpm, while target
  package operations such as `flick add <pkg>` (without `--path`, `--git` or
  `--url`) fail with `FLICK-P063`.
- **Client runner**: client entries (`target = "client"`) are unsupported
  (`FLICK-P067`).
- **Packaging (`pack`)**: declares no backend `pack` command; runs a
  target-aware frontend check and writes only the Flick source tarball without
  Node, pnpm, or `go`.
- **Checked documentation examples (`doc --check-examples`)**: compiles and
  executes runnable examples as native Go binaries without Node.
- **Interactive REPL (`repl`)**: supports `--target go` and `:backend go` in
  `replay` mode with `GOCACHE` + per-phrase generation caching, embedded Go
  literals for serializable `let!` bindings, separate build/run timings,
  `:set replay-effects <warn|refuse>`, and unified session switching/recovery
  (`:backend`, `:restart`, `:rerun <n>`).
- **Environment checks (`doctor`)**: checks `go` and `[tools]` without checking
  Node.js or pnpm.
- **Interactive REPL (`repl`)**: supports `--target go` and `:backend go` in
  `replay` mode with `GOCACHE` and per-phrase generation caching, embedded Go
  literals for serializable `let!` bindings, separate build/run timings,
  `:set replay-effects <warn|refuse>`, `:go` code views, and
  `:compare --backends …,go`.

Removed legacy flags (`FLICK-P057`) for `flick/go`:

| Removed flag | Replacement |
| - | - |
| `build --emit go` / `test --emit go` | `--target go` (or `[build] target = "go"`) |

### Built-in `flick/vm` target (`--target vm`)

Selected by `--target vm`, `[build] target = "vm"`, or `[build] environment = "vm/native"`.
Runs compiled Flick programs and test suites directly in process on the built-in [Virtual machine](../vm/) without spawning `node` or `go` (formal guarantees of the VM tiers, sessions, hot swap, and images are documented in [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md) and [`docs/formal/memory.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/memory.md)).

For `build`, `run`, `test` and local `repl`, `--runtime server|client|mobile|dev` overrides `runtime` under `[target.vm]` in `flick.toml`. Omitting both selects exactly `dev`. With the following setting, `flick run --target vm` uses `client` and `flick run --target vm --runtime server` selects `server` for one run.

```toml
[target.vm]
runtime = "client"
```

The `client` and `dev` runtimes support [native windows](../vm/#native-windows) when built with `window`. From the repository root, run `flick run --project examples/vm-window` and press Space to change the color.

Use `flick build --target vm --runtime mobile` to check and build a shared `.fvm` image for iOS and Android. The [mobile host](../vm/#embedding-on-ios-and-android) embeds `flick-vm-c` with `dist-mobile`, forwards taps and drags to Flick and draws the frame. The mobile Engine runs with `--native off` and rejects `--native on`.

The embedded VM applies the selection to source, `.fvm` images and tests. For projects targeting `vm`, `flick check` reads the manifest setting. The HTTP listener is available in `server` and `dev`. The `client` runtime retains outbound requests through the host bridge. A missing service in reachable code prevents entry into `main` even with `all` permissions. Select the build profile, `--tier` / `--vm-tier` and sandbox permissions separately. With `--attach` and `--connect`, the serving process owns the choice. A rejected image or code replacement leaves the session intact. Rebuild applications of an earlier image format and save REPL snapshots again.

For `--exe`, a nonempty `FLICK_VM_BIN` specifies the exact file. Otherwise the CLI looks for `runtimes/<runtime>/flick-vm` relative to the directory containing `flick`. Only if that file is absent does it try the adjacent `flick-vm`. Both names take the `.exe` suffix on Windows. The CLI works offline. A missing binary produces `FLICK-P013`. A distribution, platform, ABI, format, compiler or IR mismatch produces `FLICK-P012`. Even a pure application requires a `dev` binary when the setting is omitted. The cache key includes the distribution and the SHA-256 digest of the entire binary. Use `flick-vm --runtime-info` to print the inventory as JSON without running an application.

- **Options (`[target.vm]`)**: `--tier <tier>` (`build`, `run`, `test`; accepts `reference` or `engine`, defaulting to `engine`, with `--vm-tier <tier>` also accepted on `run`, `test`, and `repl` where `repl` defaults to `reference`; a value from before the rename fails with `FLICK-P058` naming its replacement: `0`/`tier0` → `reference`, `1`/`tier1` → `engine --native off`, `2`/`tier2` → `engine`), `--native <on|off>` (`build`, `run`, `test`; whether the Engine also runs native code, on by default when `native-regions` is enabled outside `mobile` and off otherwise; Reference ignores it), `--exe` (`build`, boolean, default `false`), `--prepared` (`build`, boolean, default `false`; also writes [prepared images](../vm/#prepared-images-fvb) `<entry>.fvb`), `--capabilities <all|pure|untrusted>` (`build`, `run`, `test`, default `all`), repeatable `--allow-capability <cap>` and `--deny-capability <cap>` (`build`, `run`, `test`; `fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input`; `run` and `test` check them before code starts, including on `.fvm` images), `--fuel <n>` (`build`), `--heap-bytes <n>` (`build`), `--wall-time <dur>` (`build`; `500ms`, `5s`, `2m`, or milliseconds), `--max-stack-depth <n>` (`build`), `--record-profile <path>` (`run`; writes a deterministic, privacy-safe CBOR `flick.vm-profile` v1 profile without raw values or private paths for opt-in AOT guidance via `--vm-profile`), and `--profile-label <label>` (`run`; optional sanitized provenance label stored in the recorded profile header, default `vm-run`). Every option is also configurable under `[target.vm]` in `flick.toml` (`exe = true`, `tier = "engine"`, `native = false`, `capabilities = "pure"`, `allow-capability = ["env"]`, `deny-capability = ["net"]`, `fuel = "100000"`, `heap-bytes = "16777216"`, `wall-time = "5s"`, `max-stack-depth = "256"`).
- **Building (`build`)**: compiles a project or standalone `.fl` file into `.fvm` VM images in `out-dir` (`flick build --target vm`, supporting `--profile debug` and `--profile release`), or with `--exe` packs each application entry into a self-contained native executable `flick-<entry>` (`flick-<entry>.exe` on Windows) by appending the serialized sandbox policy, `.fvm` image, and 136-byte `FLKQ` Quickbin trailer onto the verified `flick-vm` binary. The `FLKM` image contains closed module interfaces, memory IR, compiler and IR hashes and the digest of the code.
- **Standalone runtime (`flick-vm`)**: release archives install `flick-vm` beside `flick` without compiler, parser, checker, or backend components (`http`, `graphics`, `window`, `ffi`, and `native-regions` Cargo features are selected when building `flick-vm`). `flick-vm run [--vm-tier <tier>] [--native <on|off>] [--entry <Module>] <app.fvm> [-- <args>…]` executes an `.fvm` image with the same `Platform.args ()`, environment, live stdio streaming, and exit codes as `flick run --target vm`, refusing mismatched compiler or memory-IR hashes with both 64-hex digests on stderr. Invoking a Quickbin executable produced by `flick build --target vm --exe` runs the appended image directly (forwarding `argv[1..]` to `Platform.args ()`) and enforces the capability set and resource limits embedded at build time.
- **Running (`run`)**: executes a project entry (`flick run --target vm`), a standalone source file (`flick run --target vm path/to/file.fl`), or a built VM image (`flick run --target vm path/to/main.fvm`) in process on the Engine, the register bytecode VM (default), with Cranelift-compiled native code (default on native builds with `native-regions`) or interpreted only (`--native off`), or on Reference, the executable specification and oracle (`--vm-tier reference`), supporting `--profile debug` and `--profile release`. With native code the Engine compiles eligible 32-bit integer `while` loops (with period unrolling for literal divisors `2..=8` and exact `numeric-policy` semantics) and eligible pure regions into `wasmparser`-validated standalone core WebAssembly importing only from `"flick_vm"`, compiled once per prepared program through `wasmtime` + Cranelift with zero `unsafe`, native locals, direct calls, a typed closure table, curried application devirtualization, direct closed-record slot loads, 1-word nominal wrappers, and objects read and made in the VM heap itself; any guard failure, trap, alias, active scheduler state, or fuel boundary bails out cleanly without leaking objects and replays on the interpreted Engine with the original unmodified inputs. The Engine applies six guarded preparation-time bytecode optimizations (closed dictionary pooling with interned labels, closure capture/dictionary specialization, short pure application splicing and tail forwarding, owned projection elision and cell retagging, scalar integer `OpClass::Tail` register handlers, and fused `try` calls with per-installation pure `Unit` tail-arm memoization, each falling back cleanly to base bytecode on guard miss) and executes synchronous code, standard-library intrinsics (schemas, codecs, JSON, `DateTime`, `Duration`, `TimeZone`, `Decimal`, `BigInt`, `Arbitrary`, `Host.Process.spawn`, native `Http.Server` / `Http.Router`, and `Cli` commands, argument parsing, help, and Bash/Zsh/Fish/PowerShell completions) via the shared VM stdlib, deep one-shot algebraic effect handlers (`tail`, `abort`, `control`), typed `try` recovery, sequences and generators, tasks, cooperative single-threaded fibers and structured concurrency (`spawn`, `Deferred`, `FiberGroup`, `race_first`, `race_success`, `timeout`, `par_map`, `par_zip`, `all`, `TestClock`), dynamic layers and contexts (`Host.live` rooted execution), arenas, and full C0–C6 scope closing; any reachable operation outside that subset (such as `ForeignCall`) fails with `FLICK-P012` naming the operation and its source span (no silent fallback to Reference).
- **Testing (`test`)**: executes project test suites (pure, effectful, virtual-clock, and seeded 100-draw property tests) in process on the Engine by default, with native code on native builds (`flick test --target vm`, `--native off` for interpreted bytecode only, or `--vm-tier reference` for the Reference oracle), verifying zero leaked heap slots and zero leaked host handles after every suite and supporting `--filter`, `--list`, `--forbid-only`, `--timeout`, `--seed`, `--reporter human|json`, and `--profile`.
- **Interactive REPL (`repl`)**: runs persistent REPL sessions in process (`flick repl`), automatically discovering and loading the current Flick project (or `--project <path>`) and its dependencies for the VM target with exported names available through open imports (and starting an empty std session outside a project), supporting `:load <file>` to check and load `.fl` files or replay stashed transcripts, `:module <M>` (or `-`/`Repl` to reset) to focus a loaded module's non-exported names read-only for privacy checks with a `flick[M]> ` prompt marker, `:reload`/`:reload!` to incrementally re-check only changed modules via `ModuleCache` and hot-swap type-compatible definitions into the live `VmSession` through `#990` (so pre-existing closures calling reloaded functions immediately observe the new body, while incompatible type/shape changes report the affected definitions and dependent `<repl:N>` phrases and keep previous definitions active until a confirmed full reload replays accepted declarations, handlers, layers, and `let!` values under `#1016`'s replay-effects policy), `--watch` to automatically hot-swap edited project/`.fl` files on save and print concise one-line summaries via `ExternalPrinter` without breaking the active input line (keeping the last working version on compile errors and reporting each broken state once per change), live in-place hot-swapping from the REPL via `:redef <decl>` (updating existing closures and running `:bg` tasks on their next call when `σ_new ≤ σ_old` via `check_scheme_subsumes`, refusing incompatible type changes cleanly with old/new types and all dependent `<repl:N>` phrases/project modules, while plain `let` redefinitions default to shadowing), toggleable `:set redef-mode <shadow|hotswap>` (aliased as `:set redef <off|on>`, displaying a `flick[redef]> ` prompt marker when active), and atomic typed state migrations over live `Ref`/value cells via `:redef type ... with <Old -> New>` and `:migrate <cell> <fn>` (enforcing pure `Old -> New` via `check_migration_scheme`, converting each live cell once, and rolling back atomically on any failure), `Host.live` ambient services, auto-awaiting `Eff` tasks, REPL-only `let! <pattern> = <expr>` effectful bindings, `SIGINT` interruption with LIFO scope finalization, `<repl:N>` input-mapped diagnostics with cross-phrase definition labels (honoring TTY, `--color`, and `NO_COLOR`, collapsing repeated identical notes without truncation), expression-position typed holes (`_`) reporting `found hole : T` with ranked in-scope fits (locals, earlier phrases, open imports) without evaluating, `:fix`/`:fix!` safe-fix diff preview and resubmission (never auto-applying unsafe fixes), panic recovery on a dedicated session worker (reporting the phrase, panic message, and `RUST_BACKTRACE=1` hint while restarting and restoring previously accepted declarations), bounded value printing (`:set print-depth <N>`, `:set print-width <N|auto>` with live terminal resize reflow, and a 64 KiB value byte cap), bounded phrase stdout capped at 10,000 lines with temp-file spilling inspected via `:output` (cleaned on exit), per-phrase `:set timeout <dur|off>` (default off interactively, `60s` for `--eval`) that interrupts the VM and runs `Scope` finalizers once, interactive TTY line editing via `reedline` (semantic-token highlighting with lexical fallback and distinct `:` command styling, live-session `Tab` / `Shift-Tab` IDE completion menu showing each candidate's kind badge, formatted signature, and first doc-comment line for earlier phrases, `let!` bindings, open imports, project modules, `Module.` paths, record fields, constructors, service operations, locals, `:` commands and arguments such as `:set`, `:backend`, `:browse`, `:doc`, `:i`, `:k`, `:t`, and project-relative `.fl` file paths after `:load` — reusing checked session interfaces without re-checking earlier phrases and returning stale/pending results rather than blocking typing, syntax-driven multi-line editing where Enter continues with auto-indent, a blank continuation line submits, and Alt-Enter forces submission, per-line Home/End and buffer-first Up/Down navigation, deduplicated per-project history with `Ctrl-R` search, inline hints, and corrupt-file quarantine, live-switchable persistent `:set editmode <emacs|vi>` modes, and `:paste` raw block input terminated by `Ctrl-D`/EOF or `:end`), non-interactive repeatable `--eval <phrase>` and piped stdin reading using the same multi-line validator with zero ANSI escape codes (stopping with exit code `1` on error, or continuing through remaining phrases with `--keep-going` while still exiting `1`), non-evaluating inspection commands (`:t <expr>`, `:k <type>`, `:i <name>`, `:browse [Module]`, `:doc <name>`, `:search [--all] <type|name>` — type-directed search across std, project modules, dependencies, and earlier phrases with variable instantiation, argument permutation, constraint/effect-row/capture subsumption, fuzzy name fallback, and per-interface-hash caching), code-view commands (`:js`, `:go`, `:ir [--opt]`, and `:bc`, each accepting `--all`, `--debug`, and `--release` — printing only the phrase's generated code with session/runtime preludes folded behind `… N lines of session code`, marking fused instructions and native-region candidates in `:bc`, reporting clean target diagnostics such as `FLICK-P012` on unsupported phrases, and syntax-highlighting output only on a TTY), and session commands `:handle <expr>`, `:provide <expr>`, `:bg <expr>`, `:jobs`, `:kill <n>`, `:time [--runs <n>] <expr>` (zero-cost-when-off Engine dispatch, frame, and native-region entry counts plus wall time and median/IQR), `:alloc [--check-leaks] <expr>` (exact Reference allocations, frees, FBIP reuse, RC inc/dec, peak live objects, and leak checks), `:profile [--interval <n>] [--folded <file>] <expr>` (deterministic fixed-interval VM frame stack profiler with `<repl:N>:line` / stdlib source locations and flamegraph folded stacks), `:save <file.fl> [Module]`, `:stash <file>`, `:edit [n]`, `:image save|load <file.fvm>` (persisting live VM heap, bytecode, and closed interfaces without re-running `let!` effects, marking host resources lost on load, and verifying compiler/IR hashes), and `:quit`/`:q`.
- **Sandboxing and verification**: VM sessions and `.fvm` image loading support explicit host capability sets (`fs`, `net`, `process`, `env`, `clock`, `random`, `ffi`, `plugins`, `graphics`, `window`, `input`; pure computation and console output are always allowed) and host resource limits (`fuel`, `heap_bytes`, `wall_time_ms`, `max_stack_depth`) that unwind cleanly with LIFO scope finalizers and zero leaks while leaving the session intact. Untrusted `.fvm` images and Engine bytecode pass structural verification before loading or execution (container compiler/IR hashes are compatibility checks only, not a security boundary).
- **Hot swap and migrations**: live `VmSession` instances support safe-point hot swaps (`swap_definitions`, `swap_with_migration`) and atomic typed state-cell migrations (`declare_state_cell`, `migrate_state_cells`) matching `flick-model::hotswap` and `formal/Formal/HotSwap.lean`. Replacement schemes must subsume the previous scheme (`flick_core::types::hot_swap::check_scheme_subsumes`: generalization and effect narrowing are accepted; narrowing schemes, widening effect rows, or narrowing contravariant capture/region qualifiers are refused atomically with the full list of transitively dependent bindings). Replacement bytecode passes structural verification before commit, active frames, running handlers, parked fibers, and pre-swap closures keep their captured code while subsequent global reads enter the swapped code, cached fused Engine bytecode, dictionary pools, newly introduced helper globals, and per-task handler caches are invalidated or extended monotonically alongside pluggable `RegionInvalidator` hooks including `NativeRegionCache` (evicting compiled native pure regions whenever any transitively referenced binding changes, rolls back, or unloads), and pure `Old -> New` migrations over declared `Ref` or value state cells enforce transitive purity and duplicate-cell rejection, committing atomically with two-version `Ref` preservation or rolling back on any failure, disallowed side effect, or fuel exhaustion with zero heap leaks.
- **REPL attach (`--attach`)**: disabled by default across all profiles (no release default opens a socket). Passing `--attach [addr]` to `flick run --target vm` (or binding `flick_vm::attach::AttachServer` with `VmSession::run_main_with_attach`) opens a single-session `Content-Length` framed `flick-attach/0.1` listener — an owner-only `0600` Unix domain socket verifying peer UID by default, or an explicit `tcp://host:port` endpoint authenticated with a startup-generated 256-bit token written to an owner-only `0600` file (`--attach-token-file <path>`). `flick repl --attach [addr]` compiles phrases locally against the interfaces reported by the process, verifies bytecode, and runs evaluations at VM safe points under sandbox capabilities and bounded fuel limits (`Ctrl-C` cancels only the attach task, never the process; `:redef` and `:migrate` hot-swap live definitions and server callbacks in place; [debugger commands](../repl/#stopping-a-running-program) stop the program and let it run on; connections, refusals, and swaps are logged without tokens or runtime values).
- **Current scope**: `flick dev --target vm` and `flick inspect --emit output --target vm` are not supported yet and exit with `FLICK-P012`.
- **Environment checks (`doctor`)**: reports the built-in VM availability and the default tier without checking Node.js or Go.
- **Cargo feature**: enabled by default in `flick` (`vm` feature); builds compiled with `--no-default-features` exclude the VM and report `FLICK-P013` when `--target vm` is selected.
- **Browser REPL (`/repl`)**: runs the same incremental REPL session in the browser using `flick-wasm` (`ReplSession`) and `flick-vm-wasm` (`ReplVmSession`) in a dedicated VM worker with browser sandbox defaults (console, clock, random; `fetch` off by default; `fs`/`env`/`process`/C ABI denied), plus a live `rt` JS worker selectable via `:backend js` sharing the same `value : Type` printer and `#1016` plain-data `let!` transfer policy.
