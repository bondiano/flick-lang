---
title: "REPL reference"
---

`flick repl` runs an interactive Flick session one phrase at a time, preserving
declarations, bindings, and live runtime state between prompts. It runs on the
in-process [Virtual machine](../vm/) (`--target vm`, default) or on any backend exporting the
[`flick:backend/session@0.1.0`](../backends/) contract. For the formal contract
of VM execution tiers, phrase compilation, hot swap, and `.fvm` session images,
see [`docs/formal/sessions.md`](https://github.com/bondiano/flick-lang/blob/main/docs/formal/sessions.md).
For a zero-install browser session, see the interactive [browser REPL](../../repl/) and the
[REPL tour chapter](../../tour/repl/).

## Starting the REPL

```sh
flick repl
flick repl --project path/to/project
flick repl --target js
flick repl --eval '1 + 2' --eval 'it * 10'
printf '1 + 2\nit * 10\n' | flick repl
flick repl --replay bug.flrepl
```

In a terminal, the prompt appears at once and the standard library loads
in the background while you type. After each phrase, the right side of the
prompt shows the backend and how long the phrase took.

Inside a project, phrases see the packages its `flick.toml` declares, on every
backend and in `:compare`. Outside a project, they see the language and `std`
with its prelude; a module of another official package, such as `Http.Method`,
is `FLICK-R021` until you start the REPL in a project that declares it.

### Options

| Option | Behavior |
| - | - |
| `--target <name>` | Selects the execution backend (`vm` by default; `js`, `go`, or an external pinned `[build.backend]`). |
| `--vm-tier <tier>` | Selects the VM execution tier for `--target vm` (`reference`, the REPL's default and only tier; `engine` fails with `FLICK-P012`, and `0` or `tier0` fails with `FLICK-P058` naming `reference`). |
| `--eval <phrase>`, `--eval -` | Evaluates a phrase or reads a buffer from stdin. Repeatable. Local evaluation defaults to 60 seconds per phrase. |
| `--keep-going` | Continues evaluating remaining `--eval` or piped phrases after an error instead of stopping on the first failure; still exits with code `1` when any phrase failed. |
| `--project <path>`, `-p <name>` | Runs in the named project directory (or nearest enclosing `flick.toml` by default) or workspace member; automatically loads project modules on the VM target and scopes history per canonical project root. |
| `--watch` | Watches project and `:load`ed `.fl` files and hot-swaps compatible edits on save without disturbing the active prompt, printing each accepted project revision (`rev N`) and ignoring unchanged saves. With `--listen`, saved project files reload the shared session and editors follow its watches through `watch/changed`. |
| `--replay <file>` | Runs a [transcript](#replaying-transcripts) in a fresh temporary project and checks its expectations; exits `1` naming the first step that misses one. |
| `--store <dir>` | With `--target vm`, the store that `:pin` and a pinned `:reload` build into. In a replay it replaces the transcript's `-- store:` line ([pinned code](#replaying-pinned-code)). |
| `--capabilities all\|pure\|untrusted` | With `--target vm`, what phrases and pinned code may use (`all` by default). In a replay it replaces the transcript's `-- capabilities:` line. |
| `--listen [stdio\|<path>\|tcp]` | Serves one shared project session over the versioned `flick-repl/0.1` Content-Length JSON-RPC protocol (`0600` Unix socket in the project cache directory by default, localhost TCP with a bearer token on Windows or `--listen tcp`, or `--listen stdio` for editor-spawned servers). |
| `--connect [<path>\|tcp]` | Connects to the shared project session. In a terminal it opens the same editor as `flick repl`. With piped input it reads lines and prints results and server notifications. During evaluation `Ctrl-C` sends `interrupt`. |
| `--start` | With `--connect`, starts a background project `flick repl --listen` server automatically when none is listening. |
| `--file <path> --line <n>` | With `--connect`, extracts the top-level declaration or bare expression covering 1-based line `<n>` of `<path>` and evaluates it with its original file span. |
| `--eval-file <path>` | Reads a file on the client and evaluates its top-level declarations and expressions in order. |
| `--type <expr>`, `--doc <name>`, `--complete <input>` | Checks an expression's type without running it, looks up documentation, or completes the end of the given text. |
| `--search <query>`, `--deps <name>`, `--impact <name>` | Searches by type or name, lists direct dependencies, or traces the impact of an edit. |
| `--test-affected` | Runs `:test --affected` against the accepted project revision. |
| `--format human\|json` | Selects the output format of a one-shot command. |
| `--timeout <duration>` | Limits execution of each phrase for this invocation, e.g. `500ms`, `5s`, or `2m`. |
| `--interrupt`, `--restart`, `--status` | One-shot `--connect` control flags sending `interrupt`, `restart`, or `describe` RPCs. |
| `--attach [<addr>]` | Connects to a running VM process started with `flick run --target vm --attach` (owner-only Unix socket by default, `<socket-path>`, or `tcp://host:port`). |
| `--attach-token-file <path>` | Reads the owner-only authentication token file when connecting to a TCP `--attach` endpoint. |
| `--color auto\|always\|never`, `--diagnostics human\|json` | Controls ANSI styling and diagnostic formatting (see [Command line](../cli/)). |

When stdin is not a TTY or `--eval` is passed, `flick repl` runs
non-interactively: it emits no prompts and zero ANSI escapes (unless
`--color always` is explicitly passed), prints results and diagnostics cleanly
for scripts, and exits `1` if any phrase fails.

## Automation

Each invocation starts fresh unless you pass `--connect`. To share definitions
between invocations, start `flick repl --listen` in one terminal and run these
commands in another terminal in the same project.

```sh
flick repl --connect --eval 'let double x = x * 2'
flick repl --connect --type 'double' --format json
flick repl --connect --complete 'List.ma' --format json
flick repl --connect --eval 'double 21' --timeout 5s --format json
printf 'let n = 21\nn * 2\n' | flick repl --eval - --format json
```

With `--format json` stdout contains one object with `status` (`ok`, `error`,
`interrupted`, or `timeout`), `ok`, `stdout`, `stderr`, and `diagnostics`.
For an expression, `value` and `type` hold the printed value and type, such as
`"42"` and `"Int"`. For a file, stdin, or multiple phrases, read `results`.
Completions are in `items`, documentation in `sections`, and search results in
`hits` with a `totalMatches` count. Read the text of a dependency or impact
report from `output`. For `--test-affected`, `report` contains the test runner's
JSON report or `null` if no report was produced. The separate `--diagnostics json`
option controls the format of diagnostics on stderr with human output.

Evaluation stops on the first failure. Accepted definitions remain in the
session. Use `--keep-going` to continue after an error. Each timeout starts
when the phrase begins execution and leaves other clients' settings alone.
If an older server cannot enforce a requested timeout or stop a buffer on
error, the client asks you to restart the server before running any code.
Exit codes are `0` for success, `1` for program errors or interruption,
`2` for invalid arguments, `3` for an unavailable server, and `124` for timeout.

## Phrases, declarations, and `let!`

Each submitted phrase is compiled incrementally as its own virtual module
(`<repl:N>`) against all previously accepted phrases:

- **Expressions** evaluate and print as `value : Type`, binding the result to
  `it` for subsequent phrases.
- **Declarations** (`let`, `type`, `type alias`, `class`, `instance`, `import`,
  `service`, `type error`) enter session scope without producing a printed
  value. Re-declaring a name shadows the previous binding in later phrases while
  existing closures keep referencing the earlier definition.
- **Modules** a phrase declares stay in scope under their own names: an inline
  module (`module Greeting exposing (greet) =` with its members indented below),
  a functor application (`module Wrapped = Make(Std.Base)`), a module alias
  (`module L = List`) and a parameterized module
  (`module Make(K : Identity) : Wrapper =`). Non-exposed members of an inline
  module remain private to it, and declaring the same name again replaces the
  module in later phrases.
- **Typed holes (`_`)** report `FLICK-T024` with the inferred hole type and
  type-directed candidate fits in scope. This applies even to a direct
  argument. Given `let tag l x r = l ++ x ++ r`, the phrase
  `"4A" |> tag "[" _ "]"` asks for a `String`. In a
  [source file](../syntax/#expressions) it fills the missing argument.
  To compute the same value in the REPL, write `tag "[" "4A" "]"`.
- **Errors and `:fix` / `:fix!`**: diagnostics map directly to `<repl:N>` line
  and column spans without leaking internal wrapper code. When a failed phrase
  carries safe fixes, `:fix` previews them and prompts for confirmation, while
  `:fix!` applies and re-evaluates immediately.

```text
flick> 1 + 2
3 : Int
flick> it * 10
30 : Int
flick> let double x = x * 2
flick> double it
60 : Int
```

### REPL-only `let!`

In a REPL phrase, `let! <pattern> = <expr>` executes the effects of `<expr>`,
auto-awaits an `Eff` task if needed, and binds the resulting pure value into
the session so later phrases can read it without re-running the effect:

```text
flick> import Host
flick> let! t = Host.Clock.current_time_millis ()
flick> t > 0.0
true : Bool
```

`let!` is valid only in REPL phrases. Writing `let!` inside a `.fl` source file
is rejected with [`FLICK-S019`](../errors/flick-s019/):

```flick fail FLICK-S019
module App.ReplOnly exposing (x)

let! x = 1 + 2
```

## Effects, handlers, and background jobs

Expressions and `let!` right-hand sides run with live host services
(`Host.live`: console, clock, random, filesystem, and process services allowed
by the active backend) and automatically run and await `Eff` tasks:

- **`:handle <expr>`** installs a session-wide effect handler
  (`(Unit ->{E | r; e} a) ->{r; e} a` or `Eff {E | r} e a -> ...`, or leading
  `|` handler arms) that remains active for subsequent phrases.
- **`:provide <expr>`** installs a session-wide `Layer` providing services to
  subsequent phrases.
- **Interruption (`Ctrl-C` / `SIGINT`)**: pressing `Ctrl-C` while a phrase is
  running cancels evaluation, unwinds open scopes, and runs resource finalizers
  in LIFO order while preserving earlier session bindings. At an empty prompt,
  pressing `Ctrl-C` twice (or `Ctrl-D` / `:quit`) exits the REPL.
- **Background jobs**: `:bg <task>` starts an `Eff` task in the background
  without binding `it`, `:jobs` lists running and completed jobs, and
  `:kill <id>` stops a background job with scope finalization.

## Printing, limits, and timeouts

Expression results print structurally as `value : Type` with width-aware
pretty-printing:

- **Default structural representation**: primitives, escaped strings, lists,
  tuples, records, algebraic constructors, `ref <inner>`, `<function>`,
  `<task>`, and `<TypeName>` for opaque/foreign values. Reference cycles are
  detected and marked without diverging.
- **Explicit `Show` override**: if a type has an explicit (non-derived) `Show`
  instance in scope, the REPL prints the value using that `Show` instance while
  still appending `: Type`:

```text
flick> type User = User String
flick> instance Show User =
..   let show (User n) = "User(" ++ n ++ ")"
flick> User "Ada"
User(Ada) : User
```

- **Structural and byte caps**: extraction defaults to depth `16`
  (`:set print-depth <N>`), up to `100` list elements, and up to `64` record
  fields, with a `64 KiB` maximum formatted value size before truncating cleanly
  with an ellipsis. Layout width defaults to `auto` (live terminal width or
  `$COLUMNS`, fallback `80`) and can be pinned with `:set print-width <N|auto>`.
- **Stdout spilling (`:output`)**: if a single phrase writes more than `10,000`
  lines to stdout, inline display truncates after `10,000` lines and spills the
  full output to a temporary file deleted on exit. Run `:output` to stream the
  full buffered stdout from the last truncated phrase.
- **Per-phrase timeout (`:set timeout`)**: interactive sessions have no default
  timeout (`off`). Local `--eval` defaults to `60s` (`1m`). Set a limit such as
  `:set timeout 500ms`, `:set timeout 10s`, `:set timeout 2m`, or disable it
  with `:set timeout off`.

## Interactive editing

On a TTY, `flick repl` uses a `reedline`-based line editor with semantic token
highlighting, `flick-syntax` multi-line validation, inline history hints, and
per-project deduplicated JSON Lines history (up to `10,000` entries under
`$FLICK_DATA_DIR/repl/` or `$XDG_DATA_HOME/flick/repl/`).

| Key / command | Action |
| - | - |
| `Enter` | Runs a complete single line or continues a multiline phrase with auto-indentation (`.. `). Press Enter on a blank continuation line to submit. |
| `Alt+Enter` | Forces submission regardless of multi-line validation. |
| `Shift+Enter` | Inserts a raw newline. |
| `Up` / `Down` | Navigates lines inside a multi-line buffer first, then moves through history. |
| `Ctrl-R` | Starts incremental reverse history search. |
| `Home` / `End` | Moves to the start or end of the current line. |
| `Tab` / `Shift+Tab` in leading whitespace | Indents or outdents by two spaces. An open completion menu takes precedence. |
| `Alt+Q` | Reindents the whole phrase, for instance after pasting. |
| `Alt+E` | From an empty prompt, restores the last phrase with a diagnostic at the error position. A color terminal underlines the range until the text changes. |
| `Tab` / `Shift+Tab` | Opens and cycles the live-session IDE completion menu (showing kind badge, signature, and first doc line for earlier phrases, `let!` bindings, open imports, project modules, `Module.` paths, record fields, constructors, service operations, `:` commands, and project-relative `.fl` paths after `:load`). |
| `:set editmode <emacs\|vi>` | Switches live between Emacs (`flick> `) and Vi (`flick[I]> `, `flick[N]> `, `flick[V]> `) modes and persists the choice in `$FLICK_CONFIG_DIR/repl.json` (or `$XDG_CONFIG_HOME/flick/repl.json`). |
| `:paste` | Enters raw paste mode; reads verbatim lines until `Ctrl-D` or a line containing `:end` (`Ctrl-C` cancels) and evaluates the block as one phrase. |

Moving the cursor to a bracket highlights its partner. Typing `else`,
`|`, or `}` at the start of a line removes excess indentation. After a
short pause the signature appears below a call with the current parameter
marked. The browser REPL marks the current parameter too.

The `--connect` terminal asks the server for completions and signatures, so
definitions from other clients are visible. Edit mode, history, `:paste`,
`:edit`, and `:set timeout` are handled on the client. The full-screen
debugger, VM image operations, `:fix`, `:output`, `:save` and `:stash` require
a local session. The connected client supports the `editmode` and `timeout`
options of `:set`.

A signature or a `///` comment can start an input block. Paste code directly
in a terminal with bracketed paste support to keep its line breaks and indentation.

```text
flick> /// The product of the integers from 1 through n.
.. fac : Int -> Int
.. let fac = fun
..   | 0 -> 1
..   | n -> n * fac (n - 1)
..
flick> fac 5
120 : Int
flick> :doc fac
```

`:?` (also `:help` or `:h`) opens the command and keyboard guide. Use the
arrow keys or Space to browse, `/` to search, `n` / `N` to repeat the search,
and `q` or Esc to return to the prompt. Non-interactive help prints plain text.

## Inspection, search, and code views

```text
flick> :t List.map
(a ->{b; c} d)^e -> List a ->{b; c} List d
flick> :k Option
Type -> Type
flick> :search (a -> b) -> List a -> List b
List.map : (a ->{b; c} d)^e -> List a ->{b; c} List d
```

- **Type and symbol inspection**:
  - `:t <expr>` (alias `:type`): prints the inferred type without evaluating.
  - `:k <type>` (alias `:kind`): prints the kind of a type expression.
  - `:i <name>` (alias `:info`): shows a symbol's definition, source location,
    and instances in scope.
  - `:browse [Mod]` (alias `:b`): lists exports of a module or the current
    session.
  - `:ls [prefix|Module]` lists visible definitions with signatures and
    known namespaces. For example, `:ls List` shows the exports of `List`.
  - `:doc <name>` shows the signature and any `///` comments attached to the
    symbol or module.
  - `:search [--all] <query>`: searches functions across the standard library
    and session by type signature (with instantiation, argument permutation, and
    constraint/effect subsumption) or by fuzzy name fallback.
- **Dependencies of a value**, read from the accepted revision of the project
  and the committed phrases. Asking runs nothing and leaves the files, the VM,
  `it` and the history as they were.
  - `:deps <name>`: the definitions the value uses directly.
  - `:dependents <name>`: the definitions and phrases that use it directly.
  - `:impact <name>`: every definition and numbered phrase an edit of the
    value reaches transitively, each with a shortest path back to it.

  A name resolves as a phrase would see it: the newest session binding, then
  the focused module, then the one loaded module that exposes it. A name that
  several modules expose is refused with its qualified choices. A local or a
  shadowed declaration of the same spelling is never a use; an instance the
  checker chose is one. A definition made by a phrase stands for the whole
  phrase. What cannot be attributed is printed as `unknown:` with its scope:
  evidence a caller passes for class constraints, calls of a class method,
  modules attached without source and users inside packages that are not
  loaded. `:dependents` and `:impact` end with `searched:`, the modules and
  phrases they looked in, so an answer with no users means none there.

  ```text
  flick> :dependents App.Calc.price
  App.Calc.price is used directly by:
    App.Cart.quote  src/App/Cart.fl:6
  searched: 2 project modules, 1 package module and 3 committed phrases
  flick> :impact App.Calc.price
  An edit of App.Calc.price reaches 1 definition and 3 session phrases:
    App.Cart.quote ← App.Calc.price
    <repl:1> ← App.Cart.quote ← App.Calc.price
    <repl:2> ← App.Cart.quote ← App.Calc.price
    <repl:3> ← total <repl:2> ← App.Cart.quote ← App.Calc.price
  searched: 2 project modules, 1 package module and 3 committed phrases
  ```
- **Code views**:
  - `:js`, `:go` (`[--all] [--debug|--release]`): shows the code emitted
    by that backend for a phrase, folding session boilerplate by default.
  - `:ir [--opt] [--all] <phrase>`: shows lowered portable IR (or optimized IR
    with `--opt`).
  - `:bc [--all] [--debug|--release] <phrase>` (alias `:bytecode`) opens the
    Engine bytecode inspector. It shows the phrase signature, functions,
    instructions, and references. Piped input and `--eval` print the
    disassembly directly.
- **Cross-backend comparison (`:compare`)**:
  - `:compare [--backends <names>] [--pure] <expr>` compiles session
    declarations across selected or available `vm`, `live`, and `replay`
    backends, passes plain-data `let!` bindings as literals without re-running
    earlier effects, refuses non-data `let!` dependencies (naming binding, type,
    and phrase), prints an aligned table with separate replay build timing and
    difference highlighting (honoring Float SameValueZero and exact integer
    equality), refuses effectful expressions under `--pure`, and exits non-zero
    in `--eval` mode when backends disagree.

## Terminal inspector and debugger

`:tui` opens tabs for session phrases, visible symbols, bytecode, and jobs.
`Tab` or a click on a tab switches them, and the mouse wheel scrolls.
In the Bytecode tab, press Enter to open the last `:bc` report or inspect the
latest session phrase. The bytecode inspector works the same way from either
entry point.

- Click **Show all** or **Phrase only** to change the scope. Click a function
  to open its instructions and an underlined operand to follow a reference.
  The mouse wheel scrolls the pane under the pointer. In a narrow terminal,
  click **Tab functions** in the footer to open the function list.
- `Tab` switches between the function list and the instructions. Use the
  arrows to move and Enter to follow a reference. A reference into folded
  session code opens All automatically. Backspace returns to the previous
  location.
- `a` switches between Phrase and All, `r` rebuilds with the other optimization
  profile, and `t` switches between the inspector and raw disassembly.
- `p` opens the image pools, `m` opens metrics, and `/` searches functions.
  `e` returns the `:bc` command to the REPL editor so you can change and
  submit it. `q` or Esc returns to the previous screen. The tabs in the top
  line switch views on a click.
- In a terminal at least 120 columns wide, a third pane details the selected
  instruction: what its family does, its operands, where Enter goes, and its
  frame.
- With color, interactive views open and switch tabs without screen-wide
  transitions; targeted highlights mark followed references (`Enter` /
  `Backspace`), function search hits (`/` / `n`), reference cycling (`[` / `]`),
  profile/scope toggles (`r` / `a`), and notices, and pager search matches.
  Long interactive evaluations and commands also show a delayed elapsed-time
  spinner on `stderr`. `--color never` and `NO_COLOR` turn all of these off.

`:debug <expr>` or `:tui <expr>` starts a paused VM evaluation with bytecode, stack frames,
and registers. The debugger can read live session bindings. Its result
appears in the inspector and leaves the REPL's `it` binding untouched.
Debugging expressions requires the VM backend. Awaiting `Eff` tasks stays
in the main REPL.

Use `Tab` / `Shift+Tab` or a click on a pane or its tab to switch panes, and
the arrows or Page Up / Page Down to navigate. In the debugger, `s` or Space
steps one instruction and `c` runs or pauses. `q`, Esc, or Ctrl+C returns to
the prompt. The header shows whether the evaluation is paused, running,
finished, or failed, and the line under it why it stopped, such as
`breakpoint 1`, and what a finished step out returned.

Each stack frame names the global its function belongs to, such as
`Repl.P1.fact`. The Registers pane starts with the values of the selected
frame under their source names and types, such as `n = 3 : Int`. With color,
each step highlights the stopped instruction and mutated locals/registers,
`Running` pulses while active, breakpoint/error/return stops flash, and
completion flashes the Output border and status badge while keeping the result
readable immediately.

## Breakpoints and stepping

On the VM backend, a breakpoint stops a phrase where it is set, and the REPL
reads input in the paused frame. The prompt shows where the phrase stopped,
`flick[Repl.P1.fact:1]> `.

```text
flick> let fact n = if n <= 1 then 1 else n * fact (n - 1)
flick> :break fact
breakpoint 1 at Repl.P1.fact
flick> fact 3
stopped at breakpoint 1 in Repl.P1.fact (<repl:1>:1)
  n = 3 : Int
flick[Repl.P1.fact:1]> :continue
stopped at breakpoint 1 in Repl.P1.fact (<repl:1>:1)
  n = 2 : Int
flick[Repl.P1.fact:1]> n * 10
20 : Int
```

- `:break Module.fn` (or a function in scope, `:break fact`) stops on entry
  to the function. `:break file.fl:42` stops before the first instruction of
  line 42 of a loaded file, or of the nearest later line with code.
  `:break op Effect.op` stops before a `perform` of the operation, and
  `:break error` on a raised typed error or defect, before any `Scope`
  finalizer runs for it.
- `:breaks` lists the breakpoints and `:delete N` removes one.
- `:step` stops at the next line, in this function or one it calls. `:next`
  stops at the next line of this function or a caller and steps over calls;
  over a `perform`, it stops in the handler arm. `:finish` runs until the
  function returns and prints what it returned with its type. `:continue`
  runs to the next stop or the end.
- `:next` and `:finish` stay in the fiber where they began. When it ends, they
  stop at the next line that runs in another.
- `:stack` lists the frames, and `:stack --handlers` adds the operations each
  frame's handler handles. `:frame N` selects a frame and `:locals` prints its
  values with their types.
- A phrase at a stop sees the selected frame's values. They are read-only: it
  gets copies.
- `:abort` ends the phrase and runs its `Scope` finalizers once.

While a phrase is paused, it holds the session: commands that change it,
such as `:handle`, `:load`, `:reload`, `:time` or `:image`, answer
`a phrase is paused`, and a phrase at a stop cannot read a value the paused
phrase is still computing, such as its own `it`.

A breakpoint stays across `:reload` while its function, line or machine still
exists, and the REPL names each breakpoint it drops, as well as those that
loading an image, switching the backend or restarting drops. While no breakpoint
is set, phrases run as before. The other backends answer these commands with
`debugging needs :backend vm` and never run past a breakpoint unannounced.

### Steps of a machine

`:break machine Shop.Upload` stops at each step of the
[`machine` block](../machine/) in that module, before a rule decides it and
once more when it is decided:

```text
flick> import Shop.Upload as Upload
flick> :break machine Upload
breakpoint 1 on steps of machine Shop.Upload
flick> Upload.step Upload.initial (Upload.Append { count = 3 })
stopped at breakpoint 1 before a step of Shop.Upload (src/Shop/Upload.fl:20)
  event Append { count = 3 }
  state Writing { bytes = 0 }
flick[Shop.Upload.State$decide:20]> :next
stopped at breakpoint 1 after a step of Shop.Upload (src/Shop/Upload.fl:20)
  event Append { count = 3 }
  state Writing { bytes = 0 }
  accepted Writing { bytes = 3 }
  by the rule at src/Shop/Upload.fl:36
```

- The first stop shows the state and what the machine got: an event, a
  completion, or an internal event it raised itself. Each internal event is a
  step of its own.
- The second shows the decision: `accepted` with the new state, the commands and
  the internal events it raised, or `refused` with the reason. Then comes the
  line of the rule that decided, or of the last one whose condition failed. No
  rule is shown when none was for the input.
- From the first stop `:next` and `:finish` run to the second, and `:step` goes
  into the rules. From the second each goes on in the code that asked for the
  step. On the way `:step` stops in functions that the `Machine` module calls,
  such as the one given to `Machine.map_command`.
- `:break machine Shop.Upload refused` stops only when a step is refused.

A module has at most one block, so its name, or its alias in the session, says
which machine. The REPL refuses a module without the code of a block, and one
whose code has no debug names, as after loading an image. The stops read the
values of the paused frame and run no code: decisions, commands and output stay
the same.

### Stopping a running program

In `flick repl --attach` the same commands stop the attached program instead of
a phrase:

```text
flick> :break machine Shop.Upload
this REPL now controls the program: a stop pauses all of it, and it runs on by itself after 300 s without a command
breakpoint 1 on steps of machine Shop.Upload
flick> :continue
stopped at breakpoint 1 before a step of Shop.Upload (src/Shop/Upload.fl:20)
  event Append { count = 3 }
  state Writing { bytes = 0 }
flick[Shop.Upload.step:20]> :next
```

- The first of these commands takes control of the program. From then on a stop
  pauses all of it: no fiber runs and a server answers no request. The clock
  goes on, so a sleep or a timeout may be over when the program runs again.
- `:continue` lets the program run and waits for the next stop. A stop you have
  not seen yet is shown first, not left. `Ctrl-C` ends the wait, and so does the
  limit of `:set timeout`; the program runs on. `:pause` stops it before the next
  line that it runs, or where it waits.
- A phrase at a stop runs beside the program and does not see the values of the
  paused frame; `:locals` prints them. `:redef` and `:migrate` work as in a
  running program, and a function that you replaced has no lines to show.
- The program runs on without breakpoints when the REPL leaves, when a pause
  gets no command and no phrase for five minutes, and when the program is asked
  to end. Your next command says so, and the one after it takes control again.
- On the default VM tier, Engine, a program under control runs without the
  shortcuts that a debugger cannot stop in. It decides and prints the same, but
  it is slower: fibers that compute for long may take turns in another order,
  and a fuel limit may be reached sooner.
- `:abort` ends only phrases. A program started from an image has no line
  breakpoints.

## Projects, live reload, hot-swap, persistence, and profiling

Running `flick repl` inside a project (or with `--project <path>`) automatically
loads project modules on the VM target, scopes persistent history to that
project's canonical root, and resolves project configuration and target
backends:

- **Project loading and live reload**: `:load <file>` loads a `.fl` module (or
  replays a [`:stash` transcript](#replaying-transcripts));
  `:module <M>` (or `-` to reset) focuses a
  loaded module's non-exported names read-only with a `flick[M]> ` prompt
  marker; `:reload` incrementally re-checks changed files via `ModuleCache` and
  atomically stages both hot-swapped definitions and newly added initializers
  before publishing the next monotonic project revision (`rev 1` on initial
  accepted load, incremented once per accepted `:reload` or `:reload!`).
  Unchanged saves publish no update and keep the current revision; compile
  errors, incompatible signature changes, and failing new initializers roll back
  cleanly so the previously accepted revision, loaded interfaces, and live VM
  bindings remain usable. `:reload!` confirms a full reload and `--watch`
  auto-reloads saved edits.
- **Project tests**: `:test` runs the project's tests on the VM with the
  runner of `flick test --target vm`, and takes its options: `--list`,
  `--filter <text>`, `--seed <n>`, `--timeout <duration>`, `--forbid-only`,
  `--reporter human|json`, `--vm-tier`, `--native on|off`,
  `--no-native-overrides` and test file paths. It tests the accepted revision
  (`tests of rev N`): a test file edited after it runs as accepted until a
  `:reload` accepts the change, and `:test` notes when the files differ from
  it. The tests run in VMs of their own, so a run leaves `it`, the session's
  bindings and its `:bg` jobs as they were; `--list` and `--filter` start no
  other test. `Ctrl-C` interrupts the running test, which the report marks
  `interrupted`; a failed or interrupted run is an error of the phrase.
- **Affected tests**: `:test --affected` runs only the suites that the change
  of the last accepted revision reaches. Each accepted revision records the
  definitions it changed, added or removed, whatever moved in the file
  aside, and the test files it changed. A suite runs when its own file
  changed or when its `tests` reaches a changed definition through the
  values, instances and dictionaries it uses, those of fixture and helper
  modules of the test root included. Before its report, the run names the
  revision it compares with and why each suite runs
  (`App.CalcTest: App.Calc.double changed (App.CalcTest.tests ← App.Calc.double)`),
  and lists the suites not affected; it takes the other options of `:test`,
  its seed, filter and timeouts included. Every suite runs, and the run says
  why, when the change cannot be followed: on the first accepted revision,
  after a full reload, when the types, constructors or foreign code of a
  module changed, when a suite reaches foreign code of the project, and when
  it reaches a module of a path dependency, or of a library the manifest does
  not pin, that only the tests import: the revision pins the library modules
  it loaded, and those the tests read from disk.
- **In-place hot-swap and state migration**: `:redef <decl>` hot-swaps an
  existing definition in place (updating pre-existing closures and live `:bg`
  tasks when the replacement scheme subsumes the old one and has the same class
  constraints; without a signature the old one is kept where it fits); `:set redef-mode
  <shadow|hotswap>` (alias `:set redef <off|on>`) switches default redefinition
  behavior with a `flick[redef]> ` prompt marker; `:redef type ... with <fn>`
  and `:migrate <cell> <fn>` atomically migrate live state cells with a pure
  `Old -> New` function, rolling back cleanly on failure.
- **Recovery and session persistence**: `:restart` and automatic worker/child
  crash or interrupt recovery apply one 3-step policy (replaying declarations,
  restoring plain-data `let!` bindings as literals, and marking non-data `let!`
  bindings lost with `:rerun <n>`); `:save <file.fl> [Module]` exports a checked
  `.fl` module; `:stash <file>` writes the verbatim transcript (including
  commented failures); `:edit [n]` edits a phrase in `$VISUAL`/`$EDITOR`;
  `:image save|load <file.fvm>` persists and restores live VM images.
- **Measurement and profiling**: `:time [--runs <n>] <expr>` measures wall time
  (with median/IQR, VM dispatch/frame counts, or replay build/run split);
  `:alloc [--check-leaks] <expr>` measures exact Reference VM allocations, frees,
  FBIP reuse, RC ops, and peak live objects; `:profile [--interval <n>]
  [--folded <file>] <expr>` samples VM frames with source locations and optional
  flamegraph folded output.
- **Editor protocol (`--listen` / `--connect`) and clients**: serves one shared
  project session over `flick-repl/0.1` Content-Length JSON-RPC (`describe`,
  `eval`, `evalBuffer`, `checkBuffer`, `phraseAt`, `complete`, `signatureHelp`, `typeAt`/`hover`,
  `inspect`, `interrupt`, `restart`, `setBackend`, `history`, `shutdown`,
  and `watch/add`, `watch/list`, `watch/remove` with `watch/changed`
  notifications; `inspect` also answers the kinds `deps`, `dependents` and
  `impact`),
  evaluating both declarations and bare expressions in order with exact file
  spans; `checkBuffer` checks an unsaved project file against the accepted
  revision without running it. `signatureHelp` takes `text` and either a UTF-8
  byte `offset` or an LSP `position` (UTF-16). It returns `null` or an object
  with `label`, `params` (UTF-8 byte ranges `from` and `to` in the label) and
  the zero-based `active` parameter index. Pass `stopOnError: true` to
  `evalBuffer` to stop at the first error. First-party
  clients ship for VS Code (`editors/vscode/`), Zed (`editors/zed/` slash
  command `/flick-repl` and `tasks.json`), and Emacs
  (`editors/emacs/flick-repl.el`); see [Editors — Interactive
  REPL](../editor/#interactive-repl).
- **Process attach (`--attach`)**: connects to a live VM process started with
  `flick run --target vm --attach [addr]` (off by default in all profiles; uses
  an owner-only `0600` Unix socket checking peer UID by default, or an explicit
  `tcp://host:port` with a startup-generated `0600` token file read via
  `--attach-token-file <path>`). The client compiles phrases locally against the
  interfaces reported by the process and sends verified bytecode over
  `Content-Length` framed `flick-attach/0.1` messages (`describe`,
  `listGlobals`, `showValue`, `eval`, `hotSwap`, `saveImage`, `interrupt`, and
  `debug/…` to [stop the program](#stopping-a-running-program)). Evaluations run
  as safe-point tasks under sandbox capabilities and fuel limits (`Ctrl-C`
  cancels only the attach task, never the host process), `:t`, `:browse`, and
  value printing inspect live globals, `:redef` and `:migrate` hot-swap
  definitions and server callbacks without dropping open connections, `:image
  save <file.fvm>` snapshots live code and `Ref` state into a warm image
  (omitting live OS host resources; restart with `flick run --target vm
  <file.fvm>`), and process logs record connections, refusals, and swapped
  symbol names without tokens or values. For a step-by-step walkthrough on a
  live HTTP server, see [Hot-reloading an HTTP server on the
  VM](../../handbook/hot-reload-http/).

### Watching project expressions

`:watch <expr>` pins an expression over project code and prints its value at
the accepted project revision. After every accepted `:reload`, `:reload!` or
`--watch` save, the REPL computes again each watch the change can reach and
prints every watch under the reload summary:

```text
flick> :watch (App.Cart.total, App.Cart.quote 21)
#1 (App.Cart.total, App.Cart.quote 21) = (42, 42) : (Int, Int) (rev 1)
[watch] reloaded App.Calc (rev 2, 1 definition hot-swapped)
#1 (App.Cart.total, App.Cart.quote 21) = (63, 63) : (Int, Int) (rev 2)
flick> (App.Cart.total, App.Cart.quote 21)
(42, 63) : (Int, Int)
```

A watch is computed in a fresh VM from the accepted sources, so it gives
the answer a new process would. Ordinary phrases still see the live session:
above, `App.Cart.total` keeps the value it had when the session initialized it.
A watch leaves the previous phrase, `it`, history, handlers, jobs and
bindings as they were. `:watches` lists the watches with their values and
revisions, and `:unwatch <n>` removes watch `n`.

Each line shows the watch's number, expression, value, type and the revision
that value came from. When a calculation does not give a value, the watch
keeps its last value and says why:

| Line | Meaning |
| - | - |
| `= v : T (rev 2)` | The value at revision 2, the accepted one. |
| `= v : T (rev 3, carried from rev 2)` | Revision 3 changed nothing `v` was computed from, so it was not computed again. |
| `= v : T (rev 1; rev 2 failed)` | Revision 2 raised an error, shown on the next lines; `v` is from revision 1. |
| `= v : T (rev 1; rev 2 interrupted)` | `Ctrl-C` stopped the calculation at revision 2. |
| `= v : T (rev 1; kept: save rejected)` | The save did not check, so revision 1 is still the accepted one. |

`Ctrl-C` during `:watch`, or while `:reload` or `:reload!` recomputes the
watches, cancels the calculation: the watch it stops and the ones after it
keep their values and revisions, and the session, its bindings and jobs stay
as they were. After a `--watch` save the watches are recomputed while the
prompt waits for input, where `Ctrl-C` edits the line instead. A calculation
that runs longer than 10 seconds stops and counts as failed. A calculation
that is superseded or cancelled never replaces a result of a newer revision.

A watch is computed again only when the accepted revision changes something
its value reaches: a definition it uses, directly or through other
definitions of project and package modules, private helpers included, the
class instances chosen for it, and foreign declarations. When the REPL cannot
be sure what a watch reaches, it computes every watch again and says why
under the summary, in a line `every watch recalculated: …`. That happens when:

- a type, constructor, class, effect or service declaration changes;
- a loaded module or a session phrase gains or loses a name, which can change
  what the names of a watch refer to;
- a module is no longer loaded;
- a watch reaches a module attached without its source.

Built-in modules and the implementations of foreign functions do not change
during a session. A watch whose last calculation failed, was interrupted or
was kept always runs again. A module that no other module imports stays
loaded after its file is deleted, until `:reload!`.

To see where the time between a save and its values goes, set
`FLICK_REPL_WATCH_TRACE` to a file: the REPL appends one JSON line per step,
from noticing the save through checking, lowering and each calculation to
printing. [The watch latency study](https://github.com/bondiano/flick-lang/blob/main/vm/bench/watch-latency.md)
describes the lines and measures them.

A watch must be a pure value. Before it runs anything, `:watch` refuses:

- an expression whose type runs or holds effects, such as a task or a call
  to a function that prints, even through another function;
- a value whose type contains an effect row (`->{…}`), such as a record of
  handlers, or a mutable `Ref`, also inside a record or an `Option`;
- a call that reaches a foreign function, the file system, the network or a
  process, which needs a capability;
- a name defined in this session, such as `it`, a `let` binding or a live
  `let!` cell: a watch sees only project code.

A refused expression runs nothing and prints nothing of its own. Watches
belong to the session's VM: `:restart`, crash recovery and `:backend`
drop them, and `:load` does not recompute them.

### Promoting a definition to a module

`:promote <name> <Module>` previews moving a definition from the session into
a project module, as a diff of the module's file on disk. The definition
travels with the session definitions it uses, each the one it used when it was
entered, so a name shadowed later changes nothing. The preview adds the imports
they need, a signature for a definition entered without one, and the name to
the module's `exposing (...)` list. Other session phrases and the rest of the
file stay as they are:

```text
flick> let x = 1
flick> let chosen () = x
flick> let x = 2
flick> :promote chosen App.Lib
promote `chosen` to App.Lib (src/App/Lib.fl) with `x`
--- src/App/Lib.fl
+++ src/App/Lib.fl (promoted)
@@ -1,5 +1,11 @@
-module App.Lib exposing (greeting)
+module App.Lib exposing (greeting, chosen)
 
 // greetings stay as they are
 greeting : String
 let greeting = "hi"
+
+x : Int
+let x = 1
+
+chosen : Unit -> Int
+let chosen () = x
`:promote apply` writes it while the file stays as it is
flick> :promote apply
promoted `chosen` to App.Lib (src/App/Lib.fl); `:reload` loads it
```

Nothing is renamed or replaced. The preview lists what cannot move, and apply
is then disabled:

- a name the module already defines;
- a name two of the moved definitions define, as `x` above would be if
  `chosen` used both of them;
- a live `let!` binding or the value of an expression: promotion never runs
  their effects again;
- a name another module keeps private;
- a file that does not check, or that would bind a name to something other
  than what the session used.

`:promote apply` writes the latest preview. It first compares the file with
the one the preview read, then checks the promoted file in its project again.
A file changed since the preview, a definition entered again, or a failed check
writes nothing and leaves the file byte for byte; preview again with
`:promote <name> <Module>`. The write itself is atomic: a staging file renamed
over the module. Each preview replaces the one pending before it.

## Replaying transcripts

`flick repl --replay <file>` runs a transcript without a terminal and checks
its results, for a bug report or a CI test. It creates a fresh temporary
directory holding exactly the transcript's files, runs the session there on
the selected `--target`, and deletes the directory afterwards. The run shows
no prompts or ANSI escapes and reads no history, `repl.json` or earlier run,
so repeating it gives the same verdict; `--project` does not apply. Results
print on one line, and each step has the 60-second `--eval` timeout.

A transcript is the file `:stash` writes, completed by hand. Its first line
is `-- flick-repl-stash v2`. Each section below runs until the next one:

| Line | Meaning |
| - | - |
| `-- file: <path>` | A file of the temporary project, relative to its root, written before the session starts. Without a `flick.toml` file the session has no project. |
| `-- phrase N`, `-- command:` | A phrase or `:` command, run as the next step. `:stash`, `:save`, `:load`, `:edit`, `:image`, `:help` and `:quit` are skipped. |
| `-- edit: <path>` | Replaces a file as the next step; a `:reload` after it picks the change up. |
| `-- failed:` | A failed entry that `:stash` kept as comments; it is skipped. |
| `-- store: <dir>` | The store that [pinned code](#replaying-pinned-code) loads from, relative to the transcript's directory. |
| `-- code: <group>:<member>` | A reference to pinned code; one line per value, all from one build. |
| `-- capabilities: <preset>` | `all`, `pure` or `untrusted`: what phrases and pinned code may use. |
| `(lines: N)` after a `phrase`, `command` or `failed` header | `:stash` adds it when the entry's own lines could read as sections; the next N lines are then the entry's text. |
| `-- expect value: <v>` | The step printed `<v> : <type>`, or exactly `<v>`, such as the output of `:reload`. |
| `-- expect type: <t>` | The step printed `<value> : <t>`, or exactly `<t>`, such as the output of `:t`. |
| `-- expect diagnostic: <code>` | The step reported the diagnostic `<code>`; `T003` means `FLICK-T003`. |
| `-- expect failure` | The step failed. |

`-- expect` lines follow the phrase or command they check. Values and types
are compared as the printed text, so write them as the REPL prints them. A
step without `-- expect failure` or `-- expect diagnostic` must succeed.
Outside a section, a line must be blank or start with `--`. An unknown
`-- expect` line, a `-- file:` after the first step, a `-- store:`,
`-- code:` or `-- capabilities:` line after it or given twice, or a path that
is absolute or contains `..` makes the transcript invalid.

The run prints each step's output and exits `0` when every step meets its
expectations. At the first step that misses one, it exits `1` and names the
line, the step and the difference. An unreadable or invalid transcript
exits `2`.

A bug report can carry the project and the session in one file. This one
replays the two-module edit from the [project reload](#projects-live-reload-hot-swap-persistence-and-profiling)
rules: `total` keeps the value it was initialized with, while `quote` calls
the edited `price`:

```text
-- flick-repl-stash v2

-- file: flick.toml
schema-version = 1

[project]
kind = "lib"
source-dir = "src"

-- file: src/App/Calc.fl
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 2

-- file: src/App/Cart.fl
module App.Cart exposing (total, quote)

import App.Calc

total : Int
let total = App.Calc.price 21

quote : Int -> Int
let quote x = App.Calc.price x

-- phrase 1
(App.Cart.total, App.Cart.quote 21)
-- expect value: (42, 42)
-- expect type: (Int, Int)

-- edit: src/App/Calc.fl
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 3

-- command:
:reload
-- expect value: reloaded App.Calc (rev 2, 1 definition hot-swapped)

-- phrase 2
(App.Cart.total, App.Cart.quote 21)
-- expect value: (42, 63)

-- phrase 3
App.Cart.quote "21"
-- expect diagnostic: T003
```

Had line 44 expected `(63, 63)`, the run would stop with:

```text
replay failed at bug.flrepl:44, step 4 `(App.Cart.total, App.Cart.quote 21)`: expected value `(63, 63)`, got `(42, 63) : (Int, Int)`
```

`:load <file>` replays a transcript's phrases and commands into the current
session without checking its expectations. It refuses a transcript with
`-- file:` or `-- edit:` sections, which would overwrite the project's files,
and points to `--replay`. `:stash` writes version 2; `:load` and `--replay`
still read version 1 files, whose lines starting with `-- file:`, `-- edit:`
or `-- expect` are ordinary phrase text.

### Replaying pinned code

A transcript of source steps runs whatever the project holds when it
replays. To replay the code a session ran, pin it by hash:
`flick build --target vm --store <dir>` records each value with closed code
that the entry module exports, and prints its reference,
`<group>:<member>` (see [pinned code](../vm/#pinned-code)). The `:pin`
command does the same in a session.

A session keeps three things apart: the project revision (`rev N`, the
sources it accepted), the code references (immutable code in the store),
and the VM instance that runs the code with its own heap and lazy values.
With `-- code:` lines, the replay loads the code those references pin as
the base of the session, before the first step. Phrases call the pinned
code and are checked against its pinned interfaces, not against the
project's sources. A reference never changes, so the transcript gives the
old result after the sources move on.

This transcript was stashed from a session pinned while `price` was
`x * 2`. After `price` changed to `x * 3`, it still replays `(42, 42)`
in a fresh process. Without its three header lines, it replays the sources
and gets `(63, 63)`:

```text
-- flick-repl-stash v2
-- store: ../pins
-- code: 0101050165f83eb715d482fbf515ca05fd4063fe6031006a3e80b6fb1f4f0933bf903f31:0
-- code: 01010501dbeaf5df2e2777d9e2b8cb6304e0961176d6ed870bea0261f21efa8d5c49adfd:0

-- phrase 1
(App.Cart.total, App.Cart.quote 21)
-- expect value: (42, 42)
```

- `-- store:` resolves against the transcript's directory. `--store`
  replaces it, and `--capabilities` replaces `-- capabilities:`.
- Every reference must come from one build, and the store must hold that
  build's VM image for this compiler and the debug profile.
- If the pin does not load, the replay prints `FLICK-P071` and exits `1`
  before the first step. This covers a missing object, another compiler or
  profile, a member past the end of its group, an image that breaks the
  contract its program pins, and a capability the preset denies.
- In a pinned session, `:reload` builds the current sources into the store
  and re-pins them. An `-- edit:` followed by `:reload` therefore replays on
  new code and prints `re-pinned` with the values.
- `:pin <dir>` builds the accepted revision into `<dir>` and runs the session
  on it. `:pin <dir> <ref>…` rebases on existing references without a build,
  and `:pin` alone prints the store and the references. A rebase restarts
  the VM and restores declarations and plain-data `let!` bindings, as
  `:restart` does.
- `:stash` writes the store's absolute path, the references, and any preset
  other than `all` as header lines. `:load` refuses such a transcript and
  points to `--replay`.
- Pinned code runs only on `--target vm`. A `flick` from before pinned
  transcripts (`#1538`) reads these lines as comments and replays the
  sources instead.

## Backends and the browser REPL

Use `:backend` to inspect the active backend or `:backend <name>` to switch
between `vm` and any installed backend implementing
[`flick:backend/session@0.1.0`](../backends/):

| Backend | Mode | Runtime model |
| - | - | - |
| `vm` | in-process (`live`) | Dedicated `flick-vm` worker thread with persistent heap, scope-safe `SIGINT` interruption, and panic recovery. |
| `js` | `live` | Persistent Node.js (`--enable-source-maps`) session running Flick's `rt` runtime (`@flick-lang/runtime/rt/repl_session`). |
| `go` | `replay` | Incremental Go rebuilds using `GOCACHE` and per-phrase generation caching, reporting build and run timings separately. |

### State transfer and `:set replay-effects`

- **Declarations** replay automatically when switching backends or restarting a
  worker.
- **Plain-data `let!` bindings** (primitives, strings, lists, tuples, records,
  and algebraic constructors composed of plain data) transfer across backends
  and into `replay` builds as source literals so earlier effects do not re-run.
- **Non-data `let!` bindings** (closures, `Ref` cells, tasks, and host handles)
  cannot be serialized. On a backend switch they are reported as lost by name;
  on a `replay` backend such as `go`, `:set replay-effects warn` (default)
  prints a notice before re-running them, whereas `:set replay-effects refuse`
  refuses the replay.

### Browser REPL (`/repl`)

The [browser REPL](../../repl/) runs the WebAssembly compiler (`ReplSession`)
against a sandboxed `flick-vm-wasm` worker (with fuel, memory, and wall-time
limits and a browser host without filesystem or C ABI) and can switch to a live
`rt` JavaScript worker with `:backend js` or the toolbar toggle using the same
plain-data `let!` transfer rules. Its phrases see `std` until you add other
official packages in the toolbar's **Packages** picker; a change starts the
session again, and a share link keeps the selection.

The transcript exposes an ARIA `log` region with polite live announcements, and
focus returns to the phrase input after submitting, stopping, or resetting.
`Enter` submits a complete phrase (`Shift-Enter` inserts a newline), `Up`/`Down`
walks history while preserving an unsubmitted draft, `Tab` opens and accepts
completions on non-empty input or moves focus when the prompt is empty, and
`Escape` closes completions, interrupts a running phrase (alongside `Ctrl-C`),
or enables temporary `Tab` focus movement out of a non-empty prompt.

`:bc [--all] [--debug|--release] <phrase>` (alias `:bytecode`) compiles the
phrase without committing it or evaluating effects and opens an interactive
Engine register VM inspector regardless of which execution backend is active.
Each cell shows function frames, slot counts, native-region classifications
(`candidate`, `loop-candidate`, `vm-only`), jump targets, opcode families,
peephole-fusion markers, Perceus reference-counting annotations (`reuse`,
`dup`, `drop`), and collapsible VM image pools (globals, constructor tags,
effect operations, dictionary fields, and loop descriptors), with live toggles
between `Debug` and `Release`, `Phrase` and `All` session functions, and the
structured `Inspector` or CLI `Raw` text. `:doc <name>` renders `///`
documentation comments as formatted Markdown with highlighted code blocks and
clickable type signatures. The browser REPL also supports `:t`/`:type`,
`:k`/`:kind`, `:i`/`:info`, `:browse`/`:b`, `:ls`, `:search [--all]`,
`:ir [--opt] [--all]`, `:alloc [--check-leaks]` (VM backend), `:time [--runs N]`,
`:fix`/`:fix!`, `:handle`, `:provide`, `:watch`/`:watches`/`:unwatch` (see
[below](#source-pane-and-watches)), and `:backend [vm|js]`. On the VM
backend it has the same [breakpoints and stepping](#breakpoints-and-stepping)
commands, except `:break file.fl:42`, as it loads no files. `:break machine`
needs the package `machine` from the picker. Its compiler keeps no types in the
code it lowers, so the browser shows values without their types (`n = 3`) and
checks a phrase at a stop with inferred types.

#### Source pane and watches

**Source** in the toolbar opens a pane holding one module, `Scratch`. **Save**
(or `Mod-S` in the pane) checks it as a whole. A save that checks becomes the
next accepted revision (`rev 1`, `rev 2`, …), and phrases use it after
`import Scratch`. A save that does not check shows its diagnostics and leaves
the accepted revision as it was. After an accepted re-save, later phrases see
the new definitions, and values a phrase already holds keep the code they were
made with.

A re-save that removes a definition committed phrases use, or changes its type,
is refused as the terminal's [hot reload](#projects-live-reload-hot-swap-persistence-and-profiling) refuses it: the pane
shows the report of incompatible definitions and affected phrases, and the
accepted revision and watches stay. **Save anyway** saves it with a full
reload, as `:reload!` does: the session starts again at the next revision, its
declarations, imports, handlers and layers replay against the new module, and
`let!` bindings are lost. The transcript then lists the lost bindings and the
phrases that did not replay, each with its first error.

`:watch <expr>` pins an expression over the accepted module, as
[`:watch`](#watching-project-expressions) does over project code in the
terminal. Every accepted save computes all watches again and the pane lists
them in the terminal's line format:

```text
#1 Scratch.price 21 = 42 : Int (rev 1)
#1 Scratch.price 21 = 42 : Int (rev 1; kept: save rejected)
#1 Scratch.price 21 = 42 : Int (rev 1; kept: an incompatible change waits for Save anyway)
#1 Scratch.price 21 = 63 : Int (rev 2)
```

A watch is computed in a fresh VM without capabilities and gets 10 seconds; it
leaves the session's phrases, bindings and heap as they were. It follows the
terminal's purity rules: an expression that runs effects or uses a name defined
in the session is refused. When a calculation fails, the watch keeps its last
value with the revision it came from, and a calculation that finishes after a
newer one never replaces its result. `:watches` lists the watches, and
`:unwatch <n>` removes watch `n`. `:reset` and a package change start the
session again: the pane keeps its text, but nothing is accepted until the next
save, and the watches are gone.

In a [shared session](#classroom) the watches belong to the host's session. A
guest's **Source** shows the host's watches and accepted revision, read-only,
and has no editor. `:watch`, `:unwatch` and `:watches` typed by a guest run on
the host in turn with the other phrases. The host calculates each watch once
and, after every change, sends each guest the whole list under a growing
sequence number, as the terminal's `watch/changed` notification does; a guest
that joins late or reconnects receives the list when it joins. Leaving restores
the guest's own pane and watches.

#### Browser images, reload persistence, and share links

- **Named VM images in IndexedDB (`:image save <name>`, `:image load <name>`, `:image list`)**:
  stores self-framing `.fvm` snapshots (heap objects including `Ref` cells,
  closures, globals, closed module interfaces, and phrase metadata) alongside
  the compiler version and compatibility hashes. Host resources are never
  serialized and reload as lost bindings. An image built by another compiler
  revision is refused with a message naming both builds and kept in storage
  rather than deleted.
- **Automatic reload restore**: reloading `/repl/` restores the autosaved VM
  image of the last session. When loading a VM image is not possible (after a
  compiler build change or a `:backend js` session), the page replays
  declarations and marks `let!` bindings as lost without re-running effects
  (recoverable via `:rerun <n>`). The source pane's text and watches come back
  unsaved. `:reset` clears the autosaved session.
- **Share links (`Share` / `#session=...`) and `Open in REPL`**: compresses the
  session's phrases, active backend (`vm` or `js`), selected packages, and the
  source pane's text and watches into a URL-safe `gzip` + `base64url` hash
  fragment without embedding binary VM images. Opening a share link starts a
  fresh session, replays declarations and expressions, and renders `let!`
  phrases as pending cells with an explicit **Run** button so effects never run
  silently. The source pane and its watches come back unsaved: nothing in them
  is checked or computed until **Save**, and the phrases from the first one
  that uses `Scratch` on wait for **Run**. Links made by an earlier version of
  the REPL do not open. **Open in REPL** on tour and playground examples uses the
  same link format: it splits the module's top-level declarations into phrases,
  leaves `main` out of the replayed declarations, and offers `main`'s body as a
  pending `let! () = …` phrase.
- **Storage unavailability**: when `IndexedDB` is blocked or unavailable (such
  as strict private browsing), interactive evaluation and share links still
  work and the toolbar displays a notice that sessions and VM images are not
  saved.

<span id="classroom"></span>

#### Work together in a browser session

1. Open the [browser REPL](../../repl/), select **VM**, then choose **Connect REPLs → Create room**.
2. Copy the link into the class chat. Up to 32 guests can use the same link. Each guest chooses **Join room**.
3. Keep the host tab open. Guests see recent entries and can use existing definitions and live values. The host's VM runs everyone's phrases in order and shares the results. Only the host can interrupt or reset it. Leaving restores the guest's own session and draft.

On GitHub Pages, the host and each guest start communicating through the public HTTPS relay ppng.io. The room works behind NAT and on networks that block WebRTC, provided both browsers can reach the relay. Each pair switches to direct WebRTC when available. The browsers encrypt commands and results end to end. The relay can see IP addresses, message sizes and timing. Keep the invitation within the class. [Piping Server](https://github.com/nwtgck/piping-server)

If an invitation shows `0.peerjs.com`, it still requires direct WebRTC. The host can reload the REPL, create a room and share the new link to use the HTTPS relay.

**Using your own room server.** A teacher can run the included service with Node.js 24.18 or later. This server can read commands and results sent through it, so use a server you trust. It keeps rooms in memory. Closing the host room invalidates its link.

- **On the same school network**, build the site from the repository root and start the service. Open the printed LAN address on the teacher's computer before creating the room. Students use the link from that page. Devices must be able to reach each other on that network.

```sh
just docs
HOST=0.0.0.0 PORT=8787 SITE_DIR=docs/dist node tools/repl-rooms/server.mjs
```

- **For remote students**, the browser REPL can stay on Pages. Start the service from the repository and give it a reachable HTTPS address. An outbound HTTPS tunnel also works behind carrier-grade NAT. On Pages choose **Connect REPLs → Use your own room server**, enter the HTTPS address and create a room. Send its invitation link to the class. A temporary tunnel for testing can be started in a second terminal. For a permanent address, configure a named tunnel. [Cloudflare Tunnel](https://developers.cloudflare.com/tunnel/get-started/quick-tunnels/)

```sh
node tools/repl-rooms/server.mjs
```

```sh
cloudflared tunnel --url http://127.0.0.1:8787
```

A Pages deployment can set the repository variable `FLICK_REPL_ROOM_SERVER` to its HTTPS service origin before rebuilding. To allow a different frontend origin, set `FLICK_ROOM_ORIGINS` on the service.

**Direct connection** also supports exchanging an invitation and reply manually with each guest.

## Command reference

Run `flick repl --eval ':?'` to print the command guide.

| Command | Aliases | Description |
| - | - | - |
| `:t <expr>` | `:type` | Print the type of an expression without evaluating it. |
| `:k <type>` | `:kind` | Print the kind of a type expression. |
| `:i <name>` | `:info` | Inspect a name, its definition, and instances in scope. |
| `:ls [prefix\|Module]` | — | List visible names and namespaces, or narrow the list. |
| `:browse [Mod]` | `:b` | List exports of a module or the current session. |
| `:doc <name>` | — | Render documentation for a name or module. |
| `:search [--all] <query>` | — | Search functions by type signature or name. |
| `:deps <name>` | — | List the definitions a value uses directly. |
| `:dependents <name>` | — | List the definitions and phrases that use a value directly. |
| `:impact <name>` | — | Trace an edit of a value to every definition and phrase it reaches. |
| `:js [flags] <phrase>` | — | Show emitted JavaScript (`--all`, `--debug`, `--release`). |
| `:go [flags] <phrase>` | — | Show emitted Go (`--all`, `--debug`, `--release`). |
| `:ir [flags] <phrase>` | — | Show portable IR (`--opt`, `--all`). |
| `:bc [flags] <phrase>` | `:bytecode` | Browse prepared VM bytecode (`--all`, `--debug`, `--release`). |
| `:tui [expr]` | — | Open the terminal inspector. |
| `:debug <expr>` | — | Step through a VM expression in the terminal inspector. |
| `:break <target>` | — | Stop at `Module.fn`, `file.fl:42`, `op Effect.op`, `machine Module [refused]` or `error` (VM backend). |
| `:breaks` | — | List the breakpoints. |
| `:delete <n>` | — | Delete breakpoint `<n>`. |
| `:continue` | — | Run the paused phrase to its next stop. |
| `:step` | — | Step the paused phrase to the next line, into calls. |
| `:next` | — | Step the paused phrase to the next line, over calls. |
| `:finish` | — | Run the paused phrase until its function returns, and print the result. |
| `:stack [--handlers]` | — | List the paused phrase's frames and, with `--handlers`, their handlers. |
| `:frame <n>` | — | Select frame `<n>` and print its values. |
| `:locals` | — | Print the selected frame's values. |
| `:abort` | — | End the paused phrase, running its finalizers. |
| `:fix` | — | Preview safe fixes for the last failed phrase and prompt to apply. |
| `:fix!` | — | Apply safe fixes for the last failed phrase immediately. |
| `:handle <expr>` | — | Install a session-wide effect handler. |
| `:provide <expr>` | — | Install a session-wide service `Layer`. |
| `:bg <expr>` | — | Start an `Eff` task in the background. |
| `:jobs` | — | List background jobs. |
| `:kill <n>` | — | Stop background job `<n>` with finalization. |
| `:backend [name]` | — | Show or switch the active REPL execution backend. |
| `:restart` | — | Restart the active backend and restore declarations and plain-data `let!` bindings. |
| `:rerun <n>` | — | Re-run recorded phrase `<n>` (e.g. to recreate a lost `let!` binding). |
| `:compare [opts] <expr>` | — | Compare an expression across backends (`--backends`, `--pure`). |
| `:time [--runs <n>] <expr>` | — | Measure wall time (and VM counts or replay build/run split). |
| `:alloc [--check-leaks] <expr>` | — | Measure exact Reference VM heap allocations, frees, FBIP reuse, RC ops, and peak live objects. |
| `:profile [--interval <n>] [--folded <f>] <expr>` | — | Sample VM frame stack with source-mapped profile and optional flamegraph output. |
| `:save <file.fl> [Mod]` | — | Save latest declarations and `let!` session to a checked `.fl` module. |
| `:promote <name> <Mod>` / `:promote apply` | — | Preview moving a session definition, with the session definitions it uses, into a project module as a diff; apply writes the reviewed preview atomically. |
| `:stash <file>` | — | Write the raw session transcript (including failed phrases) to a file. |
| `:load <file>` | — | Load a `.fl` module or replay a stashed transcript into the session. |
| `:reload` | — | Re-check changed modules, atomically hot-swap compatible definitions and new initializers, and advance the project revision (`rev N`). In a [pinned session](#replaying-pinned-code) it builds the sources into the store and re-pins. |
| `:reload!` | — | Confirm a full reload, replay session declarations, and advance the project revision (`rev N`). |
| `:pin [dir] [ref…]` | — | Run the session on [pinned code](#replaying-pinned-code): build the accepted revision into `dir`, or rebase on existing references; alone, print the store and references. |
| `:watch <expr>` | — | Pin a pure project expression and recompute it after each accepted reload ([details](#watching-project-expressions)). |
| `:watches` | — | List watches with their values, types and revisions. |
| `:unwatch <n>` | — | Remove watch `n`. |
| `:test [options] [paths]` | — | Run the project's tests of the accepted revision as `flick test --target vm` does; `--affected` runs those its last change reaches. |
| `:module [M\|-]` | — | Focus module `M` (including private names) or `-` to reset. |
| `:redef <decl>` | — | Hot-swap an existing definition in place (or `with <fn>` to migrate). |
| `:migrate <cell> <fn>` | — | Atomically migrate a live state cell with a pure `Old -> New` function. |
| `:edit [n]` | — | Open phrase `n` (or the last phrase) in `$VISUAL`/`$EDITOR` and submit if changed. |
| `:image save\|load <file.fvm>` | — | Persist or restore the live VM session image. |
| `:output` | — | Show full stdout buffered from the last truncated phrase. |
| `:paste` | — | Read raw lines until `Ctrl-D` or `:end` and evaluate together. |
| `:set [opt val]` | — | Show or configure `editmode`, `print-depth`, `print-width`, `timeout`, `replay-effects`, `redef-mode`. |
| `:?` | `:help`, `:h` | Open the REPL guide. |
| `:quit` | `:q` | Exit the REPL. |
