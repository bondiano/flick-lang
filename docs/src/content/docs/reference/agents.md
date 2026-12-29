---
title: "Coding agents"
---

`flick agent context` answers what a coding agent needs to know about a project
before it edits: the types and signatures of a module, the services and errors
each function needs, and what it uses. It runs the analysis of `flick check`,
executes none of the project's code and changes no files. `flick agent init`
keeps a short section about Flick in the project's `AGENTS.md`. `flick agent
fix` makes the repairs that need no model, also after each edit of an agent.

## What to set up

Take as much as you want: each row works without the others. Everything runs on
your computer, without a network connection or an editor.

| For | Set up | Turn off |
| - | - | - |
| answers in a shell | nothing: `flick agent context` | — |
| a guide the agent reads first | [`flick agent init`](#the-section-in-agentsmd) | delete the markers in `AGENTS.md` and what is between them |
| types, diagnostics, effects and callers as tools | the [MCP server](#mcp-server) in the settings of the client | remove the server there |
| repairs after each edit | [`flick agent init --claude`](#in-claude-code), or a [hook or tool](#other-clients) of another client | remove the hook; without `--allow-fix` the server has no tool that writes |

[`examples/agent-journal`](https://github.com/bondiano/flick-lang/tree/main/examples/agent-journal)
is a small project to try them on, with three edits: one that a safe fix
repairs, one whose effect reaches a pure function, and one that only a test
catches. A
[benchmark](https://github.com/bondiano/flick-lang/tree/main/tools/agent-bench)
counts the requests and bytes each setup takes for them.

## Context of a module

`flick agent context <target>` prints the declarations of one module without
their bodies. The target is a `.fl` file or the name of a module of the
project; `Checkout` is enough for `App.Checkout` when no other module ends so.

```sh
flick agent context src/App/Checkout.fl
flick agent context Checkout --symbol dispatch
```

```text
// module App.Checkout, src/App/Checkout.fl

preview : List Int ->{Users; Timeout} (List String)
// src/App/Checkout.fl:9:5
// requires App.Store.Users
// fails with App.Store.Timeout
// uses App.Checkout.emails

dispatch : List Int ->{Users, Mail; Timeout} (List String)
// src/App/Checkout.fl:12:5
// requires App.Store.Mail, App.Store.Users
// fails with App.Store.Timeout
// uses App.Checkout.emails, App.Store.Mail.send, List.each
```

Signatures and types are Flick code, and the comments under each one are facts
about it:

- where its name is: the path from the working directory, the line and the
  column, both from 1;
- `private` for a declaration the module does not expose, `inferred` for one
  without a written type;
- `pure` when every arrow of its type is `->`. Otherwise `requires` lists the
  services, `fails with` the typed errors and `open in` the row variables that
  the caller decides;
- `uses`: the names it uses directly, the project's own first. Services and
  errors already listed above are not repeated.

`--symbol <name>` shows one declaration and describes what it uses. The name
may be a function, a type, a constructor, an operation such as `Mail.send`, or
any of them with the module in front. When a name fits several declarations,
the command lists the full names to choose from.

| Option | Meaning |
| - | - |
| `--symbol <name>` | only this declaration and its dependencies |
| `--depth <n>` | how many steps of dependencies to describe: `1` by default with `--symbol`, else `0` |
| `--limit <n>` | the longest list of dependencies to print, `40` by default; the answer says how many it left out |

The nearest dependencies come first, and a cycle ends at the names already
shown. The order is the same on every run.

### While the code has errors

The command also answers in the middle of an edit. The answer then starts with
`// partial`, the errors behind it go to stderr, and each declaration they
reach is marked:

- `unconfirmed`: the type is written in the source, but an error is in the
  body or in what it uses;
- `unknown`: the type is inferred through an error. Its effects may be missing,
  so do not read it as a pure function.

A partial answer exits with `0`: whether the project is correct is a question
for `flick check`. An unknown or ambiguous target exits with `1`, a wrong
option or configuration with `2`.

## The section in `AGENTS.md`

`flick agent init` creates `AGENTS.md`, or adds a Flick section to the one the
project has. `--dry-run` prints the file and a unified diff, and writes nothing:

```sh
flick agent init --dry-run
flick agent init
```

The section has the project's scripts, or `flick fmt`, `flick check` and
`flick test` where no script runs them, the `[lint]` settings of `flick.toml`,
when to run `flick agent context` and `flick check --fix`, and a module of
examples. Run the command again after you change the scripts or update Flick.
When nothing changed, it says so and does not write the file.

### Markers

The section stands between two lines:

```text
<!-- flick:begin -->
<!-- flick:end -->
```

The command replaces only what is between them, so keep notes of your own
outside. The rest of the file stays byte for byte, with its line endings, a byte
order mark and a missing last newline. The markers do not change between
releases. You may move the section, and a file without markers gets a new one at
its end. A marker counts only on a line of its own.

### Which file

- In a [workspace](../project/#workspaces) it is the `AGENTS.md` beside the
  `flick.toml` of the workspace, also when you run the command in a member.
- Elsewhere it is the one beside the nearest `flick.toml`.
- `--package <name>` or `--project <path>` picks one package instead, with its
  own scripts and `[lint]` settings.

The command touches no other file, unless you ask for [the settings of Claude
Code](#in-claude-code). It never touches the settings in your home directory.

### When it refuses

Nothing is written, and the command exits with `2`, when:

- a marker has no pair, the end comes before the beginning, or there is a second
  section. The diagnostic points at the line. Leave one marker of each kind
  around the section, or remove them all;
- `AGENTS.md` is a symbolic link, a directory or not UTF-8. On Unix a file with
  several hard links is refused too;
- the file changed while the command ran.

## Safe fixes after an edit

`flick agent fix` applies the safe fixes of one file and checks it again:

```sh
flick agent fix src/App/Checkout.fl --preview
flick agent fix src/App/Checkout.fl
```

They are the fixes `flick check --fix` makes in that file, except those that
edit a signature or another written type, such as one that adds `IO` to an
effect row. What a function may do is for its author to say, so that diagnostic
stays in the answer.

- All the fixes are made, or none. The command makes them in memory, checks the
  project and the workspace members that depend on it again, and writes the file
  only when the fixes settle within ten passes and bring no new error. An error
  that was there before does not hold them up.
- Only the file you name is written, and only while it is the text the command
  read. A path outside the project is `invalid`, also through a symbolic link.
- When the fixes are refused, the file stays as it is. The answer has the reason
  and the diff that was not applied.
- What is left goes to stderr: every diagnostic of the file and the errors of
  the modules that import it, with their places.

`--preview` prints the same answer and writes nothing. A second run finds
nothing to do.

The diff leads from the text the agent submitted to the repaired one, so the two
can be recorded apart. `patch -R` with the diff brings the submitted text back.

### In Claude Code

`flick agent init --claude` also sets [Claude
Code](https://code.claude.com/docs/en/hooks) up in the directory of the
`AGENTS.md`:

- `.mcp.json` gets the [server](#mcp-server) `flick`, started as
  `flick mcp --stdio --allow-fix`;
- `.claude/settings.json` gets a hook that has this server fix a file after each
  `Edit` or `Write` of it.

```json
{
  "hooks": {
    "PostToolUse": [
      {
        "matcher": "Edit|Write",
        "hooks": [
          {
            "type": "mcp_tool",
            "server": "flick",
            "tool": "flick_fix",
            "input": { "path": "${tool_input.file_path}", "hook": true }
          }
        ]
      }
    ]
  }
}
```

Both files belong to the project, and everything else in them stays byte for
byte. Add `--dry-run` to see the diffs first. A second run changes nothing. A
file that is not plain JSON, for example one with comments, or that has another
server `flick` or another hook with these fixes is left alone: the command says
what to add by hand. Claude Code asks you to approve the server of a project
before it starts it for the first time.

The hook runs before the next request to the model, so a repair costs none.
Claude reads:

- nothing, when there was nothing to fix and nothing is left;
- which fixes were applied and at which lines, as the file now differs from
  what it wrote;
- what is left for it, with the places.

Files that are not `.fl` or belong to no Flick project are passed over in
silence. Edits made by a shell command do not run the hook.

To turn the hook off, remove it from `.claude/settings.json`. Without
`--allow-fix` in `.mcp.json` the server has no tool that writes.

### Other clients

A hook can run a command instead of a server. `flick agent fix --hook` reads the
JSON of the hook from stdin and answers in its form:

```json
{
  "matcher": "Edit|Write",
  "hooks": [
    { "type": "command", "command": "flick", "args": ["agent", "fix", "--hook"] }
  ]
}
```

It needs no `.mcp.json`, but analyzes the project from the start after every
edit. Use one of the two hooks: both would fix the same file at once.

A client that has MCP and no hooks starts the server with `--allow-fix`, and the
model calls `flick_fix` after its edits. Without MCP, run
`flick agent fix <file>` from a script or have the agent run it.

## JSON

With `--json`, before or after the subcommand, `flick agent` prints one JSON
value on stdout instead of text, whatever came of the run:

```sh
flick agent --json context src/App/Checkout.fl --symbol dispatch
```

```json
{
  "schema-version": 1,
  "command": "context",
  "outcome": "success",
  "payload": {
    "module": "App.Checkout",
    "path": "src/App/Checkout.fl",
    "partial": false,
    "declarations": [
      {
        "module": "App.Checkout",
        "name": "dispatch",
        "kind": "value",
        "exposed": true,
        "signature": "dispatch : List Int ->{Users, Mail; Timeout} (List String)",
        "annotated": true,
        "standing": "checked",
        "effects": {
          "state": "known",
          "services": ["App.Store.Mail", "App.Store.Users"],
          "errors": ["App.Store.Timeout"],
          "open": []
        },
        "place": {
          "path": "src/App/Checkout.fl",
          "range": { "start": 317, "end": 325 },
          "line": 12,
          "column": 5
        },
        "uses": [{ "module": "App.Checkout", "name": "emails", "kind": "value" }],
        "omitted-uses": 0
      }
    ],
    "dependencies": [],
    "omitted-dependencies": 0
  },
  "diagnostics": []
}
```

The [JSON Schema](https://flick-lang.dev/schemas/agent-v1.json) describes every
field. The example shortens `uses` and `dependencies`.

The payload of `init` has the `path`, the `action` (`created`, `appended`,
`updated` or `unchanged`), whether the file was `written`, and the `diff`, which
is empty when nothing changes. With `--dry-run` the action is what the command
would do, and `written` is `false`. With `--claude` the list `claude` has the
same fields for each of the two settings files, where `added` stands for a file
that had other settings. A file that was left alone is not in it: the outcome is
`partial`, and a diagnostic says why.

The payload of `fix`, the same with `--preview` except for `written`:

| Field | Meaning |
| - | - |
| `path` | the file |
| `result` | `fixed`, `unchanged` when there is no safe fix, or `refused` |
| `refusal` | `null`, or the `message` and its `reason`: `not-settled`, `new-error`, `changed` when the file changed meanwhile, or `not-written` |
| `written` | whether the file on disk changed |
| `revision-before`, `revision-after` | the states of the files, as the [`revision`](#mcp-server) of the server |
| `fixes` | the `code` and `message` of each fix, in the order they were made |
| `changes` | the places of the changed lines in the fixed text |
| `diff` | from the original to the fixed text, also when the fixes are refused |
| `text` | the fixed text of an unsaved buffer of the server, else `null` |

`outcome` says what came of the run, and each value has its exit code. The text
output uses the same codes.

| `outcome` | Exit code | `payload` |
| - | - | - |
| `success` | `0` | the answer |
| `partial` | `0` | the answer; errors in the project leave some of it `unconfirmed` or `unknown`, or `fix` or `init --claude` left something to do |
| `missing` | `1` | `candidates`: the nearest names, maybe none |
| `ambiguous` | `1` | `candidates`: the full names to choose from |
| `invalid` | `2` | `null`: wrong options, a project that cannot be loaded, or an `AGENTS.md` that cannot be edited |
| `internal` | `3` | `null`: an error of Flick itself |

- `diagnostics` holds what the text output writes to stderr, each entry the same
  as a `diagnostic` of [`--diagnostics json`](../cli/#streams-and-exit-codes).
  stderr keeps only service messages, such as those of `--timings`.
- Paths are relative to the working directory, or absolute when they are not
  below it. A `range` counts UTF-8 bytes from the start of the file and excludes
  its end. `line` and `column` count from 1, the column in characters.
- `effects.state` is `pure` when no arrow has a row, `known` when the lists are
  complete, and `unknown` when errors hide the row. `effects` is `null` for a
  type or an instance.
- `--json` changes only the output, never whether a command writes files.
  `--help` stays text.

### Compatibility

`schema-version` is the version of the whole value. A new field or a new
subcommand does not change it, so skip the fields you do not know. A removed or
renamed field, another meaning or type of a field, and a new value of a listed
one such as `outcome` raise the version, and the changelog names the change.

## MCP server

`flick mcp --stdio` answers an agent from the [language
server](../editor/#language-server) over the [Model Context
Protocol](https://modelcontextprotocol.io/): types, definitions, references
and diagnostics of the code as it is now, unsaved edits included. A client
starts the command in the directory of the project. Many clients read a
configuration of this form:

```json
{
  "mcpServers": {
    "flick": { "command": "flick", "args": ["mcp", "--stdio"] }
  }
}
```

When the client starts servers elsewhere, add `"--project", "/path/to/project"`
to `args`.

| Tool | Arguments | Answer |
| - | - | - |
| `flick_hover` | a target | `markdown`: the type, effects and documentation; `place` |
| `flick_signature` | a target | `signature`; inside a call also its `parameters` and the `active-parameter`, from 0 |
| `flick_definition` | a target | `definitions`: the `module` and `place` of each; `place` is `null` in a module built into Flick |
| `flick_references` | a target, `limit` | `references`: the places in the whole workspace, the declaration included |
| `flick_symbols` | `path` or `query`, `limit` | `symbols`: the declarations of a file, or those of the project that match the letters of `query`; `kind` is `type`, `constructor`, `method` or `value` |
| `flick_diagnostics` | `path`, `limit` | `diagnostics` of a file or of the whole project, errors first |
| `flick_code_actions` | a target, `end-line`, `end-column`, `limit` | `actions`: the fixes available there with their `edits`, none of them applied |
| `flick_context` | `path`, `symbol` or both, `depth`, `limit` | the payload of [`flick agent --json context`](#json) |
| `flick_effects` | a target, `limit` | the services and errors a declaration requires and [why](#following-an-effect) |
| `flick_dependencies` | a target, `depth`, `limit` | `dependencies`: what it uses in `depth` steps, one by default |
| `flick_impact` | a target, `depth`, `limit` | `requiring` and `reaching`: its callers, at any distance without `depth` |
| `flick_buffer` | `path`, `text` | reads `text` instead of the file until the same call without `text` |
| `flick_fix` | `path`, `preview`, `revision`, `hook` | only with `--allow-fix`: makes the [safe fixes](#safe-fixes-after-an-edit) of the file and answers as [`flick agent --json fix`](#json) |

A target is a `path` with a `line` and a `column`, or a `symbol`: the name of a
declaration as `--symbol` of `flick agent context` takes it. `path` beside
`symbol` selects the declaration of that file. A name that fits several
declarations gets the outcome `ambiguous` with their full names in `candidates`
and their positions in `places`. An outcome `missing` also lists errors of the
project, as one of them may hide the name.

An answer has the form of the [JSON of `flick agent`](#json), with the payload
of the table above, the same outcomes and the same coordinates: paths from the working directory of the server, `range` in UTF-8
bytes, `line` and `column` from 1 with columns in characters. The arguments use
the same lines and columns. `command` is the name of the tool, and two fields
are new:

- `revision` names the state of the files the answer was computed from. Equal
  revisions mean equal files; it is `null` when no file was read;
- `omitted-diagnostics` counts the errors that `diagnostics` leaves out. An
  answer with the outcome `partial` names at most five, one of `flick_fix` 40.

A list has at most 40 entries, or `limit`, and the field `omitted-…` beside it
counts the rest. The one text item of a tool result holds the same object as
`structuredContent`. `isError` is set for every outcome except `success` and
`partial`.

### Checking an edit before writing it

Before each answer the server compares the files it knows with the disk, so it
sees what an editor, a formatter or `git` changed. `flick_buffer` puts unsaved
text over a file, and the other tools then answer as if it were saved: call it
with the new text, ask `flick_diagnostics`, and call it again without `text` to
return to the disk.

### Following an effect

Three tools explain the rows of a declaration. In this module `preview` is pure
and `submit` writes to a journal:

```flick
module App.Orders exposing (Journal, preview, submit)

import List

service Journal =
  append : String ->{} Unit

let total items = List.length items * 10

preview : List Int -> Int
let preview items = total items

submit : List Int ->{Journal} Int
let submit items =
  let sum = total items
  Journal.append (show sum)
  sum
```

Suppose an edit adds `Journal.append "total"` to the start of `total`. Pass the
new text to `flick_buffer`, then ask `flick_effects` about `preview`. The outcome
is `partial`, and the payload, shortened here, says why `preview` is no longer
pure:

```json
{
  "signature": "preview : List Int -> Int",
  "standing": "unconfirmed",
  "declared": { "state": "pure" },
  "inferred": { "state": "known", "services": ["App.Orders.Journal"], "errors": [], "open": [] },
  "requirements": [
    {
      "kind": "service",
      "name": "App.Orders.Journal",
      "path": [
        { "name": "total", "place": { "path": "src/App/Orders.fl", "line": 13, "column": 21 } },
        { "name": "Journal.append", "place": { "path": "src/App/Orders.fl", "line": 9, "column": 3 } }
      ],
      "other-paths": 0,
      "conflict": {
        "annotation": { "path": "src/App/Orders.fl", "line": 12, "column": 1 },
        "code": "FLICK-E001",
        "place": { "path": "src/App/Orders.fl", "line": 13, "column": 21 }
      }
    }
  ],
  "handled": [],
  "unknown": []
}
```

- `declared` is the row of the written signature, `inferred` the one the body
  needs.
- `path` is a shortest chain of uses, each with the place where the one before
  it uses it: `preview` uses `total`, and `total` calls `Journal.append`.
  `other-paths` counts the other chains, as far as a search of 1000 uses shows.
  An empty `path` means that no use is known to bring the effect.
- `conflict` names the signature that does not allow the effect and the
  diagnostic that `flick_diagnostics` reports for the same `revision`.
- `handled` lists what `catch`, `try`, `provide`, `result` or `scope` takes in the
  body, or a function called there, with the place. `complete` is `false` when some
  of it is left to the callers, as after an arm with a guard.
- `unknown` lists what may add requirements that the answer cannot name. A
  `callback` is a function or a task that a caller passes; an `error` hides a part
  of the code; `unresolved` is an effect or an expression the analysis cannot follow.
  A row that depends on a callback also stays open: `open` lists its variables.

`flick_impact` about `total` then shows who gets the effect:

```json
{
  "requiring": [
    { "name": "preview", "distance": 1, "standing": "unconfirmed", "conflict": { "code": "FLICK-E001" } },
    { "name": "submit", "distance": 1, "standing": "checked", "conflict": null }
  ],
  "reaching": []
}
```

`requiring` holds the callers whose own requirements contain an effect because
of the declaration, and `reaching` those that only use it, directly or not. A
caller that handles the error or provides the service is in `reaching`, with the
place in `handled`. `via` is the declaration one step nearer, and `at` the place
of the use. For a service or an error, `requiring` lists whoever requires it. The
search covers the project of the declaration; `projects-not-searched` names the
other members of the workspace.

Close the buffer, and `preview` has no requirements again, with the first
`revision`.

A requirement says that code may use a service. It does not say how many times
or in which order: if `submit` wrote the same line twice, its rows would stay the
same and nothing would conflict. `other-paths` counts places in the code, not
calls of a running program. Only a
[test with a service that records its calls](../../handbook/designing-with-effects/)
shows the second line.

### Fixing a file

`flick_fix` is there only when the server runs as
`flick mcp --stdio --allow-fix`. With `preview` it returns the same answer and
changes nothing. With `revision`, the one of an earlier answer about the file,
it is `invalid` once the files have changed since. When `flick_buffer` holds
unsaved text of the file, that text is fixed and returned in `text`, and the
disk stays as it is.

`hook` is for a [hook](#in-claude-code) that runs after an edit has saved the
file: the text of a buffer is dropped, and the answer has the form of the hook.

### What the server may do

- It reads the workspace or project of the working directory, or the one of
  `--project`. A path outside it is `invalid`, also through a symbolic link.
- It runs no code of the project and changes no files, except that with
  `--allow-fix` `flick_fix` writes the file it is given. The compiler's own
  cache, outside the project, is written too.
- Buffers belong to one client and end with it: every client starts its own
  server.
- stdout carries only the protocol, one JSON-RPC message per line, and logs go
  to stderr. The server ends when its input does.
- It speaks the protocol revisions from `2024-11-05` to `2025-11-25`.
