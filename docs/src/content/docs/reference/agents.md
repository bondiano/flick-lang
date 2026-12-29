---
title: "Coding agents"
---

`flick agent context` answers what a coding agent needs to know about a project
before it edits: the types and signatures of a module, the services and errors
each function needs, and what it uses. It runs the analysis of `flick check`,
executes none of the project's code and changes no files. `flick agent init`
keeps a short section about Flick in the project's `AGENTS.md`.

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

The command touches no other file: neither the settings in your home directory
nor the instructions of a particular agent.

### When it refuses

Nothing is written, and the command exits with `2`, when:

- a marker has no pair, the end comes before the beginning, or there is a second
  section. The diagnostic points at the line. Leave one marker of each kind
  around the section, or remove them all;
- `AGENTS.md` is a symbolic link, a directory or not UTF-8. On Unix a file with
  several hard links is refused too;
- the file changed while the command ran.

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
would do, and `written` is `false`.

`outcome` says what came of the run, and each value has its exit code. The text
output uses the same codes.

| `outcome` | Exit code | `payload` |
| - | - | - |
| `success` | `0` | the answer |
| `partial` | `0` | the answer; errors in the project leave some of it `unconfirmed` or `unknown` |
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
| `flick_buffer` | `path`, `text` | reads `text` instead of the file until the same call without `text` |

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
  answer with the outcome `partial` names at most five.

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

### What the server may do

- It reads the workspace or project of the working directory, or the one of
  `--project`. A path outside it is `invalid`, also through a symbolic link.
- It changes no files, runs no code of the project and applies no fix; only the
  compiler's own cache, outside the project, is written. A tool that changes
  files would need a flag of the command that allows it; there is none now.
- Buffers belong to one client and end with it: every client starts its own
  server.
- stdout carries only the protocol, one JSON-RPC message per line, and logs go
  to stderr. The server ends when its input does.
- It speaks the protocol revisions from `2024-11-05` to `2025-11-25`.
