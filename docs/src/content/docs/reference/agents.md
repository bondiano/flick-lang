---
title: "Coding agents"
---

`flick agent` answers what a coding agent needs to know about a project
before it edits: the types and signatures of a module, the services and errors
each function needs, and what it uses. It runs the analysis of `flick check`,
executes none of the project's code and changes no files.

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
