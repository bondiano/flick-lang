---
title: "Type-level programming and eDSLs"
source_hash: "41a5fed45af0800f"
---

Flick's SQL, UI and CLI DSLs — `sql params { … }`, `ui { … }`, and `cli "name" { … }` — are libraries over one type core: rows, labels, finite kinds, HKT and multiparameter classes with functional dependencies. Their backends are PostgreSQL, the MVU browser and server hosts, and Effect CLI.

## Type-level capabilities

| Mechanism | What it expresses | Boundary |
| - | - | - |
| Kinds `Type`, `Row k`, `Symbol`, `Constraint`, `Region`, `CaptureRow`, `ServiceRow`, `ErrorRow` | Data, fields, labels, constraints and lifetime | Different row kinds are not mixed |
| User-defined finite kinds (`kind`) | Closed indices such as nullability or phase | Only nullary constructors; no general promotion of values |
| Exact structural records and row polymorphism | Known fields and an open tail | No implicit width subtyping |
| Row primitives `HasField`, `Lacks`, `Remove`, `Project`, `UnionDisjoint`, `Overlay`, `Map`, `Labels` | Access, absence, removal, projection, disjoint or right-biased merge, mapping every field type, canonical labels | Solved by the compiler from known records; a program cannot declare instances of them |
| Multiparameter classes, superclasses, functional dependencies | Relations between an AST, its projections and its parameters | Coverage, non-overlap and a solver budget |
| Opaque indexed types | Scope, phase, nullability and a checked query | No public constructor to bypass them |
| GADTs and `TypeEq` | Typed ASTs and interpreters, evidence that two types are one | Refinement only in a `match` branch under a complete signature; indices are types, finite kinds and `Symbol` |
| Higher-rank callbacks and captures | Fresh DSL scopes and callbacks | Explicit `forall`; captures are preserved |

The row primitives are described in [Row primitives](../../reference/classes/#row-primitives). HKT alone does not compute which fields appear after a JOIN, and higher-rank types alone do not transform a record: operations over the structure of types are what the DSLs need.

A finite kind is declared, for example, as `kind Nullability = NonNull | Nullable`; its constructors are only type-level indices and create no runtime values. Flick has no type families, associated types, instance chains, impredicativity or dependent types. If a relation does not pass the coverage rules, a library moves the computed type into a parameter of its typed AST or uses a row primitive.

Constraint solving has a budget per checked definition: `solver-steps` (100 000) and `solver-depth` (256 nested constraints) in `[build]` of `flick.toml`. Exceeding it is `FLICK-C009`, with the chain of constraints; running out is never a success. Type-level computations do not run JS and do not access the network or the database.

## SQL: a short signature, full inference of the result

`sql table Name "table" { … }` declares the row type `Name` and its table; the compiler never connects to a database. `sql [p] { … }` is a pure, checked `Sql.Template Pg contract params row`. The name after `sql` binds the parameters, whose types follow from where they are used; `$name` captures a value of the program as a placeholder.

```flick
# import Sql exposing (Pg, EncodeError, DbError, DecodeError)
# import Database exposing (Database)
# import BigDecimal exposing (BigDecimal)
# type UserId = UserId BigInt
# user_id : PureCodec BigInt UserId
# let user_id = Sql.codec (fun n -> Ok (UserId n)) (fun (UserId n) -> n)
# sql table Users "users" {
#   id : bigint primary key generated always as UserId via user_id
#   name : text not null as String
# }
# sql table Accounts "accounts" {
#   id : bigint primary key generated always as BigInt
#   user_id : bigint not null as UserId via user_id
#   balance : numeric not null as BigDecimal
# }
#
type alias BalanceRow = {
  name : String;
  balance : Option BigDecimal;
}

balances : Sql.Template Pg Sql.ReadOnly { user_id : UserId } BalanceRow
let balances = sql params {
  from user in Users
  left_join account in Accounts on account.user_id == user.id
  where user.id == params.user_id
  select {
    name = user.name;
    balance = account.balance;
  }
}

load_balances : UserId ->{Async, Database; EncodeError, DbError, DecodeError} List BalanceRow
let load_balances user_id =
  let query = Sql.bind balances { user_id = user_id }
  Database.query query
```

A block consists of clauses, one per line or separated by `;`; the continuation of a clause is indented deeper. `from x in T`, `join x in T` and `left_join x in T` introduce an alias; `on e` refines the preceding join. The other clauses are a word followed by comma-separated expressions: `where`, `group_by`, `having`, `order_by`, `limit`, `offset`, `select`, `union`, `union_all`, `insert_into`, `values`, `update`, `set`, `delete_from`, `returning`. Inside the block these words end a function application, so a clause can begin without a separator. The block is the plugin `sql` of std: it reads the clauses from the tokens of the block and checks them against the tables its plugin published, and its code states the rules of types it leaves to the checker:

| Check | Code |
| - | - |
| Unknown column, unknown or out-of-scope alias, ambiguous column | `std/Q001`, `std/Q002`, `std/Q003` |
| Two results with the same name | `std/Q004` |
| A column neither grouped nor aggregated; an aggregate where none is allowed | `std/Q005`, `std/Q006` |
| An INSERT missing a required column; a write to a generated column | `std/Q007`, `std/Q008` |
| An unknown parameter; a construct outside the supported subset | `std/Q009`, `std/Q010` |
| Comparing values of different Flick types | A type error, even when both are numbers in SQL |

A result that may be `NULL` — a nullable column, a column of a `left_join`ed table, an aggregate other than `count` — has type `Option t`, once: two left joins do not make `Option (Option t)`. `==` is SQL's comparison, and `where` keeps only rows where the condition is true; `is_null`, `is_not_null` and `is_not_distinct_from` are separate functions.

`Sql.bind` binds parameters without I/O; only `Database.query`, `Database.read` and `Database.execute` talk to the database. Values never enter the SQL text: each parameter and literal is a placeholder, and tables, aliases and columns come from metadata. A refused parameter is `EncodeError`, a response that does not match the query `DecodeError`, a refusal of the server or driver `DbError`. Correlated and `LATERAL` subqueries, recursive CTEs, window functions, `RIGHT` and `FULL` joins and DDL are outside the checked subset; `Sql.unsafe_query` and `Sql.unsafe_execute` run raw SQL, and only an `Sql.Identifier` names a table or a column there. See [SQL](../../reference/sql/) for tables, transactions, migrations and cancellation.

## UI eDSL and portable views

The `ui` plugin opens `Ui` for the body of a block. A sequence of children becomes a fragment. Each expression is checked against the constructor's props and children. A block constructs a value. It never schedules a command.

```flick
module App.Title exposing (title)

import Ui exposing (Ui, plugin ui)

title : String -> Ui
let title name = ui {
  heading (text name)
  paragraph (text "Welcome")
}
```

Use `Ui.Node.Node msg` to carry typed messages. A `Ui.Core.Program model msg view cmd` keeps the initial state, pure transition and view together. The transition returns a new model with zero or more commands. Hosts own resource lifetimes and run commands after the view commits. See [user interfaces](../../reference/ui/).

## CLI eDSL: flags, arguments and subcommands

A command-line application is a value `Cli.Command r e`: a pure description of flags, positional arguments, subcommands and a handler that needs services `r` and may fail with errors `e`. Building a command parses and runs nothing.

```flick
import Cli
import Host
import Platform

greet : Cli.Command {Host.Console} none
let greet = cli "greet" {
  description "Prints a greeting"
  /// Print in capitals
  flag loud : Bool
  /// How many times
  flag times "n" : Int = 1
  /// Who to greet
  arg name : String
  handle fun { loud; times; name } ->
    let text = "Hello, \{name}"
    let line = if loud then String.to_upper text else text
    Platform.stdout_line (String.join "\n" (List.repeat times line))
}
```

`cli "name" { … }` is the block of the plugin of `std` (see [Plugins](../../reference/plugins/)), which a file imports. It is sugar over the combinators `Cli.command`, `Cli.flag`, `Cli.arg`, `Cli.description`, `Cli.subcommand` and `Cli.handled`, the calls it stands for. The block consists of clauses, one per line or separated by `;`; the clause words are special only at the start of a clause:

| Clause | Meaning |
| - | - |
| `description e` | The command's help text, `e : String`; at most one |
| `flag name "alias"… : T [= default]` | A named option `--name`; the strings after the name are more names |
| `arg name : T [= default]` | The next positional argument |
| `subcommand e` | A nested command, `e : Cli.Command r e` |
| `handle f` | The handler, `f : Options ->{r; e} Unit`; at most one |

A `///` comment right above a `flag`, `arg` or `subcommand` is its help text. The handler gets an exact record with a field per `flag` and `arg`, so a typo in its pattern is an ordinary type error. The type decides parsing and multiplicity: `Bool` is a switch, `T` is required unless it has a default, `Option T` is optional and takes no default, `List T` and `NonEmpty T` repeat (for an `arg`, only the last). A value is parsed by the class `Cli.Value T`. The services and errors of a command are the union of the rows of its handler and subcommands; a command needs what its handler uses (`FLICK-G001`).

`Cli.run command args` parses the arguments and only then runs the handler in the current fiber. `--help`, `--version` and `--completions` run no handler and print through `Host.Console`, which the row of `Cli.run` therefore names; invalid input fails with `Cli.CliError` and runs no handler. Duplicate names, a default on `Option`, a many-valued `arg` before the last, a repeated `description` or `handle`, a command with neither a handler nor subcommands, and an `arg` beside subcommands are compile errors of the plugin (`std/L001`–`std/L007`). See [Command-line applications](../../reference/cli-dsl/).

## `do` and library combinators

Each DSL block is sugar over ordinary library functions, which programs may call directly. Generic monadic code uses `do { … }` over the `Monad` of the Prelude, with `and` for independent bindings through `Applicative` (see [`do`, `for` and comprehensions](../04-higher-order/#do-for-and-comprehensions)); an ordinary `let` does not bind through a monad.
