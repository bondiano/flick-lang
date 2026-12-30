---
title: "State machines"
---

A `machine` block declares the states of something, the events it answers and
one rule for each pair it accepts. It gives ordinary types and pure functions:
`step` says what an event leads to and which work it asks for, and runs
nothing itself.

The package is optional. Declare `machine` in the
[manifest](../project/#flick-dependencies) beside `std`, with the same version, and
import its head. Releases up to 0.5.0 do not have it.

```flick
module App.Door exposing (Command(..), Event(..), Phase(..), Reason(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Door {
  data { opened : Int }
  initial Closed { opened = 0 }
  state Closed | Open
  terminal Broken String

  event Push | Hit { force : Int } | Lock
  command Ring | Log Int
  reason Stuck

  on Closed + Push when data.opened < 1000
    -> Open { opened = data.opened + 1 } emit Ring emit Log (data.opened + 1)
  on Open + Push -> Closed
  on Closed + Lock -> stay
  on Open + Lock -> reject Stuck
  on Closed + Hit { force } when force > 3 -> Broken "hit \{show force}"
  otherwise reject
}
```

## Clauses

A clause starts with its word, the first of a line. Their order is free.

| Clause | Meaning |
| - | - |
| `data { … }` | the fields every state shares; an expression reads them as `data.opened` |
| `initial Closed { … }` | the state the machine starts in, with a value for each field of `data` |
| `state A \| B Int` | the states with rules, each a constructor that may hold values |
| `terminal C` | the states no rule leaves |
| `event A \| B { … }` | what a caller may ask |
| `command A \| B Int` | the work a rule asks for |
| `completion A = X \| Y` | the results of command `A` |
| `reason A` | why a rule refuses |
| `on state + event …` | a rule |
| `otherwise reject` | required, the last word on a pair without a rule |
| `publish model` | another package may [read the rules](#reading-the-rules) |

`state`, `event`, `initial` and `otherwise reject` are required.

## Rules

One rule decides a state and an event. A second one for the same pair is an
error, also with another condition: use `if` in its expressions, or more
states. Both sides of the `+` are patterns, so a rule can name the values it
needs.

After `->` stands one of:

| Outcome | Next state |
| - | - |
| `Open { opened = 1 }` | another state; a field it leaves out keeps its value |
| `stay` or `stay { opened = 1 }` | the same state |
| `reject Stuck` | none, for this reason |

Each `emit` adds a command, in the order written. Conditions and values are
Flick expressions, checked where they stand. One that performs an effect is
`FLICK-E001`, as in any pure function.

`Int` wraps at its limits. Compare before you add: `count <= 4 - data.bytes`
refuses the largest `Int`, while `data.bytes + count <= 4` accepts it.

## What the block gives

| Name | Is |
| - | - |
| `Phase` | the states and the terminal states |
| `Event`, `Command`, `Reason` | the constructors of their clauses; `Never` without one |
| `State` | a state with its data |
| `initial : State` | where the machine starts |
| `View` | a record of `phase` and the fields of `data` |
| `observe : State -> View` | what others may see of a state |
| `step : State -> Event -> Decision State Command Reason` | the decision on an event |
| `model` | the machine [as a value](#a-machine-as-a-value) |
| `Path`, `paths` | [requests](#paths) from one state to another; without a rule that accepts an event there are none |

Expose `State` without `(..)`, as above. Another module then cannot make a
state the rules do not lead to, and reads one through `observe`.

`step` gives a `Machine.Decision`:

```flick
type Decision state command reason =
  | Accepted state (List command)
  | Rejected (Refusal reason)

type Refusal reason = Unhandled | GuardFailed | Terminal | Denied reason
```

`Accepted` proposes the next state. It takes effect when the program keeps it.
After `Rejected` the caller still has the old state, and no command to run.

| Refusal | When |
| - | - |
| `Terminal` | the state is terminal |
| `Unhandled` | no rule has this pair |
| `GuardFailed` | the condition of the rule is false |
| `Denied reason` | the rule says `reject reason` |

## A machine as a value

Code that knows a machine calls its `step`. Code written for any machine
takes a `Machine.Model`, and `model` is the one of the block:

```flick
module App.Lamp exposing (Task(..), in_app, toggled)

import Machine exposing (Decision(..), plugin machine)

machine Lamp {
  initial Off
  state Off | On
  event Toggle
  command Light Bool

  on Off + Toggle -> On emit Light true
  on On + Toggle -> Off emit Light false
  otherwise reject
}

/// The state after `event`, or the same one: for any machine.
sent : Machine.Model state event command reason view -> event -> state -> state
let sent machine event state =
  match Machine.step machine state event with
  | Accepted next _ -> next
  | Rejected _ -> state

toggled : View
let toggled = Machine.observe model (sent model Toggle (Machine.initial model))

/// The work of a program with a lamp in it.
type Task = Lit Command

let in_app = model |> Machine.map_command Lit |> Machine.map_view .phase
```

`map_command` makes the commands of a part cases of the program's own.
`map_view` shows less of a state; the decisions still read all of it.
`Machine.make` builds a model from functions written by hand. A tool that
checks machines reads the rules of a block, so it knows nothing of such a
model.

## Running the commands

`step` needs no service, and its type says so. The code that does the work
names the services it needs, so a caller sees where effects begin:

```flick
module App.Kept exposing (Journal, apply)

import Machine exposing (Decision(..))

service Journal =
  keep : view -> List command -> Unit

/// Decides an event and keeps the turn. A refused event keeps nothing.
apply :
  Machine.Model state event command reason view -> state -> event ->{Journal} state
let apply machine state event =
  match Machine.step machine state event with
  | Accepted next commands ->
    Journal.keep (Machine.observe machine next) commands
    next
  | Rejected _ -> state
```

Without `{Journal}` in its type, `apply` is `FLICK-E001`. The order of the
commands is that of the rule. A journal that is a database keeps the state and
the commands in one transaction and runs them after it, so a failure between
the two loses neither.

## Paths

`paths` has a request for each rule that accepts an event, named by its state
and its event. Two that would have one name, as `Foo + BarBaz` and
`FooBar + Baz`, are `foo__bar_baz` and `foo_bar__baz`. The type of a request
says where it leads, and `Machine.then_` joins only requests that meet:

```flick
module App.Upload exposing (publication, walked)

import Machine exposing (Walk(..), plugin machine)

machine Upload {
  data { bytes : Int }
  initial Writing { bytes = 0 }
  state Writing | Sealed
  terminal Published
  event Append { count : Int } | Seal | Publish

  on Writing + Append { count } when count > 0 && count <= 4 - data.bytes
    -> stay { bytes = data.bytes + count }
  on Writing + Seal when data.bytes > 0 -> Sealed
  on Sealed + Publish -> Published
  otherwise reject
}

publication : Int -> Path "Writing" "Published"
let publication count =
  paths.writing_append { count }
  |> Machine.then_ _ paths.writing_seal
  |> Machine.then_ _ paths.sealed_publish

walked : Int -> String
let walked count =
  match Machine.walk model (publication count) initial with
  | Reached state _ -> "published \{show (observe state).bytes} bytes"
  | Stopped state _ _ -> "stopped at \{show (observe state).bytes} bytes"
  | Elsewhere -> "not in Writing"
```

`Machine.then_ paths.sealed_publish paths.writing_seal` does not compile:
`"Writing"` is not `"Published"`.

A path is a plan and holds no state. Its type tells where it leads when every
condition holds, and `walk` finds out:

| `Machine.walk` gives | When |
| - | - |
| `Reached state commands` | the machine accepted each event |
| `Stopped state commands refusal` | it refused one: the state it was in then, and the commands asked for before |
| `Elsewhere` | the state is not the one the path starts from |

`walk` runs no command. Results of commands are not in `paths`, so no path
leads through a state that waits for one.

## Results of commands

An event is a request, and anyone may send one. That a command succeeded is
for the code that ran it to say. `completion` declares these results as
another type, `Completion`, which only `complete` takes:

```flick
module App.Saving exposing (Command(..), Event(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Saving {
  initial Editing
  state Editing | Writing
  terminal Saved
  event Save
  command Write
  completion Write = Written | Failed

  on Editing + Save -> Writing emit Write
  on Writing + Written -> Saved
  on Writing + Failed -> Editing
  otherwise reject
}
```

This module exposes neither `Completion` nor `complete`, so `step` is all
others can call: no event says `Written`. Keep the code that runs the commands
in the same module, or expose the two names to it.

## Reading the rules

`flick inspect App.Upload --emit machine` prints what the compiler reads of a
machine: its states, its events and, for each rule, the conditions, the new
data and the commands. Tools that draw or check a machine use this description,
so they never read the source themselves.

| Field | Holds |
| - | - |
| `graph` | the states, the events and a transition for each rule |
| `model` | the rules in full |
| `digest` | a hash of the machine and all the code it calls. It changes when a rule may decide otherwise, and stays for a comment or a move |
| `semantics` | the version of the meaning of `model` |
| `unsupported` | the first code the description cannot say, with its place |

A guard may call a function of the project, and the description holds what the
function computes. Some code has no description: a recursive function, a
function of a class such as `show`, a foreign one, and those of the library
built on them, as `List.any`. The machine runs the same. A tool then reports
that rule as unknown, never as correct. The digest is absent when the code
calls a foreign function.

The [interface](../iface/) of a package carries the graph and the digest. A
command, a completion or a reason that the module does not expose appears
without its name, as `_1`. The rules stay in the package, because they show the
code of guards. Write `publish model` in the block to let other packages
read them:

```flick
module Shop.Door exposing (Event(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Door {
  initial Closed
  state Closed | Open
  event Push

  on Closed + Push -> Open
  on Open + Push -> Closed
  otherwise reject
  publish model
}
```

## In an editor

In a block, completion offers its clauses, and in a rule the states, events,
commands and reasons that may stand there. After `data.` it offers the fields.
The hover of a state lists its rules and where they lead, and that of an event
the states that have a rule for it.

## Not in the block

States are flat: no state inside another, no entry or exit work, no timers and
no events a rule sends itself. The playground does not offer the package.
