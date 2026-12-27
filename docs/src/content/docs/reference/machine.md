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
| `observe` | a record of `phase` and the fields of `data` |
| `step : State -> Event -> Decision State Command Reason` | the decision on an event |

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

## Not in the block

States are flat: no state inside another, no entry or exit work, no timers and
no events a rule sends itself. The playground does not offer the package.
