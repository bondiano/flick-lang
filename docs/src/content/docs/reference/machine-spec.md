---
title: "Specs of state machines"
---

A `spec` block says what a [state machine](../machine/) must do, apart from the
rules that make it do so. `flick spec test` runs its scenarios against those
rules. It reads the rules from the checked code, so it neither builds the
program nor runs a command.

Import the head from `Machine.Spec` and the module of the machine. A name after
`for` is that module as this file calls it:

```flick
module App.UploadRules exposing (UploadRules)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec UploadRules for Upload {
  scenario "cannot publish before seal" {
    start
    send Append { count = 2 }
    send Publish expect rejected
    expect phase Writing
  }

  scenario "uncertain publication cannot be retried" {
    start
    send Append { count = 2 }
    send Seal
    send Publish
    expect commands [Audit, Commit 2 as first]
    complete first OutcomeUnknown
    send Publish expect rejected Unhandled
    expect phase Uncertain
    expect state.bytes == 2
  }
}
```

The module of the machine exposes what a spec names: `model`, `Event(..)`,
`Phase(..)`, and `Command(..)`, `Completion(..)` and `Reason(..)` where the
spec has them. Constructors of the machine need no module name in a spec.
Exposing `Completion(..)` gives nobody the right to report a result: only
`complete` takes one.

Write expectations from what the machine is for, not from its rules. A spec
copied from the rules agrees with them, right or wrong.

## Scenarios

A scenario starts with `start`, the initial state of the machine. Each line
after it is one step:

| Line | Passes when |
| - | - |
| `send Append { count = 2 }` | the machine accepts the event |
| `send Publish expect rejected` | it refuses the event for any reason |
| `send Publish expect rejected Unhandled` | it refuses it for this one: `Unhandled`, `GuardFailed`, `Terminal` or `(Denied reason)` |
| `complete first OutcomeUnknown` | it accepts this result of the command named `first`; `expect rejected` works here too |
| `expect commands [Audit, Commit 2 as first]` | the last input asked for exactly these commands, in this order |
| `expect phase Writing` | the machine is in this state |
| `expect state.bytes == 2` | the condition holds of what `observe` shows |

A refused input leaves the state as it was and asks for no command. The first
line that does not pass ends the scenario.

`as first` names a command, and `complete first` reports what became of it. The
result must be one that `completion` declares for that command. Once the machine
accepts a result and waits for no other, the command is settled. A second result
is a late one, and the scenario refuses it before the machine sees it, as
`expect rejected` can check.

## Numbers

The machine computes as the program does: its `Int` wraps at its limits. A
condition of a spec computes over all whole numbers. So
`state.count + 1 > state.count` always holds, and `state.count >= 0` fails when
the machine has added past the largest `Int`.

## Commands

| Command | Does |
| - | - |
| `flick spec test [names]` | runs the scenarios of the specs named, or of all in the project |
| `flick spec check [names]` | lists the code of the machines that cannot be checked, and runs nothing |

A scenario that does not pass shows its line and every input before it:

```text
UploadRules in App.UploadRules
  ok    cannot publish before seal
  FAIL  uncertain publication cannot be retried
        src/App/UploadRules.fl:21:5: expected the phase `Uncertain`, but it is `Publishing`
        1. Append { count = 2 }: Writing { bytes = 0 } -> Writing { bytes = 2 }
        2. Seal: Writing { bytes = 2 } -> Sealed { bytes = 2 }
        3. Publish: Sealed { bytes = 2 } -> Publishing { bytes = 2 }, emits [Audit, Commit 2]

1 passed, 1 failed
```

The exit code is 0 when all passed, 1 when something did not, and 2 when the
project does not compile or has no such spec.

## In an editor

Completion offers the words that may stand at a place, and after `complete` the
commands that the scenario has named. Hover explains those words, and on an
event, a state or a command shows its type. Going to its definition opens the
machine. Completion does not offer the names of the machine.

## What cannot be checked

Some code has no [description](../machine/#reading-the-rules): a recursive
function, a function of a class, a foreign one and what the library builds on
them, as `List.any`. A scenario that needs such code does not pass. It says
`cannot check`, with the call. Neither command runs that code to find out.

A function with a `@native` clause is read by its body in Flick. That the
clause does the same is a [promise](../ffi/) of
who wrote it.

A machine of a package needs `publish model` in its block. Without it the rules
stay in the package, and the command says so.
