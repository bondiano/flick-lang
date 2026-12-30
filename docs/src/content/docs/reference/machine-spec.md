---
title: "Specs of state machines"
---

A `spec` block says what a [state machine](../machine/) must do, apart from the
rules that make it do so. `flick spec test` runs its scenarios against those
rules, and `flick spec verify` searches for a state that breaks an `invariant`.
It reads the rules from the checked code, so it neither builds the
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

  invariant "byte budget" on state = state.bytes >= 0 && state.bytes <= 4

  invariant "bytes never go down" on before, event, after =
    after.bytes >= before.bytes

  invariant "all bytes are committed" on before, event, after, commands =
    match commands with
      | [Upload.Audit, Upload.Commit bytes] -> bytes == after.bytes
      | _ -> true

  explore bounded {
    max_depth 12
    event_domain Append.count = [1, 2]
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

## Invariants

`invariant "name" on state = condition` holds in the first state and in every
state after it. `invariant "name" on before, event, after = condition` holds of
every accepted input. A fourth name gets the commands of that step, as in
"all bytes are committed" above. `event` is `Machine.Spec.Event e` or
`Machine.Spec.Completion c`.

`flick spec verify` starts in the initial state and gives the machine every
input in every state it reaches, the nearest states first. It keeps apart two
states that `observe` shows alike. A completion is tried in every state, even
where the machine has asked for no such command. When an invariant does not
hold, the inputs that lead there are as few as can be:

```text
UploadRules in App.UploadRules
  bounded   byte budget
  FAIL      bytes never go down
        src/App/UploadRules.fl:28:3: does not hold in `Writing { bytes = 0 }`
        1. Append { count = 1 }: Writing { bytes = 0 } -> Writing { bytes = 1 }
        2. Append { count = 1 }: Writing { bytes = 1 } -> Writing { bytes = 0 }
  bounded   all bytes are committed
  20 states, 51 steps, the furthest state 5 from the start
  `Append.count` was only 1, 2

2 passed, 1 failed
```

| Answer | Means |
| - | - |
| `verified` | it holds: every input was tried in every state that can be reached |
| `bounded` | it holds up to `max_depth` and for the values of `event_domain`; nothing is known beyond them |
| `FAIL` | it does not hold, and the steps show where |
| `unknown` | the search was not complete, or came to code that [cannot be checked](#what-cannot-be-checked) |
| `error` | a limit makes no sense, as `max_states 0` |

`verified` and `bounded` pass. With `--require finite` only `verified` does.

`explore bounded` says how far to search:

| Line | Without it |
| - | - |
| `max_depth 12` | the search ends when no state is left |
| `max_states 5000` | 10000 states; with more, the answer is `unknown` |
| `event_domain Append.count = [1, 2]` | every value of the type, when there are at most 1000 |

A search finds all the values of `Bool`, `Unit` and of tuples, records and types
made of them, unless a type holds itself. A number, a string or a list needs
`event_domain`, which names a field of an event or a completion. A payload
without field names has no such name, so give it one: `Failed { code : Int }`.

## Numbers

The machine computes as the program does: its `Int` wraps at its limits. A
condition of a spec computes over all whole numbers. So
`state.count + 1 > state.count` always holds, and `state.count >= 0` fails when
the machine has added past the largest `Int`.

## Commands

| Command | Does |
| - | - |
| `flick spec test [names]` | runs the scenarios of the specs named, or of all in the project |
| `flick spec verify [names]` | searches for a state or a step that breaks an invariant |
| `flick spec replay <file>` | checks that what `verify --json` wrote is still so |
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

## Keeping what was found

`flick spec verify --json > found.json` writes a record of each invariant. The
exit code is the one of `verify`. A record has two parts:

- `claim` says what it is about: digests of the machine and of the condition,
  the version of their meaning, and what is assumed. Moving or renaming code
  keeps the digests. A change of a guard, of a helper or of the condition does
  not.
- `evidence` says what was done, by its `kind`:

| Kind | Has |
| - | - |
| `finite-graph` | the size and a digest of the states and steps, which are all there are |
| `bounded-search` | the same, with `max-depth` where it ended the search, and the values that `sampled` fields got |
| `counterexample` | each step with its number, input, transition, commands and the state before and after |
| `inconclusive`, `unsupported`, `error` | why nothing is known |

No field says that a check passed, since a file can say anything.
`flick spec replay found.json` compares the claims with the project as it is
and then does the checks again: it runs the steps of a counterexample, and
repeats a search. A record is `same`, or the command says what is not. A file of
another version, with an unknown field or with parts that contradict one another
is refused with exit code 2.

A search takes it that any outcome of any command may come in any state, as
`any-completion-any-time` says. A counterexample may need an outcome that never
comes there.

## In an editor

Completion offers the words that may stand at a place, and after `complete` the
commands that the scenario has named. Hover explains those words, and on an
event, a state or a command shows its type. Going to its definition opens the
machine. Completion does not offer the names of the machine.

## What cannot be checked

Some code has no [description](../machine/#reading-the-rules): a recursive
function, a function of a class, a foreign one and what the library builds on
them, as `List.any`. A scenario or an invariant that needs such code does not
pass. It says `cannot check`, with the call. No command runs that code to find
out. A rule with such code leaves every invariant `unknown`, unless the search
finds that it does not hold.

A function with a `@native` clause is read by its body in Flick. That the
clause does the same is a [promise](../ffi/) of
who wrote it.

A machine of a package needs `publish model` in its block. Without it the rules
stay in the package, and the command says so.
