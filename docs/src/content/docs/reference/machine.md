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
| `state A \| B Int` | the states with rules, each a constructor that may hold values, or [other states](#states-inside-states) |
| `terminal C` | the states no rule leaves |
| `event A \| B { … }` | what a caller may ask |
| `command A \| B Int` | the work a rule asks for |
| `completion A = X \| Y` | the results of command `A` |
| `reason A` | why a rule refuses |
| `on state + event …` | a rule |
| `internal A`, `limits { … }` | [events the machine tells itself](#events-the-machine-tells-itself), and how many |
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
| `chart` | the rules one by one, for [`explain`](#why-a-decision); no other module can call them |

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
A release build takes such a model apart where it is known: `Machine.step
in_app state event` is a call of the `step` of the block, whose commands are
then changed, and with a known event only the rules of that event are left. The
block has to export its `step` for that.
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

## States inside states

States that treat some events alike can stand inside one state, which has the
rules for these events:

```flick
module App.Player exposing (Event(..), On(..), Phase(..), State, initial, observe, step)

import Machine exposing (plugin machine)

machine Player {
  initial Off
  event Power | Press | Eject
  command Spin | Halt
  reason Busy

  state Off | On {
    initial Paused
    state Paused
    state Playing {
      entry emit Spin
      exit emit Halt
    }
    on Power -> Off
    on Paused + Press -> Playing
    on Playing + Press -> Paused
    on Playing + Eject -> reject Busy
  }
  on Off + Power -> On
  otherwise reject
}
```

`Phase` is `Off | On On` here, and the type `On` is `Paused | Playing`, so
`On Playing` is a state of the machine. No two states of a machine have one
name, at any depth, so a rule needs no path.

| In the block | Means |
| - | - |
| `state On { … }` | a state with others inside. Its braces take `initial`, `state`, `on`, `entry` and `exit` |
| `initial Paused` in the braces | the state that is entered with `On`. Required, and without `data` |
| `on Power -> …` in the braces | a rule of `On` itself |
| `-> On` | enters `On`, then its `initial` state |
| `stay` | keeps the state inside too, also in a rule of the state around |
| `reenter Playing` | leaves `Playing` and enters it again |
| `entry emit Spin`, `exit emit Halt` | the work of each entry and of leaving |

The rules of the innermost state are asked first. When it has no rule for the
event, or the condition of its rule is false, the state around is asked.
`reject` is an answer, so it ends the search: `Eject` is `Denied Busy` in
`Playing`, whatever `On` says. When no rule accepts, the refusal is
`GuardFailed` if a condition was false, and `Unhandled` if not.

The commands come in this order: those of `exit` from the inside out, those of
the rule, those of `entry` from the outside in. `exit` reads `data` as it was
before the rule, and `entry` as it is after it.

`-> On` in a rule of `On` is an error, since it does not say whether `On` is
left: write `stay` or `reenter On`. So is `-> Playing` in a rule of `Playing`
when that state has work on `entry` or `exit`. A rule of `On` may lead to
`Playing` also when `Playing` is active. Nothing is left then, and no work runs.

A machine whose first state has work on `entry` gives `start`, a record of
`state` and `commands`, in place of `initial`. `Machine.start model` gives it for
any machine.

A machine with any of this has no [`paths`](#paths).

### Events the machine tells itself

A rule can `raise` an event that `internal` declares. No caller can send it:

```flick
module App.Editor exposing (
  Command(..),
  Event(..),
  Open(..),
  Phase(..),
  State,
  observe,
  start,
  step,
)

import Machine exposing (plugin machine)

machine Editor {
  limits { queue = 2; microsteps = 3 }
  initial Open
  terminal Closed
  event Close { force : Bool } | Refresh
  internal Save | Notify
  command Stop | Flush | Start | Saved | Notified

  state Open {
    initial Dirty
    state Dirty {
      entry emit Start
      exit emit Stop
    }
    on Dirty + Close { force } when force -> Closed
    on Dirty + Refresh -> reenter Dirty emit Flush
  }
  on Open + Close { force = _ } -> stay raise Save raise Notify
  on Open + Save -> stay emit Saved
  on Open + Notify -> stay emit Notified
  otherwise reject
}
```

An internal event waits in a queue. `step` takes them one after another before
it answers, those raised first and then those that they raise. The caller gets
the last state and the commands of all these rules, and never sees a state in
between:

| Event | State | Commands |
| - | - | - |
| the start | `Open Dirty` | `[Start]` |
| `Close { force = false }` | `Open Dirty` | `[Saved, Notified]` |
| `Refresh` | `Open Dirty` | `[Stop, Flush, Start]` |
| `Close { force = true }` | `Closed` | `[Stop]` |

`limits` is required with `internal`. `queue` is how many events may wait, and
`microsteps` how many rules one event may take, its own included. Both are from
1 to 100.

One event may still come to no answer:

| `Machine.Fault` | When |
| - | - |
| `QueueFull` | more events wait than `queue` |
| `EventRefused` | no rule accepts an internal event |
| `StepsExceeded` | an event still waits after `microsteps` rules |

There is no new state then and no command, and the caller keeps the state it
has. The block gives `step` only when no event can end so, whatever the
conditions say. In any other machine the functions are `try_step` and
`try_complete`, which give a `Result Machine.Fault (Decision State Command
Reason)`. In `model`, and so in a [spec](../machine-spec/#scenarios), a reason
is `Machine.Because Pending`, and a fault `Machine.Unsettled Machine.QueueFull`.
A start that may not come to an end does not compile.

`flick spec verify` [looks for such an event](../machine-spec/#internal-events) and
shows the rules that go round in a circle.

### Compared with SCXML

One step follows the order of the
[SCXML algorithm](https://www.w3.org/TR/scxml/#AlgorithmforSCXMLInterpretation).
These things differ:

| SCXML | Here |
| - | - |
| drops an event without a transition | refuses one of a caller, with a reason. An internal one is a `Fault` |
| may take internal events for ever | has `limits` |
| takes the first of two transitions for one event | a second rule for a state and an event is an error |
| leaves and enters the state when a transition leads to the active one | `stay` or `reenter` says which |
| runs actions one by one, each on the data that the last one left | names commands, and reads all new values from the data before the rule |
| has parallel regions, history, `after`, `invoke`, `onDone` and transitions without an event | refuses each by its name |

## Reading the rules

`flick inspect App.Upload --emit machine` prints what the compiler reads of a
machine: its states, its events and, for each rule, the conditions, the new
data and the commands. Tools that draw or check a machine use this description,
so they never read the source themselves.

| Field | Holds |
| - | - |
| `graph` | the name of the block, the states, the inputs, the commands, the reasons, `rules` as the block has them, and `transitions`. It has a `version` |
| `model` | the rules in full |
| `source` | the file with its SHA-256, and the places of the states, rules and conditions in it, as the language server protocol counts them |
| `digest` | a hash of the machine and all the code it calls. It changes when a rule may decide otherwise, and stays for a comment or a move |
| `semantics` | the version of the meaning of `model` |
| `unsupported` | the first code the description cannot say, with its place |

The graph names a state inside another by its path, `Open.Dirty`. `rules` has
each rule once, with what it asks for itself, and `states` the work on `entry`
and `exit`. `transitions` has one for each innermost state and event, with the
commands of all the rules that the event takes. An `id` is the state and the
event, `Open.Dirty+Close`: it stays when the block is laid out anew, and changes
with either name.

A guard may call a function of the project, and the description holds what the
function computes, with the calls of services and the errors that a `try` in it
answers. Functions such as `List.any` are read where the list has a known length,
of up to about 30 items, and where the function they are given neither calls a
service nor fails. Some code has no description: a function of a class such as `show`, a
foreign one and those of the library built on it, as `String.length`, and a
function that calls itself with nothing known that changes from call to call.
The machine runs the same. A tool then reports that rule as unknown, never as
correct. The digest is absent when the code calls such a foreign function.

The [interface](../iface/) of a package carries the graph and the digest. A
state inside another, a command, a completion or a reason that the module does
not expose appears without its name, as `_1`, its place among the others: export `Open(..)` beside
`Phase(..)` to show `Open.Dirty`. The rules stay in the package, because they
show the code of guards. Write `publish model` in the block to let other
packages read them:

```flick
module Shop.Door exposing (Event(..), Phase(..), State, chart, initial, observe, step)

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

## Why a decision

`Machine.Inspect.explain` decides an event as `step` does and tells how. It
takes `chart`, which the block of every machine gives:

```flick
module Shop.Why exposing (why)

import List
import Machine.Inspect exposing (explain)
import Shop.Door exposing (Event, State, chart)
import String

/// The states that an event was offered to, and what the rule of each said.
why : State -> Event -> String
let why state event =
  let looked = List.flat_map .looked (explain chart state event).steps
  String.join "\n" (List.map (fun one -> "\{one.state}: \{show one.answer}") looked)
```

`steps` has the event and then each internal one it raised. In each, `looked`
has the active states from the inside out:

| Answer | Means |
| - | - |
| `Taken`, `Refused` | the rule of this state decided |
| `ConditionFailed` | its condition did not hold |
| `NoRule` | it has no rule for this event |
| `OtherValue` | it has rules, but for other values of the event |
| `NotAsked` | a state inside had decided |

`decided` is the decision or the `Fault`. `explain_outcome` does the same for
the result of a command. Each condition runs once, as it does in `step`. The JS
of the module has the code of `chart` marked as pure, so a bundler drops it from
a program that does not use it.

## In an editor

In a block, completion offers its clauses, and in a rule the states, events,
commands and reasons that may stand there. After `data.` it offers the fields.
The hover of a state lists its rules and where they lead, and that of an event
the states that have a rule for it. In the braces of a state it offers the
clauses that may stand there.

### The chart of a machine

The [playground](/play/) draws the machine of its editor in the **Machine**
tab, and VS Code does so with **Flick: Show Statechart**. Both draw what
[`flick inspect`](#reading-the-rules) reads from the checked program, so the
chart shows every rule that a block became, and no value of a running one.

A box is a state, with the states inside it, and an arrow is a rule. Pick
either to see its place in the source. When the cursor enters a rule or a
state, the chart picks it. For a picked rule the view tells the commands it asks
for and, for each state it applies to, where it leads.

| Action | How |
| - | - |
| go from one item to the next | arrow keys |
| pick an item | Enter, Space or a click |
| pick nothing | Escape |
| zoom, fit the whole chart | `+`, `-`, `0`; the wheel with Ctrl; two fingers |
| move the chart | drag it, or turn the wheel |
| hide what is inside a state | the sign in its corner |
| see only what a state or a rule touches | **Neighbours** |

The list beside the chart, or below it in a narrow pane, holds all the rules in
words. An edit makes the chart pale until the next answer. If this file or
another one of the project has errors, the last chart without them stays, and a
line above it says so. A machine that the file imports is drawn too, but has no
place in the source to go to.

### Leading a machine by hand

**Simulate** opens a panel under the chart that runs the machine. It asks
nobody: a command is shown and never carried out, so there is no server to
start and nothing to undo.

Choose an event, fill in what it holds and send it. The panel then shows:

- whether the machine accepted the input, refused it or came to a fault, and
  why. A refusal and a fault leave the state as it was;
- the state and its data, with what changed, and the commands in their order;
- which states were asked for a rule, from the inner one out, and which
  condition did not hold;
- for a chart with states inside states, the exits, the rule and the entries,
  and the internal events that still wait.

A completion is no event, so it is not in the list of events. Every command that
may have an outcome is listed under **Outcomes of commands**. An outcome for a
command that had one already never reaches the machine, as in
[a program](#results-of-commands).

The history holds every input of the run. Pick one to look at the state after
it. An input that you give there starts another run beside the first, so you can
compare what comes of `Cancel` with what comes of `CommitConfirmed`. **Into the
step** goes through the parts of a step, and the buttons after **On to the
next** stop at a refusal, a fault, a terminal state or the picked rule.

After an edit the same inputs are given to the machine as it is now. If one of
them no longer fits, the run ends before it and the panel says so. A run has at
most 5000 inputs, and fewer when the state grows to megabytes.

A type that hides its constructors cannot be filled in, and `_` stands for its
values. A machine that the file imports runs only if its block has `publish
model` and its module exposes every name that the chart shows.

**Scenario for a spec** writes the run down for a
[`spec` block](../machine-spec/#scenarios). It says what the machine did, not
what it should do: correct the expectations before you keep it. The module of
the spec has to import the constructors inside the inputs, and `Machine` if the
run has a fault.

### Going through a result or a recorded run

**Open a result or a trace…** in the same panel reads what
`flick spec verify --json` or `flick spec trace --json`
[wrote](../machine-spec/#keeping-what-was-found), or the
[record of a run](../machine-spec/#comparing-a-recorded-run) itself. In VS Code
**Flick: Open Result in Statechart** does it
[in one step](../machine-spec/#opening-what-was-found-on-the-chart). The file
stays on your computer, and the program that ran is not needed. The machine in
the editor gets the inputs of the file, and the panel shows:

- what the file claims, with the bounds of a search and all that it takes as
  given;
- whether that is so of this program. Either it was checked again here, or only
  the file says so, or the machine, the system or the condition is another one
  now;
- the first step where the machine does something else than the file says. The
  history marks such steps with `≠`, and the panel opens at the first one, or else
  at the step that breaks the condition;
- for each step the input, the answer, the state, the commands and the names of
  their attempts as the file has them, beside those of the machine now.

A record that has a gap, no end or values left out is never called whole, and
the panel names the line where the check ends. After a gap nobody knows the
state, so the machine is not led further, and only the file tells of the rest. A
record that is too long for a run in the panel, or whose states are too large
for it, is compared up to there, while `flick spec trace` checks all of it.
`flick spec replay` does the same for a result whose states are too large.

The file has to be about a machine of the file in the editor or of a module that
it imports. A value of a type that hides its constructors is compared like any
other, and the machine still shows `_` for it.

A counterexample to a `temporal` condition says which steps repeat, or that
nothing more happens, and why each `fairness` clause is kept. If a spec is about
[a system](../machine-spec/#a-machine-among-others), **Runs on** gives the same
inputs to another one with the same actions. The run that breaks a faulty client
then shows where the right one goes another way.

An event that you send starts a run by hand from that step, and the file stays
beside it. The playground has no module for a `spec`, so it checks a recorded
run again, but not a result of `verify`: open that in
[an editor](../editor/#statechart).

### Following a running program

A program can tell what its machines do while it runs. It gives the lines of a
[record](../machine-spec/#comparing-a-recorded-run) to a `Machine.Live.Feed`
instead of a file, and a reader who has the key asks for them:

```flick
module App.Watch exposing (feed, open_shop, routes)

import Http.Method
import Http.Router
import Http.ServerError
import Http.ServerRequest
import Http.ServerResponse
import Machine.Live as Live exposing (Feed)
import Redacted

/// `run` is a name that no other start of the program has.
feed : String ->{Alloc} Feed
let feed run = Live.make { run; lines = 1000; machines = 20; values = false }

/// Nobody can read before this, and nobody after `Live.close`.
open_shop : String -> Feed ->{State} Unit
let open_shop key feed = Live.open_ (Redacted.make key) feed

/// The feed opens no port. This is the route for it.
routes : Feed -> Http.Router.Route {State, Async} {Http.ServerError.HttpServerError}
let routes feed =
  Http.Router.route (Some Http.Method.POST) "/machines" (fun request ->
    Http.ServerResponse.text (Live.answer (Http.ServerRequest.text request) feed) {
      ...Http.ServerResponse.defaults
      contentType = Some "application/json"
    }
  )
```

`Live.follow { name; start } feed` adds a machine, where `start` is what
`Trace.start` gives. `Live.tell line followed` adds a line of it, and
`Live.finish` ends its record. Tell a line where the program does the thing: a
`Turn` once the new state is stored, an `Undone` for a decision that was not, a
`Sent` before the command runs.

**Follow a running program…** in the simulator takes the address and the key.
It lists the machines with their states. Choose one, and the chart goes on with
it: each new step is checked against the machine in the editor, as in
[a recorded run](#going-through-a-result-or-a-recorded-run), and the first
difference is marked at once. Go back in the history to look at an earlier step.
The program goes on, and **To the newest step** returns to it. **Copy the
record** gives the text of the file. After **Stop following**, **Follow** with
the same address goes on from the last line that you have.

The view tells apart:

- a command that the machine asked for, one that the program began to run, with
  the name of the attempt, and one whose outcome is in the record. That a
  command was asked for or sent does not show that it had an effect;
- a decision that was stored, and one that was not, with the reason;
- an outcome that the machine got, and one that came too late for it.

The reader only looks:

- Nothing that it sends reaches a machine, and an input that you give in the
  panel stays there.
- The program never waits for a reader. The feed keeps the last `lines` lines.
  Whoever asks too late sees a gap in the record, and the check ends before it.
  The list still has the present state of each machine.
- The view asks only while the panel shows the program. Close the simulator or
  open another tab of the result in the playground, and it waits: what the feed
  drops until you are back is a gap.
- With `values = false` no value leaves the program, and neither does the reason
  of an `Undone` or a `Redacted`, which may have one in it. The reader sees the
  turns, the names of the attempts and the reasons of a gap. With `true` all
  that the lines show can be read, so leave out what is secret as `Redacted`.
- The key goes over the network. The view asks only this computer over `http`,
  and any other one over `https`. A reader with a wrong key, or after
  `Live.close`, is told the same.

A program that does not import `Machine.Live` has none of it. One that does pays
for each line, also when nobody reads. The panel follows one program at a time,
does not know which machine started another one, and keeps at most 20,000 lines
of each. It checks the first 5000 inputs of a machine. In the playground the
browser may ask whether the page may reach your computer, and the program has to
allow it with the header `access-control-allow-origin`. In an editor the
language extension asks, on the computer where the project is.

[`examples/watched-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/watched-upload)
runs two uploads at a time, with a conflict, a failed commit, a second attempt
and a late answer.

### Stopping a program at a step

**Debug** runs a program that you control. It stops at each step of the machine
in the chart: before a rule decides it, and once more when it is decided. All of
the program waits at a stop, and then goes on from there. Nothing is done twice
to show it to you, and nothing can be taken back.

In the [playground](/play/) the program of the editor runs on the VM in the
page. Put this one there and open **Machine**, then **Debug**:

```flick
module Main exposing (main)

import Host
import Machine exposing (Decision(..), plugin machine)
import Platform

machine Upload {
  limits { queue = 1; microsteps = 2 }
  data { bytes : Int }
  initial Active { bytes = 0 }

  event Append { count : Int } | Report | Publish | Cancel
  internal Log
  command Logged Int | Commit Int
  reason Pending

  state Active {
    initial Writing
    state Writing
    state Publishing

    on Report -> stay raise Log
    on Log -> stay emit Logged data.bytes
    on Writing + Append { count } -> stay { bytes = data.bytes + count }
    on Writing + Publish -> Publishing emit Commit data.bytes
    on Publishing + Cancel -> reject Pending
  }
  otherwise reject
}

take : State -> Event ->{Host.Console} State
let take state event =
  match step state event with
  | Accepted next commands ->
    Platform.stdout_line "\{show (List.length commands)} commands"
    next
  | Rejected _ ->
    Platform.stdout_line "refused"
    state

main : Unit ->{Host.Console} Unit
let main () =
  let events = [Append { count = 2 }, Report, Publish, Cancel]
  let _ = List.fold_effect take initial events
  ()
```

| Press | The program stops |
| - | - |
| **Start the program** | before `Append { count = 2 }`, in `Active Writing` with `{ bytes = 0 }` |
| the rule `Report` in the chart, then **picked rule** | after `Report`. `Writing` has no rule for it, so the state around answered and raised `Log` |
| **Next stop** | before `Log`: an internal event is a step of its own |
| **Next stop** | after it, with the command `Logged 2`, which the program has not got yet |
| **refusal** | after `Cancel`: `Denied Pending`, and the state stays `Active Publishing` |
| **Next stop** | no more: the program has ended, and it printed what it prints without a stop |

**Next input** passes the internal events and the decisions, and stops before
the next event or completion. With **end** the program runs without another
stop. The list under the step has the last 100 decisions, and the chart marks
the state and the rule of the present one.

At the stop after a step the program has the decision, but has not stored the
new state or sent a command. A stop belongs to the `machine` block and not to
one upload: a program with several of them stops at the steps of each.

After an edit the program that runs is still the old one. The panel says so and
marks no rule until you start it again. The playground runs a program of one
file, on the packages that the [REPL](../repl/) of the site has.

In VS Code the panel connects to a program that runs already. Start it with
control allowed and give **Address** the line that it prints:

```text
$ flick run --target vm --attach
[flick-attach] listening on unix:///run/user/1000/flick/attach-4711-1.sock
```

With `--attach 127.0.0.1:0` it listens on a port and prints the file of its
token as well. The program has one controller at a time, the panel or a
[REPL](../repl/#stopping-a-running-program), and another one is refused. While
it is paused a server answers no request and its clock goes on. **Pause** stops
it where it is, also between two steps. The program runs on without stops after
**Let it run on**, when the panel closes, and when a pause gets no command for
five minutes.

A program built for JavaScript or Go cannot be stopped. There
[follow it](#following-a-running-program): that only reads.

## Not in the block

There are no timers, no regions that are active side by side, no history and no
rules without an event. Ask for a timer with `emit`, and take its end as an
event.
