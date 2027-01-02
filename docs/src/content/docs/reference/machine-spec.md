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
`complete` takes one. The `model` must be the one that the block gives: another
made from it, as with `Machine.map_view`, has no rules to read.

Write expectations from what the machine is for, not from its rules. A spec
copied from the rules agrees with them, right or wrong.

## Scenarios

A scenario starts with `start`, the initial state of the machine. Each line
after it is one step:

| Line | Passes when |
| - | - |
| `send Append { count = 2 }` | the machine accepts the event |
| `send Publish expect rejected` | it refuses the event for any reason |
| `send Publish expect rejected Unhandled` | it refuses it for this one: `Unhandled`, `GuardFailed`, `Terminal` or `(Denied reason)`. A machine with [`try_step`](../machine/#events-the-machine-tells-itself) has `(Denied (Machine.Because reason))` |
| `complete first OutcomeUnknown` | it accepts this result of the command named `first`; `expect rejected` works here too |
| `expect commands [Audit, Commit 2 as first]` | the last input asked for exactly these commands, in this order |
| `expect phase Writing` | the machine is in this state. One [inside another](../machine/#states-inside-states) is named by its path, `Open.Dirty` |
| `expect state.bytes == 2` | the condition holds of what `observe` shows |

A refused input leaves the state as it was and asks for no command. The first
line that does not pass ends the scenario.

When a module and a state have one name, the name of the module comes first:
in a spec for the machine of `App.Open`, imported as `Open`, the state
`Open.Dirty` is `Open.Open.Dirty`.

`as first` names a command, and `complete first` reports what became of it. The
result must be one that `completion` declares for that command. The command is
settled once the machine has accepted a result of it and waits for no other.
A step that asks for the same command again settles it too, if that very step
accepted a result of it, or if the state before took none. A result of a settled
command is a late one, and the scenario refuses it before the machine sees it,
as `expect rejected` can check.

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
  assumed: any outcome of any command may come in any state

2 passed, 1 failed
```

| Answer | Means |
| - | - |
| `verified` | it holds: every input was tried in every state that can be reached |
| `bounded` | it holds up to `max_depth` and for the values of `event_domain`; nothing is known beyond them |
| `FAIL` | it does not hold, and the steps show where |
| `unknown` | the search was not complete, or came to code that [cannot be checked](#what-cannot-be-checked) |
| `error` | a limit makes no sense, as `max_states 0` |

`verified` and `bounded` pass. With `--require finite` only `verified` does. An
invariant can also be [proved for every run](#proving-it-for-every-run).

`explore bounded` says how far to search:

| Line | Without it |
| - | - |
| `max_depth 12` | the search ends when no state is left |
| `max_states 5000` | 10000 states; with more, or with states too large to keep them all, the answer is `unknown` |
| `event_domain Append.count = [1, 2]` | every value of the type, when there are at most 1000 |

A search finds all the values of `Bool`, `Unit` and of tuples, records and types
made of them, unless a type holds itself. A number, a string or a list needs
`event_domain`, which names a field of an event or a completion. A payload
without field names has no such name, so give it one: `Failed { code : Int }`.

The search also tries constructors that a type hides from other modules, so a
`FAIL` may show a value that no code can make. Name the real ones in
`event_domain`. It needs one too for a [GADT](../gadts/), whose constructors do
not all fit each type.

### Internal events

A machine may [tell itself events](../machine/#events-the-machine-tells-itself).
A step then shows each rule that it took under the input:

```text
2. Close { force = false }: Open.Dirty -> Open.Dirty, emits [Saved, Notified]
     Close { force = false }: Open.Dirty, waiting [Save, Notify]
     Save: Open.Dirty, emits [Saved], waiting [Notify]
     Notify: Open.Dirty, emits [Notified]
```

`verify` adds the condition `internal events settle` to a spec of such a machine:
no input that was tried ends in a `Machine.Fault`. Here `Notify` raises itself:

```text
Rules in App.Rules
  FAIL      internal events settle
        src/App/Editor.fl:6:1: `Close { force = false }` in `Open.Dirty` runs the same rules for ever
        then `Close { force = false }`:
             Close { force = false }: Open.Dirty, waiting [Save, Notify]
             Save: Open.Dirty, emits [Saved], waiting [Notify]
             Notify: Open.Dirty, waiting [Notify]
        and 3 again and again
```

Rules go round in a circle when the state and the waiting events come back. An
input that only ran out of `microsteps` says so, since more of them might do. A
policy names the condition as any other. It is not asked with an `adapter`: a
system gets the `Fault` and says what it does then.

## A machine among others

A machine decides one input at a time. What reaches it, and when, is up to the
parts around it: an answer may come late, twice or never. `Machine.System` puts a
machine and those parts together. Each thing that may happen next is an action,
and `step` says what it does to all of them:

```flick
module App.Line exposing (Action(..), Note(..), line, sealed)

import App.Upload as Upload exposing (Completion(..), Phase(..))
import Machine exposing (Decision(..), Refusal(..))
import Machine.System as System exposing (System)

/// The client publishes, the answer to it arrives, or an old one does again.
type Action = Publish | Refused | Repeated

type Note = Sent Int | Stale Int

type alias World = { client : Upload.State; issued : Int; copy : Bool }

step : World -> Action -> Decision World Note Unit
let step world action =
  match action with
  | Publish ->
    match Upload.step world.client Upload.Publish with
    | Accepted client _ when world.issued < 2 ->
      Accepted { client; issued = world.issued + 1; copy = world.copy } [Sent (world.issued + 1)]
    | _ -> Rejected Unhandled
  | Refused ->
    match Upload.complete world.client CommitRejected with
    | Accepted client _ -> Accepted { ...world; client; copy = world.issued == 1 } []
    | Rejected _ -> Rejected Unhandled
  // the answer is of the first attempt, and the client looks at that
  | Repeated when world.copy -> Accepted { ...world; copy = false } [Stale 1]
  | Repeated -> Rejected Unhandled

sealed : Upload.State
let sealed =
  match Upload.step Upload.initial (Upload.Append { count = 2 }) with
  | Accepted full _ ->
    match Upload.step full Upload.Seal with
    | Accepted next _ -> next
    | Rejected _ -> full
  | Rejected _ -> Upload.initial

line : System World Action Note Unit { phase : Phase; issued : Int }
let line =
  System.make {
    initial = { client = sealed; issued = 0; copy = false }
    step
    observe = fun world -> {
      phase = (Upload.observe world.client).phase
      issued = world.issued
    }
    done = (_.issued == 2)
  }
```

`step` calls the `step` and `complete` of the machine's own module, so the rules
are not written twice. It refuses an action that cannot happen now. What else an
action did, such as an answer that nobody wanted, goes into its commands. `done`
holds in a state where nothing more has to happen.

`adapter` names the system in a spec. It is the first clause:

```flick
module App.LineRules exposing (LineRules)

import App.Line as Line
import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec LineRules for Upload {
  adapter Line.line

  scenario "a copy of the first answer" {
    start
    send Publish
    send Refused
    send Publish
    send Repeated
    expect commands [Stale 1]
    expect phase Publishing
  }

  invariant "two attempts" on state = state.issued <= 2
}
```

| In the spec | Is of |
| - | - |
| `send`, `expect commands`, `Denied reason`, `event_domain` | the system: its actions, commands and reasons |
| `expect phase` | the machine. `observe` of the system shows its `phase` |
| `state`, `before`, `after` | what the system shows |

`complete` has no place there: an outcome of a command is an action of the
system. `flick spec verify` gives each action in each state, so it tries every
order in which they can happen, and checks one property more. `no deadlock` fails
where `done` does not hold and no action leads to another state. An action that
is taken but changes nothing does not count.

A search says nothing of what the system leaves out. An action that you did not
write, as the loss of a message, is not tried. A channel with room for two
messages is a rule of the system: at its limit an action is refused. `max_states`
is a limit of the search, and the answer is then `unknown`.

[`examples/verified-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/verified-upload)
has a client that keeps its promise in 26 states, and one that takes an answer to
an earlier attempt and breaks it after five actions.

### A client that calls a service

The client of a program asks for the answer: it calls a service. A `try` gives
the call the answer that an action brings, so a check goes through the code that
the program runs:

```flick
module App.Client exposing (Packet(..), Taken(..), Wire, admit, taken)

import App.Upload as Upload exposing (Completion(..))

/// An answer with the attempt that it is of.
type Packet = Packet Int Completion

type Taken = Old Int | Fresh Completion

service Wire =
  receive : Unit -> Packet

/// The client of the program: it waits for an answer and looks whose it is.
admit : Int ->{Wire} Taken
let admit issued =
  let (Packet attempt completion) = Wire.receive ()
  if attempt == issued then Fresh completion else Old attempt

/// What it does when this packet comes.
taken : Int -> Packet -> Taken
let taken issued packet =
  try admit issued with
  | Wire.receive () -> packet
```

`step` of the system decides by `taken world.issued (Packet 1 CommitRejected)`.
The operation does not wait: with `Async` in its type `taken` would not be pure,
and a check reads no code that waits. So a program waits for a packet first and
then calls `taken` with it, or gives `Wire` a handler of its own that has the
packet already. A check never runs that one.

A call is read when a `try` or a `provide` around it answers, in this function or
in one that called it. An arm may call the service of a handler further out. An
error goes to the arm that takes it, as in the program. A check says
`cannot check` at a call of a `control` operation, and where an error comes in one
branch of a condition that is not known.

### A model of a service

There the action brings the answer along. A model says what the service does by
itself: what a call gets, what the call leaves behind and what may happen later.
It is a value of `Machine.Service`, so a package can give one for its service:

```flick
module App.Answers exposing (Answers, Choice(..), Kept, answers)

import List
import Machine.Service as Service exposing (Change, Model(..), Reply)

/// The answers on their way to the client, and those that it can read.
type alias Kept packet = { coming : List packet; here : List packet; copies : Int }

/// What may happen by itself: the next answer arrives, or a copy of it does.
type Choice = Arrive | Repeat

type alias Answers packet note =
  Model
    (Kept packet)
    {
      receive : Kept packet -> Unit -> (Change (Kept packet) note, Reply (Errors none) packet)
    }
    Choice
    note
    { unread : Int }
    {}

/// So many copies come in all.
answers : { copies : Int } -> Answers packet note
let answers { copies } =
  Model {
    initial = { coming = []; here = []; copies }
    operations = {
      receive = fun kept () ->
        match kept.here with
        | [first, ...rest] -> Service.returns { ...kept; here = rest } first
        | [] -> Service.waits kept
    }
    happen = fun kept choice ->
      match (choice, kept.coming) with
      | (Arrive, [first, ...rest]) ->
        Some { state = { ...kept; coming = rest; here = kept.here ++ [first] }; notes = [] }
      | (Repeat, [first, ..._]) when kept.copies > 0 ->
        let state = { ...kept; here = kept.here ++ [first]; copies = kept.copies - 1 }
        Some { state; notes = [] }
      | _ -> None
    observe = ({ unread = List.length _.here })
    actions = {}
  }
```

A call returns, fails with an error of the operation, or waits. A choice that
cannot happen now is `None`. Give each choice a limit that the state holds, as
`copies` here: without one there is always another state to go to, and the search
[ends at its limit](#invariants).

`Service.run` runs a step of the client, and `Service.ask` answers its calls by
the operations of a model:

```flick
module App.Reading exposing (Note(..), read)

import App.Answers exposing (Answers, Kept)
import App.Client as Client exposing (Packet, Taken, Wire)
import Machine.Service as Service exposing (Model(..), Ran, Session)

type Note = Sent Int | Stale Int

/// One step of the client: it waits for an answer and looks whose it is.
read : Answers Packet Note -> Int -> Session (Kept Packet) -> Ran (Kept Packet) Note Taken
let read (Model { operations }) issued session =
  Service.run session (fun calls ->
    provide Wire ({ receive = Service.ask calls operations.receive }) { Client.admit issued }
  )
```

The world of the system holds the session, which begins as `Service.start model`:

| Action of the system | What `step` does |
| - | - |
| `Read` | `read model world.issued world.wire`. `session` of the answer is the next one. `result` is `None` when the client waits |
| `Wire Choice` | `Service.happen model world.wire choice`, or a refusal where that is `None` |

The search finds the values of `Choice` by itself and tries them in every state.
`send Wire Answers.Repeat` in a scenario takes one of them.

- A client may wait in the middle of a step, after calls that were answered. The
  session remembers the state at each of them. The step then starts anew, gets
  the same answers up to that place, and nothing happens twice. Two sessions
  that show the same in `observe` are still two states when they go on in
  different ways.
- These answers are of one client. When a second one calls the same service while
  the first waits, give each a `before` of its own beside the same `now`:
  `{ now = service.now; before = mine }`.
- For two services in one step, keep the states of both in one record.
  `Service.operation_at` and `Service.choice_at` take an operation and a choice
  of one of them to its field. Services of one kind have a field each, so
  neither answers for the other.
- An error of an operation goes to the `try` around the `provide`. A `try` inside
  the client does not see it, unlike with a [layer](../services/#layers-and-provide).
- The same choices give the same results on every target, in a test as well as in
  a check, and the service itself is never called.
- A claim depends on the code of the model as on that of the system, also when
  the model is of a package. Nothing compares it with the real service: that it
  does the same is a promise of who wrote it.

A call that nothing answers says `cannot check`, and so do the claims that need
it. The program runs as before.

### A channel

`Machine.Channel` is the model that most clients need: requests go out, the one
asked answers when it likes, answers pass one another, and a copy may come long
after. Each message says whom it is from and what it is about, in an `Envelope`.
The answer to a request keeps its `operation`, `attempt` and `command`, and so
does a copy.

```flick
module App.Sender exposing (Action(..), Answer(..), Note(..), volatile)

import App.Line exposing (sealed)
import App.Upload as Upload exposing (Completion(..), Phase(..))
import List
import Machine exposing (Decision(..), Refusal(..))
import Machine.Channel as Channel exposing (Channel, Choice, Envelope, Exhausted(..))
import Machine.Service as Service exposing (Model(..), Ran, Session)
import Machine.System as System exposing (System)

type Party = Client | Store

type Work = Save

type Answer = Refused | Stored

service Wire =
  send : Envelope Party Work Unit ->{; Exhausted} Unit
  receive : Unit -> Envelope Party Work Answer

type Did = Sent | NoNumber | Took Answer | Old Int

/// The program sends an attempt.
save : Int ->{Wire; Exhausted} Did
let save attempt =
  Wire.send {
    sender = Client
    recipient = Store
    operation = Save
    attempt
    command = 0
    body = ()
  }
  Sent

/// The program waits for an answer and looks whose it is.
admit : Int ->{Wire} Did
let admit issued =
  let answer = Wire.receive ()
  if answer.attempt == issued then Took answer.body else Old answer.attempt

type Action = Publish | Wire (Choice Answer)

type Note = Stale Int

type alias Way = Channel Party Work Unit Answer Note

type alias Traffic = Channel.Traffic Party Work Unit Answer

type alias World = { client : Upload.State; issued : Int; wire : Session Traffic }

type alias View = { phase : Phase; issued : Int; recipient : { pending_count : Int } }

/// A step of the program, whose calls the channel answers.
ran : Way -> Session Traffic -> (Unit ->{Wire; Exhausted} Did) -> Ran Traffic Note Did
let ran (Model { operations }) session program =
  Service.run session (fun calls ->
    let wire = {
      send = Service.ask calls operations.send
      receive = Service.ask calls operations.receive
    }
    try provide Wire wire { program () } with
    | Exhausted _ -> NoNumber
  )

/// What arrived goes to the client at once.
arrived : Way -> World -> Decision World Note Unit
let arrived way world =
  let { session; result } = ran way world.wire (fun () -> admit world.issued)
  let next = { ...world; wire = session }
  match result with
  | Some (Old attempt) -> Accepted next [Stale attempt]
  | Some (Took answer) ->
    let completion = if answer == Stored then CommitConfirmed else CommitRejected
    match Upload.complete world.client completion with
    | Accepted client _ -> Accepted { ...next; client } []
    | Rejected _ -> Accepted next []
  | _ -> Accepted world []

step : Way -> World -> Action -> Decision World Note Unit
let step way world action =
  match action with
  | Wire choice ->
    match Service.happen way world.wire choice with
    | Some (wire, _) -> arrived way { ...world; wire }
    | None -> Rejected Unhandled
  | Publish ->
    let issued = world.issued + 1
    let { session; result } = ran way world.wire (fun () -> save issued)
    match (Upload.step world.client Upload.Publish, result) with
    | (Accepted client _, Some Sent) -> Accepted { client; issued; wire = session } []
    | _ -> Rejected Unhandled

seen : Way -> World -> View
let seen (Model { observe }) world = {
  phase = (Upload.observe world.client).phase
  issued = world.issued
  recipient = { pending_count = List.length (observe world.wire.now).pending }
}

/// The system takes its models in one record, by the names of the services.
volatile : { wire : Way } -> System World Action Note Unit View
let volatile models =
  System.make {
    initial = { client = sealed; issued = 0; wire = Service.start models.wire }
    step = step models.wire
    observe = seen models.wire
    done = fun world ->
      match (Upload.observe world.client).phase with
      | Published -> true
      | Sealed -> world.issued == 3
      | _ -> false
  }
```

A system that takes models is a function of one record. `model` clauses after
`adapter` give it the fields, `wire` for `Wire`:

```flick
module App.SenderRules exposing (SenderRules)

import App.Sender as Sender exposing (Answer(..))
import App.Upload as Upload
import Machine.Channel as Channel exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec SenderRules for Upload {
  adapter Sender.volatile
  model Wire = Channel.bounded { capacity = 2; attempts = 3; duplicates = true }

  scenario "a copy of the first refusal" {
    start
    send Publish
    send Wire (Create First Refused)
    send Wire (Deliver First)
    send Publish
    send Wire (Repeat First)
    send Wire (Deliver First)
    expect commands [Stale 1]
    expect phase Publishing
  }

  invariant "one outstanding commit" on state = state.recipient.pending_count <= 1

  temporal "an attempt ends" =
    phase Publishing leads_to (phase Sealed or phase Published)

  fairness weak Wire.create
  fairness weak Wire.deliver
}
```

| Choice | What happens |
| - | - |
| `Create place reply` | the one asked answers one of its open requests |
| `Deliver place` | an answer arrives, and `receive` returns it |
| `Repeat place` | a copy of an answer sets out |
| `Lose place` | an answer on its way is lost |

The place, `First` to `Fourth`, counts from the oldest. So an answer passes three
others at most. `Channel.bounded` loses nothing and delivers in any order.
`Channel.make` also takes `in_order` and `losses`.

- `capacity` counts the answers that the client did not read yet. While there is
  no room, the one asked keeps its request and no copy comes.
- `send` fails with `Exhausted` for an attempt after the last of `attempts`. No
  number comes twice for want of new ones.
- An answer is from the one that was asked. The model has no choice for a message of
  somebody else.
- The channel hands over old answers and copies as they are. Whether one is still
  wanted is for the client to see, and that is what the spec checks.
- What the one asked has open does not depend on what the client thinks of it.
  `observe` of the model shows it as `pending`.
- `fairness weak Wire.deliver` is a promise of the choices that the model calls
  so, here all `Deliver`. A model names them in `actions`. The action of the
  system with these choices has the name of the service: `Wire (Choice Answer)`.
  That something is delivered does not say that someone answers: `Wire.create`
  is a promise of its own.

While a model is still to be written, `model Wire = todo` keeps the project
working: the spec says `cannot check`, and the program runs.

The model says what may happen, not what a real network does. Here `Publish` also
hands the request to the one asked: a request that is late or lost is an answer
that is late or never made.

### Time

`Machine.Clock` is the model of a clock and of the timers that a client sets. The
reads are those of `Host.Clock`. The library has no service for timers, so the
client declares one with the operations that it needs:

```flick
module App.Timed exposing (Seen, Way, limit, timed, wake)

import Host
import Machine.Clock exposing (Clock, NoTimer(..), Time)
import Machine.Service as Service exposing (Model(..), Ran, Session)

service Timer =
  set : Int ->{; NoTimer} Int
  cancel : Int -> Bool
  fired : Unit -> Int

/// A timer with the time at which it was read.
type alias Seen = { number : Int; at : BigInt }

/// The program waits a tenth of a second for an answer.
limit : Unit ->{Host.Clock, Timer; NoTimer} Seen
let limit () = { number = Timer.set 100; at = Host.Clock.monotonic_time_nanos () }

/// The program looks which timer went off, and when that is.
wake : Unit ->{Host.Clock, Timer} Seen
let wake () = { number = Timer.fired (); at = Host.Clock.monotonic_time_nanos () }

type alias Way = Clock String

/// A step of the program, whose calls the clock answers.
timed : Way -> Session Time -> (Unit ->{Host.Clock, Timer; NoTimer} a) -> Ran Time String (Option a)
let timed (Model { operations }) session program =
  Service.run
    session
    (fun calls ->
      let clock = {
        current_time_millis = Service.ask calls operations.current_time_millis
        current_time_nanos = Service.ask calls operations.current_time_nanos
        monotonic_time_nanos = Service.ask calls operations.monotonic_time_nanos
      }
      let timer = {
        set = Service.ask calls operations.set
        cancel = Service.ask calls operations.cancel
        fired = Service.ask calls operations.fired
      }
      try provide Host.Clock clock, Timer timer { Some (program ()) } with
      | NoTimer -> None)
```

The system takes the clock as it takes a channel, and its field is `clock`. That a
timer went off and that the client looks are two actions, here `Clock (Fire First)`
and `Wake`: between them the answer may come.

```flick
module App.TimedRules exposing (TimedRules)

import App.TimedSender as Sender
import App.Upload as Upload
import Machine.Channel as Channel
import Machine.Clock as Clock exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec TimedRules for Upload {
  adapter Sender.timed
  model Wire = Channel.bounded { capacity = 2; attempts = 2; duplicates = false }
  model Host.Clock = Clock.virtual {
    epoch = 0
    moments = []
    horizon = 1000
    timers = 2
    late = false
  }

  scenario "nobody answers" {
    start
    send Publish
    send Clock Advance
    send Clock (Fire First)
    send Wake
    expect phase Uncertain
  }

  temporal "it does not wait for ever" =
    phase Publishing leads_to (phase Uncertain or phase Sealed or phase Published)

  fairness weak Host.Clock.advance
  fairness weak Host.Clock.fire
  fairness weak Wake
}
```

| Setting | What it says |
| - | - |
| `epoch` | when the clock starts, in seconds since 1970-01-01 UTC |
| `moments` | where the clock may stop, in milliseconds from the start; it also stops when a timer is due |
| `horizon` | the clock does not go past this |
| `timers` | so many can be set in all; then `set` fails with `NoTimer` |
| `late` | whether the clock may go on while a timer is due |

- Time stands still while the client works. A read never moves it, and `Advance`
  goes on to the next moment.
- `Fire place` makes a timer go off that is due, `First` being the one that was due
  first. Of two that are due at once either comes first, and so does an answer or a
  deadline at the same moment: a check tries both.
- No number of a timer comes twice. `cancel` gives `false` for one that went off
  already, and `fired` still gives its number: a client that takes it for the timer
  of the next attempt gives that one up at once.
- That time is up does not say that nothing was stored. The answer may still come.
- Times are whole milliseconds, and each read gives them exactly. A check does not
  read other conversions of numbers, such as `Float.to_string`.
- Three promises are three clauses: time goes on, a timer that is due goes off, and
  the client looks. Without one of them the client may wait for ever.
- A timer that is due after `horizon` never goes off, and a client that reads the
  time sees only the `moments` and the times at which a timer is due. What was
  `verified` is so for these runs and no others.
- Whatever else happens, happens at one of these times too. An answer that comes
  between two deadlines, and sets a timer or cancels one, is tried only when
  `moments` has a time there.

Nothing sleeps in a check, and nothing reads the clock of the computer. The moments
are in the actions, so `flick spec replay` goes through the same ones.

### A journal

A program that ends between a step and its commands loses the commands. A journal
stores the turn first: the input, the state after it and its commands, all of it or
nothing. `Machine.Journal` is the model of such a store. The library has no service
for it, so the client declares one with the operations that it needs:

```flick
module App.Keeper exposing (Failure(..), Seen(..), Turn, Way, kept, look, save)

import App.Upload as Upload
import Machine.Journal as Journal exposing (
  Intent,
  Journal,
  Kept,
  Save(..),
  Unacknowledged(..),
  Unwritten(..),
)
import Machine.Service as Service exposing (Model(..), Ran, Session)

type alias Turn = Journal.Turn Upload.Event Upload.State Upload.Command

service Store =
  load : Unit -> Journal.Loaded Upload.State
  commit : Turn ->{; Unwritten, Unacknowledged} Save
  find : Int -> Option Int
  pending : Unit -> List (Intent Upload.Command)
  sent : (Int, Int) -> Unit

type Seen =
  | StoredAt Int
  /// Another turn was first. The program loads the state again.
  | Reload

/// The program stores a turn, and runs none of its commands before that.
save : Turn ->{Store; Unwritten, Unacknowledged} Seen
let save turn =
  match Store.commit turn with
  | Stored -> StoredAt (turn.revision + 1)
  | Conflict -> Reload

/// No answer came. The program looks for the turn, and does not run it anew.
look : Turn ->{Store} Option Int
let look turn = Store.find turn.id

type alias Way = Journal Upload.Event Upload.State Upload.Command String

type alias Disk = Kept Upload.Event Upload.State Upload.Command

type Failure = NotStored | NoAnswer

/// A step of the program, whose calls the journal answers.
kept :
  Way ->
  Session Disk ->
  (Unit ->{Store; Unwritten, Unacknowledged} a) ->
  Ran Disk String (Result Failure a)
let kept (Model { operations }) session program =
  Service.run session (fun calls ->
    let store = {
      load = Service.ask calls operations.load
      commit = Service.ask calls operations.commit
      find = Service.ask calls operations.find
      pending = Service.ask calls operations.pending
      sent = Service.ask calls operations.sent
    }
    try provide Store store { Ok (program ()) } with
    | Unwritten -> Err NotStored
    | Unacknowledged -> Err NoAnswer
  )
```

The names in `received`, `stored` and `unsent` are those of the view that this
client gives. A command is known by its turn and by its place in it:

```flick
module App.KeptRules exposing (KeptRules)

import App.KeptSender as Sender exposing (Note(..))
import App.Upload as Upload exposing (Command(..))
import List
import Machine.Journal as Journal exposing (Choice(..), Place(..))
import Machine.Spec exposing (plugin spec)

spec KeptRules for Upload {
  adapter Sender.durable
  model Store = Journal.atomic { turns = 2; crashes = 1; rivals = 1; failures = true }

  scenario "the client ends before it sends" {
    start
    send Load
    send Publish
    send Store (Decide First)
    send Store Crash
    send Load
    expect phase Publishing
    send Send
    expect commands [Ran Audit]
  }

  invariant "nothing is sent before it is stored" on state =
    List.all (fun (turn, _) -> List.any (== turn) state.stored) state.received

  invariant "no command is lost" on state =
    not (List.any (== 1) state.stored)
      || List.all
        (fun name -> List.any (== name) (state.unsent ++ state.received))
        [(1, 0), (1, 1)]
}
```

| Setting | What it says |
| - | - |
| `turns` | so many turns of the client are stored in all; then `commit` fails with `Unwritten` |
| `crashes` | so often the client ends at most |
| `rivals` | so many turns of others come at most; they change the revision and never the state, so no check finds what a client does with a state that it does not expect |
| `failures` | whether the store may be unable to write a turn, as when it has no encoding |

| Choice | What happens |
| - | - |
| `Decide place` | the store takes the whole turn, or says that another was first; `First` is the turn that was handed over first |
| `Refuse place` | the store cannot write the turn: `commit` fails with `Unwritten`, and what was stored is as it was |
| `Answer` | the client gets the answer |
| `Lose` | no answer comes: `commit` fails with `Unacknowledged` |
| `Crash` | the client ends; the system drops what it had in memory and calls `Service.restarted` |
| `Overtake` | a turn of another is stored first |

- `commit` hands the turn over and waits. `Decide` is the moment from which the turn
  outlasts everything, and `Answer` comes later. The client may end before the one,
  between them and after both.
- The state, the revision, the `id` of each stored turn and the commands outlast the
  client. So do the turns that were handed over: the store may take one later, also
  after `Unacknowledged` and after the end of the client. What waited for an answer
  is gone.
- A turn is another one as soon as anything in it differs. When a client gives a new
  turn the `id` of one that it handed over before, the store may still take the old
  one, and the client gets `Stored` for a turn that is not stored.
- After `Unacknowledged` nobody knows. `find` gives the revision when the turn is
  stored already, and `None` does not say that it never will be. A turn with the same
  `id` is not stored twice: the store answers `Stored`.
- `Conflict` and `Unwritten` leave the state, the revision and the commands as they
  were. The client goes on from the state before its step. A turn that is stored is
  not refused, but one that was handed over twice may be: `Unwritten` for the second
  time, and the first one is stored later.
- `pending` gives the commands that nobody confirmed, `sent` marks one, and
  `confirmed` drops one. That a turn is stored once does not say that its commands
  arrive once: a client that ends between `Send` and `sent` sends the command again,
  and the recipient knows it by its name.
- One model is the journal of one machine. No encoding and no disk is part of a check.

What the same input does in memory and with the journal:

| Action | In memory | With the journal |
| - | - | - |
| `Publish` | `Publishing`; `Audit` and `Commit` run | `Sealed`; the turn is handed over |
| `Store (Decide First)` | | the turn and both commands are stored |
| `Store Answer` | | `Publishing` |
| `Send`, twice | | `Audit` runs, then `Commit` |

The two are the same wherever no stored command is left to send: either nothing was
stored and nothing ran, or both commands ran in their order. Between them the journal
shows what the one step in memory hides, a client in `Publishing` whose commands did
not run. A crash there is a real one, so what was `verified` for the client in memory
does not hold for the client with a journal. It needs its own `spec`.

## What must happen in the end

An invariant says that nothing bad happens. That something good happens at last
is a `temporal` condition. It is of a whole run, which has no end: where the
program does nothing more, the last state goes on for ever.

```flick
module App.LineEnds exposing (LineEnds)

import App.Line as Line
import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec LineEnds for Upload {
  adapter Line.line

  temporal "an attempt ends" = phase Publishing leads_to phase Sealed
  temporal "all attempts are made" = eventually state.issued == 2

  fairness weak Publish
  fairness weak Refused
}
```

| Condition | Holds when |
| - | - |
| `always P` | every state is like `P`, as with an `invariant` |
| `eventually P` | every run comes to a state like `P` |
| `P leads_to Q` | after each state like `P` a run comes to one like `Q`, at once or later |

`P` is `phase Sealed`, a condition on `state`, or several of them with `or`
between them. The three do not stand in one another.

### What is fair

A program may stop anywhere: nobody clicks, and the server is silent. So a run
may stop in any state, and little is certain to happen. A `fairness` clause is a
promise that some action is not put off for ever:

| Clause | The action happens when it can happen |
| - | - |
| `fairness weak Refused` | all the time from some state on |
| `fairness strong Refused` | again and again, also with breaks |

Without the second clause above, the answer may never come:

```text
LineEnds in App.LineEnds
  FAIL      an attempt ends
        src/App/LineEnds.fl:10:3: a run never comes there
        1. Publish: Sealed { issued = 0 } -> Publishing { issued = 1 }, emits [Sent 1]
        and nothing more happens
        `Publish` cannot happen after 1
```

Each clause is a promise of its own. That an answer is delivered does not say that
someone writes one. If both are actions, both need a clause.

An action with values needs them in the clause. `fairness weak Send _` promises that
some `Send` happens, and it may be the same one each time. `fairness weak Send 1`
promises this one. A constructor among the values is one of your modules:
`Send Wire.First`.

An action happens when it changes the state or has commands. One that is taken
and does neither is as if nothing happened, and one that is refused is no step of
the run. A plain machine without `adapter` has only its events to name in a
`fairness` clause. Results of commands belong to a system.

### What was found

The steps up to `and` happen once, and the rest is what goes on for ever:
`nothing more happens`, or `3 to 5 again and again`. The lines after that say for
each clause why the run keeps its promise.

| Word | Means |
| - | - |
| `verified` | the search saw every run |
| `bounded` | the same, with the values that `event_domain` gives |
| `vacuous` | no state is like `P` of `P leads_to Q`, so the condition says nothing. It does not pass |
| `unknown` | the search ended at `max_depth` or `max_states`, or it depends on a value that was not tried |

## Numbers

The machine computes as the program does: its `Int` wraps at its limits. A
condition of a spec computes over all whole numbers. So
`state.count + 1 > state.count` always holds, and `state.count >= 0` fails when
the machine has added past the largest `Int`.

## Commands

| Command | Does |
| - | - |
| `flick spec test [names]` | runs the scenarios of the specs named, or of all in the project |
| `flick spec verify [names]` | searches for a state or a step that breaks an invariant, and for a run that breaks a `temporal` condition |
| `flick spec trace <file>` | compares [what a program recorded](#comparing-a-recorded-run) with its machine |
| `flick spec replay <file>` | checks that what `verify --json` or `trace --json` wrote is still so and is enough to pass |
| `flick spec export [names] --out <dir>` | writes each spec as [a module of TLA+](#checking-a-spec-with-tlc), with `--symbolic` one of [rules](#rules-in-place-of-states) |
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

| Exit code | Means |
| - | - |
| 0 | everything that was asked for passed |
| 1 | something did not pass, is not known, is [missing](#what-ci-needs-to-pass) or is no longer the same |
| 2 | the project does not compile, it has no such spec, or a file cannot be read |

## Keeping what was found

`flick spec verify --json > found.json` writes a record of each condition, and
`flick spec trace --json` one of a recorded run. The exit code is the one
without `--json`. A record has two parts:

- `claim` says what it is about: digests of the machine and of the condition,
  the version of their meaning, and what is assumed. Moving or renaming code
  keeps the digests. A change of a guard, of a helper or of the condition does
  not. For a `temporal` condition it has each `fairness` clause too.
- `evidence` says what was done, by its `kind`:

| Kind | Has |
| - | - |
| `finite-graph` | the size and a digest of the states and steps, which are all there are |
| `bounded-search` | the same, with `max-depth` where it ended the search, and the values that `sampled` fields got |
| `inductive` | the conditions that were [proved together](#proving-it-for-every-run) with this one |
| `counterexample` | each step with its number, input, transition, commands and the state before and after. Without steps the first state breaks it, and is in `start` |
| `lasso` | the steps of a run that breaks a `temporal` condition, `again` with the number of the first one that repeats, and why each `fairness` clause is kept |
| `unsettled` | the steps to a state, the input that comes to no answer there, each rule it takes and the `Machine.Fault`, or the number of the rule that repeats |
| `vacuous` | the size of the search that found no state where the condition starts |
| `inconclusive`, `unproved`, `unsupported`, `error` | why nothing is known |
| `trace`, `partial-trace`, `divergence` | what a [recorded run](#comparing-a-recorded-run) shows, with who recorded it |

No field says that a check passed, since a file can say anything.
`flick spec replay found.json` compares the claims with the project as it is
and then does the checks again: it runs the steps of a counterexample, and
repeats a search. A record is `same`, or the command says what is not. A
violation that is still there is `same` too, but it does not pass. Nor does a
spec that could not be read, which the file names under `unread`. A file of
another version, with an unknown field or with parts that contradict one another
is refused with exit code 2. The view of the machine
[goes through the steps](../machine/#going-through-a-result-or-a-recorded-run)
of such a file. The [JSON Schema](https://flick-lang.dev/schemas/evidence-v1.json) describes every
field.

A file may have `theorems` too. Each is about one function, and a proof
assistant such as Lean checked it. An entry names the prover and its version,
the function with digests of its body and of the code it reaches, each artifact
that the proof speaks of, what is assumed, and the commands that check it again.
`replay` runs no prover. It shows the commands, and the entry is `none`, which
does not pass.

A search takes it that any outcome of any command may come in any state, as
`any-completion-any-time` says. A counterexample may need an outcome that never
comes there. [In a system](#a-machine-among-others) only its actions happen, and
the assumption is `actions-tell-all`.

## What CI needs to pass

A condition passes when it is `verified`, `bounded` or `proved`. `--require finite`
takes `verified` and `proved`. `--policy` takes a file that says it for each condition of a
spec:

```toml
[UploadSafety]
resolution = "finite"
"no deadlock" = "bounded"
"one outstanding commit" = { require = "finite", states = 26 }
```

| Needs | Passes with |
| - | - |
| `"bounded"` | a search that found nothing within its limits, or a complete one |
| `"finite"` | a search that gave every input in every state, or a proof |
| `{ require = "finite", states = 26 }` | the same with 26 states or more. A lower `max_depth`, fewer values in `event_domain` or an action that was taken away reach fewer |

A condition that the file does not name needs what `--require` says. One that it
names has to be checked. If it is gone, or its spec is not among the names given
to the command, it is `missing` and the command fails. `vacuous`, `unknown`,
`unproved` and `error` never pass. With `--policy` or `--require`, a project without specs does
not pass either.

A table is for every spec of this name, and each of them needs all of its
conditions. `["Shop.Rules.UploadSafety"]` is for the spec of this module alone,
and goes before the shorter name.

In GitHub Actions:

```yaml
- uses: actions/checkout@v7
- uses: bondiano/flick-lang@main # pin the tag of a release that has the action
- run: flick spec test
- run: flick spec verify UploadSafety --policy spec-policy.toml --json > evidence.json
- uses: actions/upload-artifact@v7
  if: always()
  with:
    name: evidence
    path: evidence.json
```

Whoever reviews the change can take the file and check it in their own checkout:

```sh
flick spec replay evidence.json --policy spec-policy.toml
```

`replay` and `trace` run nothing of the program, and neither do the other
commands.

## Proving it for every run

A search tries the values of `event_domain`, up to `max_depth`. `--backend proof`
looks for a proof instead, which is about runs of any length and every value of
the types. Here a quota takes sizes of any kind, and nobody lists them:

```flick
module App.Quota exposing (Event(..), Phase(..), model)

import Machine exposing (plugin machine)

machine Quota {
  data { used : Int; free : Int }
  initial Open { used = 0; free = 1000 }

  event Take { size : Int } | Close

  state Open | Closed

  on Open + Take { size } when size > 0 && size <= data.free
    -> stay { used = data.used + size; free = data.free - size }
  on Open + Close -> Closed
  otherwise reject
}
```

```flick
module App.QuotaRules exposing (QuotaRules)

import App.Quota as Quota
import Machine.Spec exposing (plugin spec)

spec QuotaRules for Quota {
  invariant "within the quota" on state = state.used <= 1000

  invariant "all is counted" on state = state.used + state.free == 1000

  invariant "nothing below zero" on state = state.free >= 0

  invariant "nothing comes back" on before, event, after =
    after.used >= before.used
}
```

```text
$ flick spec verify QuotaRules --backend proof
QuotaRules in App.QuotaRules
  proved    within the quota
  proved    all is counted
  proved    nothing below zero
  proved    nothing comes back
  proved together, for runs of any length and all values of the types

4 passed, 0 failed
```

The proof goes by induction. The first state has to be as the invariants say. So
has the state after any step, when it was so before the step. All invariants on a
`state` are taken together in this, so one can help another. An invariant may be
true and have no proof, as the first one without the other two:

```text
  unproved  within the quota
        src/App/Quota.fl:13:3: no proof: from `Open { free = 2147482648; used = 1000 }` the input `Take { size = 2147482648 }` makes a number that is no `Int`. It is not known whether a run comes to that state
```

No run comes to that state, since 1000 and 2147482648 are more than the quota has.
The proof does not know this until `all is counted` and `nothing below zero` say
so. The state in the answer shows what is left to say. Add it as an invariant of its
own, and it is proved like the others.

| Answer | Means |
| - | - |
| `proved` | it holds in every run |
| `FAIL` | it does not hold in the first state, or a search found a run that breaks it |
| `unproved` | there is no proof, and no run against it was found. It does not pass |

Where there is no proof, Flick searches as without `--backend`, and also
tries the inputs that stood in the way of the proof. So a wrong rule mostly gives a
run that shows it. What that search says of all runs stays: `verified` is no less
than a proof.

- A proof is of a machine alone. With an [`adapter`](#a-machine-among-others) an
  invariant needs a search that sees every state.
- A `temporal` condition, `no deadlock` and `internal events settle` are always
  for the search.
- A rule has to stay within the range of `Int`, and an invariant computes with
  [whole numbers](#numbers).
- Numbers may be added, subtracted and compared, but not multiplied or divided.
  A condition on what is in a text or a list is `unproved`.

The proof is found by the prover of [`flick prove`](../proofs/), and a small
checker goes through it again before the answer. `proved` passes with
[`finite`](#what-ci-needs-to-pass) and any number of `states`. `flick spec replay`
looks for the proof again, so a file with one cannot say more than the code does.

## Checking a spec with TLC

`flick spec verify` needs nothing but Flick. To have its answers checked by a
program written apart from it, export the spec to
[TLA+](https://lamport.azurewebsites.net/tla/tla.html) and run TLC, its model
checker:

```sh
flick spec export UploadSafety --out tla
cd tla
java -cp tla2tools.jar tlc2.TLC UploadSafety
```

TLC needs Java and a file of
[its release](https://github.com/tlaplus/tlaplus/releases). Flick does
not install them. The command writes four files for each spec:

| File | Holds |
| - | - |
| `UploadSafety.tla` | the states, the steps between them and what the spec asks of them |
| `UploadSafety.cfg` | which of the definitions TLC checks |
| `UploadSafety.map.json` | which input each action of the module is, and which condition each `Asked_1` |
| `UploadSafety.system.json` | what the spec is checked on: the first state, the inputs, the services that the code calls, the conditions and their places in the source |

Flick goes through the states and writes down the graph. So TLC finds a mistake
in how the conditions and `fairness` are checked. It does not find one in how
the states were made: it gets them ready.

- An action has the name of the event or of the choice of a model, as
  `Do_Publish` or `Do_Wire_Deliver`, and TLC prints it at each step. Its
  parameter is the number of the input in the map.
- A constructor is a list that begins with its name: `<<"Failed", 3>>`. The name
  of an error has its module, as in `<<"Shop.Client.Busy", 1>>`, since one type
  can have errors of several modules.
- `state` has everything that later steps depend on, `shown` what a condition
  sees, and `at` the number of the state. Two inputs that lead to the same state
  are two steps. A step that leaves the state as it is and gives commands is a
  step for `fairness` too.
- A condition is a formula that TLC computes. Where TLA+ has no word for a part
  of it, as for a remainder or a fraction, the module lists the states that Flick
  found it to hold for, and the map says why under `listed`. So it does for an
  order of texts and for a sum beyond 32 bits, at which TLC stops.
- What a module cannot ask is under `left` in the map, and the command prints it: a
  condition that Flick cannot decide, one that is `vacuous`, one that needs the
  runs after `max_depth`, and `no deadlock` or a condition with `fairness` where an
  input was not tried. `internal events settle` is there too, since a module has
  the steps of a machine and not the rules inside one.
- A search that stopped at `max_depth`, gave only some values of a field, or gave an
  event none, makes a module of a part of the runs. `max_depth`, `sampled` and
  `untried` in the map say which part, and so do the head of the module and the
  command. TLC knows nothing of the rest, so its "no error" is not of these runs.
- A spec has no module when the search stops at `max_states`, when code of the
  machine cannot be checked, when a value has a fraction, a letter outside ASCII or
  a number beyond 32 bits, when a label begins with `_`, and when there are more
  than 100,000 steps. The command says so, removes the files of an earlier export
  and has the exit code 1.
- The module has the name of the spec. One that is a word of TLA+ or a module of its
  library gets `Spec_` before it.

`flick inspect App.Rules --emit system` prints a list with the description of each
spec of a module, or its name and what is `unsupported`. The digest changes with the
machine, the client, the models and the conditions, and stays when the source is
only laid out anew. JSON Schemas describe [the map](https://flick-lang.dev/schemas/tla-v1.json) and
[the description](https://flick-lang.dev/schemas/system-v1.json).

### Rules in place of states

With `--symbolic` a module has the rules of the program instead of its states, and
TLC finds the states itself. Flick searches nothing for it:

```sh
flick spec export UploadSafety --symbolic --out tla
```

| | The states, by default | The rules, `--symbolic` |
| - | - | - |
| Who finds the states | Flick | TLC |
| A mistake that TLC finds | in how the conditions and `fairness` are checked | also in how Flick takes one step after another |
| The size depends on | how many states and steps there are | the code of the machine, the models and the number of inputs |
| Ends at | `max_states` and 100,000 steps | the memory and the time that TLC gets |
| Code without a formula | Flick computes it | TLC stops there, and `stops` in the map says why |
| A condition without a formula | its states are listed | is under `left` |

The code of the machine is read once for both, so neither module shows a mistake
in that. Use the states when the graph is small, or when `stops` or `left` name
what you need. Use the rules when the graph is too large for a module, or to have
the search itself checked. For `UploadSafety` with 5,000 attempts in place of three
there are 49,996 states. Listed they are a module of 17 MB, for which 2 GB of memory
are not enough for TLC. The rules are 6.5 KB, and TLC checks them in 3 seconds.

- `Decide_3(s)` is what the machine makes of the input 3 in the state `s`:
  `Accepted` with the next state and the commands, or `Rejected` with the reason.
- An `Int` wraps around beyond 32 bits, as in the program. At a product beyond
  them TLC stops with an error.
- There is no formula for division and remainder, the sized types such as `UInt8`, a
  `Float`, joined texts and their order, a letter outside ASCII, and a list of more
  than 8 items, or of 4 or 3 where the code takes a list apart in many ways. The
  command prints each place. When TLC comes to one, it ends with an error and not
  with "no error".
- The models of `Machine.Journal` and `Machine.Clock` are too much code for one
  formula, so take the states for a spec with them. When the rules cannot show even
  the first state, there is no module and the exit code is 1.
- With `max_depth` run TLC with `-workers 1`. Several workers may give a state a
  larger depth than it has and leave out runs.
- TLC does not say that a condition is `vacuous`, as nothing was searched. Ask
  `flick spec verify` for that.

### Asking TLC in one command

`flick spec verify --backend tlc` does all of this for each condition and gives
the report, exit codes and [policy](#what-ci-needs-to-pass) of a search of Flick:

```sh
flick spec verify UploadSafety --backend tlc --tlc ~/tla2tools.jar --out tla
```

| Option | Means |
| - | - |
| `--tlc <file>` | the `tla2tools.jar` of TLC 1.8.0, by default the file that `FLICK_TLC` names. Java is `java` of `PATH`, or that of `JAVA_HOME` |
| `--timeout <seconds>` | how long TLC may take for one condition, by default 300 |
| `--out <dir>` | keeps the modules, what TLC said (`UploadSafety.Asked_1.log`) and the runs it found (`UploadSafety.Asked_1.trace.json`), and the report as `evidence.json`; without it they are deleted. Files of an earlier run for the spec are replaced, and files of yours are not: Flick stops at an `UploadSafety.tla` that it did not write |

- A run that TLC finds is not shown as TLC wrote it. The machine makes it again
  from its inputs, and each state has to be the one that TLC has. The commands are
  those of the machine, as TLC does not write them down. Then Flick asks the
  condition itself. If anything differs, the answer is an `error` that names the
  first difference, with both values where the program shows them.
- A run may repeat a state for ever: TLC gives the state where nothing happens
  any more, or the step that leads back. Flick checks that `fairness` permits it.
- No answer in time is `unknown` (`inconclusive` in JSON), and so is a condition
  that the module cannot ask. An answer that Flick has a run against is an
  `error`. None of them passes.
- What Flick says of `internal events settle` stays, as TLC is not asked.
- `--json` names the program under `checker`: its version, the SHA-256 of its
  file, the version of Java and the options. What TLC answered can be replayed
  without Java: `flick spec replay found.json`.

The file of release 1.8.0 is built anew from time to time under the same name,
so record the SHA-256 of the one you use. In CI:

```yaml
- uses: actions/setup-java@v5
  with: { distribution: temurin, java-version: 21 }
- run: |
    curl -fsSLo tla2tools.jar https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
    flick spec verify --backend tlc --tlc tla2tools.jar --out tla --json > evidence.json
- if: always()
  uses: actions/upload-artifact@v7
  with: { name: tlc, path: "tla\nevidence.json" }
```

### Opening what was found on the chart

`evidence.json` is enough to go through a run that breaks a condition. Nobody has
to read the states of TLC, and neither TLC nor Java is needed for it. Take a
client that forgets which attempt is the current one:

```sh
flick spec verify FaultyClient --backend tlc --out tla
```

1. Open `tla/evidence.json` in VS Code, or download it from CI into the project,
   and run **Flick: Open Result in Statechart**.
2. The file of the machine opens with its chart beside it. The panel shows the first
   condition that does not hold, its place in the `spec` and the step that
   breaks it. **Result** picks another one.
3. Pick a step in the history to see its input, answer, state and commands, and
   its rule in the chart and in the source. Here the fifth step publishes again
   while the service still works on an earlier commit.
4. **Runs on** gives the same inputs to the client that compares attempts, and **To
   the first difference** leads to the cause: at step four it refuses the
   answer that the faulty one lets through.

A run without an end says which steps repeat, or that nothing more happens, and
why `fairness` permits it. Waiting is no step there. The machine makes every state
again, so the panel also says when the program has changed since.
[What else it shows](../machine/#going-through-a-result-or-a-recorded-run) is the
same for a file of `flick spec verify --json`.

## Comparing a recorded run

A program may follow the rules of a machine without calling its `step`: code
older than the machine, or a service in another language. Such a program can
record what it does, and `flick spec trace run.trace` compares the record with
the machine. It runs none of the recorded commands.

`Machine.Trace` writes the lines of a record:

```flick
module App.Recorder exposing (append, first, publish)

import Machine.Trace as Trace exposing (Decided(..), Input(..), Line(..), Said(..))

/// The digest is what `flick inspect --emit machine` gives.
first : String -> String
let first digest =
  Trace.start { name = "Shop.Upload"; digest } { name = "my-uploader"; version = "1" }

/// The uploader took these bytes and has `total` now.
append : Int -> Int -> Int -> String
let append turn count total =
  Trace.line
    (Turn {
      turn
      input = Event (Shown "Append { count = \{show count} }")
      decided = Took { view = Shown "{ phase = Writing; bytes = \{show total} }"; commands = [] }
    })

/// It is about to run the second command of this turn.
publish : Int -> String -> String
let publish turn attempt = Trace.line (Sent { turn; command = 2; attempt })
```

Each is one JSON object, which any other language can write too:

```json
{"format":"flick-machine-trace","version":1,"machine":{"name":"Shop.Upload","digest":"ba939b1a…"},"adapter":{"name":"my-uploader","version":"1"}}
{"_tag":"Turn","_0":{"turn":1,"input":{"_tag":"Event","_0":{"_tag":"Shown","_0":"Append { count = 2 }"}},"decided":{"_tag":"Took","_0":{"view":{"_tag":"Shown","_0":"{ phase = Writing; bytes = 2 }"},"commands":[]}}}}
{"_tag":"End","_0":{"turns":1,"lines":1}}
```

| Line | Written when |
| - | - |
| `Turn` | the program has decided on an event or an outcome. It has what others may see of the new state and the commands in their order, or the reason of the refusal |
| `Undone` | the program decided, but did not store the new state. It has the last turn that the program knew of, the decision, and why it was not kept |
| `Sent` | a command is about to run. `attempt` is a name that no other try has |
| `Late` | an outcome came for an attempt that the machine waits for no more. The machine does not get it |
| `Gap` | something is missing here, and why |
| `End` | the record is whole. It has the number of turns, and of the lines between the first one and this |

Values are written as `show` writes them. A reason is written as `step` or
`try_step` gives it, `Denied Busy` or `GuardFailed`, and a `Fault` by its name,
`Refused (Shown "StepsExceeded")`. `Redacted "why"` in place of
`Shown` leaves one out. Take them from what the program knows where it decides.
A program that calls `step` to fill in the record always agrees with it.

A timeout is an outcome as well: the uploader records `Unknown` for the attempt.
What it finds out later is another outcome of the same attempt.

| Answer | Means |
| - | - |
| `conforms` | the machine decides each turn as the program did, and each attempt is of a command it asked for |
| `FAIL` | the first line where they differ, the rule for it, and the inputs up to there |
| `partial` | no difference up to the named line, but the record does not say all: it has a gap, a value left out, no turns, fewer lines than were written or no end. Or an attempt has a second outcome while the same command, asked for once more, waits for its first |
| `stale` | the digest is of another machine, so nothing was compared |

```text
Shop.Upload as traced-upload 1 recorded it
  FAIL      run.trace
        line 5, turn 4: command 2
        rule:     src/Shop/Upload.fl:30:3: Sealed+Publish
        recorded: Commit 1
        machine:  Commit 2
        1. Append { count = 2 }: Writing { bytes = 0 } -> Writing { bytes = 2 }
        2. Append { count = 3 }: refused as GuardFailed in Writing { bytes = 2 }
        3. Seal: Writing { bytes = 2 } -> Sealed { bytes = 2 }
        4. Publish: Sealed { bytes = 2 } -> Publishing { bytes = 2 }, emits [Audit, Commit 2]
  4 turns, 1 rejected; 0 commands, 0 sent; 0 late
```

The exit code is 0 only for `conforms`. A file that is no record, or that
contradicts itself, has the exit code 2. The steps of a difference are what a
[scenario](#scenarios) sends, so it can become one. `replay` reads the record
again from its file, so keep it where it was.

The answer is about this run, as the program told it. It does not cover other
runs, or what the program did and left out. `Sent` does not show that a command
had an effect. The command lists the attempts that no recorded outcome
settles. It does not compare the order of the `Sent` lines with that of the
commands. A record starts in the first state of the machine. Whether a decision
was stored is known only from the program: `Undone` says that it was not, and is
checked in the state in which it was made.

[`examples/traced-upload`](https://github.com/bondiano/flick-lang/tree/main/examples/traced-upload)
records a real upload: a rename that times out, a look at the disk, a second
attempt and the late answer to the first. A program may also tell its lines
[while it runs](../machine/#following-a-running-program).

### Every run of a program that follows a machine

A record is one run. To ask about all of them, write the steps of the program
down as a [system](#a-machine-among-others), without effects, and let each step
carry what others see of it: what was asked and decided, the commands in order,
whose answer was taken. Beside it keep the state of the machine. A step that is
seen has to be one of the machine that shows the same; any other changes nothing
there. Then the spec is short:

```text
invariant "every step has a match" on state = state.why == Matched
invariant "what is hidden comes to an end" on state = state.quiet < 6
```

`why` is the reason of the first step without a match, and the counterexample is
the way to it. The second condition counts hidden steps in a row. A program that
tries again for ever without a word has a match for every step, and no finite
record shows its fault. So what a `temporal` condition promises of the machine
is a promise of the program only where hidden steps come to an end, and with
`fairness` of the program itself.

`Shop.Model`, `Shop.Related` and `Shop.Rules` of the same example do this, with
eight wrong programs and disks beside the right one. The model was written by
hand from the program, so a check of it is no check of the program.
[Adapter simulation](https://github.com/bondiano/flick-lang/blob/main/docs/formal/adapter-simulation.md)
lists what was proved, what was only tried and what is assumed of the disk.

## In an editor

Completion offers the words that may stand at a place, and after `complete` the
commands that the scenario has named. Hover explains those words, and on an
event, a state or a command shows its type. Going to its definition opens the
machine. Completion does not offer the names of the machine.

## What cannot be checked

Some code has no [description](../machine/#reading-the-rules): a function of a
class, a foreign one and what the library builds on it, as `String.length`, a
loop, and a function that calls itself with nothing known that changes from call
to call. A scenario or an invariant that needs such code does not
pass. It says `cannot check`, with the call. No command runs that code to find
out. A rule with such code leaves every invariant `unknown`, unless the search
finds that it does not hold.

A function with a `@native` clause is read by its body in Flick. That the
clause does the same is a [promise](../ffi/) of
who wrote it.

A value that takes more than 100 MB of memory is not computed further.

A machine of a package needs `publish model` in its block. Without it the rules
stay in the package, and the command says so.
