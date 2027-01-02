# The close of a scope

When a `scope` ends, its owner stops the children, waits for foreign calls and
runs the finalizers. This example writes that down as a state machine, asks under
which promises the close comes to its end, and holds real closes on JS and Go
against the machine.

- `Scope.Owner`: the contract, a `machine` block with the steps C0 to C6 of
  [the runtime semantics](../../docs/formal/runtime.md). One owner with at most
  two children and two foreign calls at a time.
- `Scope.Runtime`: the fiber that closes the owner, step by step as the runtimes
  do it, with everything around it: children that end or fail, supervisors,
  calls that settle, callbacks that add a hook or start a call, a finalizer that
  adds one more.
- `Scope.Rules`: what is asked about that system.
- `Scope.Recorded`, `Scope.Main`: the trace of a runtime as a record for
  `flick spec trace`.
- `traces/`: such traces of Flick's own JS runtime, of the Effect adapter and of
  Go.

Run these commands from this directory.

## What a close keeps

```sh
flick spec verify
```

The command fails on purpose: `CloseKeeps` holds, and each of the other nine specs
shows what goes wrong without one thing that it relies on.

`CloseKeeps` goes through every order of the steps, 864 states. The close takes
only steps that the contract has: the finalizers begin when no child, no
supervisor, no hook and no call is left. Each finalizer of the stack runs once, the
last one first. And a close that has begun ends, as long as these promises are
kept:

| Promise | Spec without it | What happens then |
| - | - | - |
| The fiber that closes gets its turns, and the hook or finalizer it runs comes to its end | `Starved` | the close stands still |
| A finalizer that came too late for the stack comes to its end | `LateStays` | it stays inside the finalizer that added it |
| A child that was asked to stop ends | `ChildStays` | it waits for the child |
| A supervisor comes to its end | `SupervisorStays` | it waits for the supervisor |
| A foreign call settles | `CallStays` | it waits for the call |
| A call that settles does not start the next one without end | `CallsForEver` | the steps go round, though each call settles |

The first five are `fairness` clauses. The last one is a bound of the model: in
`Runtime.whole` one more call, one more hook and one late finalizer may come.
No runtime can give the promises about foreign code. They are G9 and G10 of the
runtime semantics.

Three more specs have a close that looks at what is left in another way, and
each comes to a step that the contract does not have:

| Spec | The close | What it misses |
| - | - | - |
| `Hasty` | does not look at the hooks again after the calls | a hook that a callback added |
| `Torn` | looks at the calls, and then at the hooks | a call that started between the two |
| `Early` | asks the children to stop some time after it has looked at the hooks | a hook that came between the two |

`Torn` is how the JS and Go runtimes closed an owner before this model, and
`Early` is how Go and JS with Effect did. Now one look finds both, and nothing
comes between it and the next step.

## A real close

The traces are of the program
[`close_in_order`](../../tests/run/runtime/close_in_order.fl), which holds each
step back until the one before it is done, so the order does not depend on the
scheduler. `FLICK_TRACE=close.jsonl` in the environment of a built program writes
such a file. In the kept ones the paths of the sources are relative.

```sh
digest=$(flick inspect --emit machine Scope.Owner | jq -r .digest)
flick run --target vm -- "$digest" go traces/go.jsonl > run.trace
flick spec trace run.trace
```

All three conform. Spoil one, and the command names the first turn that the contract
does not have. Here the first finalizer runs before the second one:

```sh
sed 's/"e":"run","o":2,"i":2/"e":"run","o":2,"i":1/' traces/go.jsonl > spoiled.jsonl
flick run --target vm -- "$digest" go spoiled.jsonl > run.trace
flick spec trace run.trace
```

A trace without its end, or with a third child or call, is `partial`: the command
fails as well, and says what the record does not tell.

## What is left out

- What a child, a hook or a finalizer does, and how their failures join.
- The interruption of the fiber that closes: a close runs to its end and the
  request waits for it. `tests/run/runtime/interrupt_after_close.fl` is the case
  for that. Children are stopped at any step of the close.
- A close that waits for several calls is one step for each call here, and one
  wait in the runtimes.
- Go knows of a foreign call only after the call is interrupted, and JS from its
  start. So the trace of Go has the call later.
- A hook or finalizer that comes after the finalizers have begun runs at once. The
  traces show such finalizers, and no such hooks.
- More than two children or calls, several owners at once, and time.

This is a check of a small model and of three runs. The proof about runs of any
length, T5 in `formal/Formal/RT`, is about the states that can be reached. It says
nothing of a close that comes to its end, and this example adds nothing to it.
