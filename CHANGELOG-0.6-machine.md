# Changelog of state machines in Flick 0.6

The part of the [changelog](CHANGELOG.md) on the package `machine`, `flick spec`
and the tools for state machines.

## Unreleased

- The new official package `machine` declares
  [state machines](docs/src/content/docs/reference/machine.md): a block gives
  types and a pure `step` to the next state and its commands. States may stand
  inside states, with work on entry and exit and with events that the machine
  tells itself. `Machine.Inspect` tells why an event was decided so.
  The playground and VS Code draw
  [its chart](docs/src/content/docs/reference/machine.md#the-chart-of-a-machine),
  where a picked rule is picked in the source as well, and
  [run it by hand](docs/src/content/docs/reference/machine.md#leading-a-machine-by-hand)
  without carrying out a command. They open
  [a counterexample or a recorded run](docs/src/content/docs/reference/machine.md#going-through-a-result-or-a-recorded-run)
  too, show where the machine does something else, and
  [follow a program](docs/src/content/docs/reference/machine.md#following-a-running-program)
  that tells its lines with `Machine.Live` while it runs. `.iface` is version 61.
- `flick spec` [checks a machine](docs/src/content/docs/reference/machine-spec.md) by
  scenarios, invariants and `temporal` conditions, and reads the code of a client
  that [calls services](docs/src/content/docs/reference/machine-spec.md#a-client-that-calls-a-service),
  fails or writes local state. `Machine.Service` makes
  [a model of a service](docs/src/content/docs/reference/machine-spec.md#a-model-of-a-service)
  a value, whose choices a check tries in every order. `Machine.Channel`,
  `Machine.Clock` and `Machine.Journal` model a network, time and a store that
  takes a turn with its commands.
- `flick spec export` writes a `spec` as
  [a module of TLA+](docs/src/content/docs/reference/machine-spec.md#checking-a-spec-with-tlc),
  with its states or, with `--symbolic`, with
  [the rules of the program](docs/src/content/docs/reference/machine-spec.md#rules-in-place-of-states),
  and `flick spec verify --backend tlc` has TLC check it. `flick inspect --emit system`
  prints what a spec is checked on.
