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
- The chart of the playground and of VS Code
  [stops a program at a step](docs/src/content/docs/reference/machine.md#stopping-a-program-at-a-step)
  of its machine: before the next one, at a refusal or at a picked rule. `flick repl
  --attach` has every command of the debugger for a running program, `:break machine`
  and the new `:pause` among them, and gives the control back after five minutes
  without a command. A `machine` block works in the browser REPL.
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
  prints what a spec is checked on. **Flick: Open Result in Statechart** in VS Code
  [leads through what was found](docs/src/content/docs/reference/machine-spec.md#opening-what-was-found-on-the-chart)
  on the chart of the machine.
- `flick spec verify --backend proof` looks for
  [a proof of an invariant](docs/src/content/docs/reference/machine-spec.md#proving-it-for-every-run):
  of runs of any length and of all numbers, with no `event_domain`. It uses the
  prover of `flick prove`.
- `examples/traced-upload` checks
  [every run of a program that follows a machine](docs/src/content/docs/reference/machine-spec.md#every-run-of-a-program-that-follows-a-machine),
  not only a recorded one, and names what it assumes of the disk.
- A release build takes a known machine apart. `Machine.step` of a `model` changed by
  `Machine.map_command` is a call of the block's own `step`, and with a known event
  only the rules of that event are left: a step in Go takes 21 ns, not 1,151, and in
  JS 18 ns, not 37. This comes from two rules for
  [every program](docs/src/content/docs/reference/codegen.md): a call that names the
  case of a parameter is expanded where that adds little code, and a large function
  taken from a known record is called, not copied.
  In JS an event of a chart that raises two internal events takes 110 ns, not 180.
- An [IR plugin](docs/src/content/docs/reference/plugins.md#evidence-for-a-rewrite) may
  replace a step of a `machine` block by other code and name the machine as evidence. A
  build finds all states of the machine, runs both versions in each of them and takes
  the new one only if state, refusal and commands are the same.
