# Flat `machine` blocks (#2417, #924)

Status: accepted for the flat form. The hierarchical form (#2419), the model
API (#2418) and `spec` (#926) stay proposals.

The package `machine` gives one head. `machine Name { … }` declares states,
events and rules, and expands to ordinary types and a pure `step`.
The [reference page](../src/content/docs/reference/machine.md) is the
user's view. This page records why it is so and what is missing.

## Decisions

| Concern | Decision | Basis |
| - | - | - |
| Home | An official source package with its plugin as a component, as `ui` is. Not a built-in head of `std`: the browser's compiler does not grow, and a program that uses none loads none. | #944 keeps the core syntax frozen; [plugins](../src/content/docs/reference/plugins.md) |
| Import | `import Machine exposing (plugin machine)`. Without it `machine` is a name as any other. | #2417 §4 |
| Module | The block gives its names to the module it stands in, which owns its exports. No module is made up for it. | #2417 §1 |
| Selection | One rule for a state and an event. A second one is an error, also with another guard: which of two overlapping guards wins would depend on their order. | #2417 §4 |
| Fallback | `otherwise reject` is required. A false guard is `GuardFailed`, no rule is `Unhandled`, a terminal state is `Terminal`, `reject reason` is `Denied reason`. | #2417 §4, #924 |
| Self-transition | `stay` is accepted. It may change data and ask for commands. `Rejected` holds neither a state nor commands. | #924 |
| Data | A field a rule leaves out keeps its value. All new values are read from the old state. | #2417 §4 |
| Commands | A list of values in source order. `step` runs none of them. | #2417 §4 |
| Command results | `completion` declares another type, which only `complete` takes. An event cannot report that a command succeeded. | #2417 §3, #927 |
| Arithmetic | That of Flick's `Int`, which wraps. The block adds no checks. The fixture compares by subtraction and covers both limits. | [numeric policy](../backends/numeric-policy.md) |

## Expansion

```text
Phase, Event, Command, Reason    a type for each clause, or an alias of Never
State = State$Make Phase data    its constructor is not a name users can write
initial, observe
step                             match state with | Terminal… | (phase, event) -> rule | _ -> Unhandled
Completion, complete             only with a `completion` clause
```

With completions, `step` and `complete` share one private function over the
sum of both inputs. The SDK lets a piece of the user's code stand in the
expansion once, and the word `data` is such a piece.

The user's patterns and expressions keep their places, so the type checker
reports a wrong payload or an effectful guard inside the block. What it could
not explain is the plugin's own to refuse: a second rule for a pair, a rule
out of a terminal state, an unknown state, event or field, a missing clause.

## Expressions

Guards, new values, commands and reasons are any Flick expressions of the
right type. The compiler proves them pure. It proves neither that they
terminate nor that they have no defect such as an out-of-range index, and a
defect in a guard is a defect of `step`, not `GuardFailed`. A verifier (#926)
will read a smaller fragment and has to say `Unsupported` for the rest.

## Not supported

Nested states, `reenter`, entry and exit work, `raise` and internal events,
timers, parallel regions and history. The plugin refuses their clauses by
name: it knows no such clause.

## Alternatives

| Alternative | Why not |
| - | - |
| Plain types and `match`, no block | Works today and stays the right choice for a small machine. It cannot say that a terminal state has a rule or that a pair is decided twice. |
| Rules as a list of values | Every rule would need one type for all payloads, and the coverage of `match` would be lost. |
| A synthetic module per block | Hides where names come from, and needs a change of the module system. |
| First matching rule wins | The order of rules would become behavior, and a new rule could silently hide another. |

## Gaps in the plugin SDK (#379)

| Gap | Example | Now |
| - | - | - |
| A hole stands in the expansion once | `data` is read by each guard and each update of `step` and of `complete` | one private function decides both inputs |
| User code sees no generated name | `data.bytes` in a guard | the clause word `data` is bound as the user's own pattern |
| No opaque declaration | `State` | the module exposes `State` without `(..)`; the constructor has a name users cannot write |
| No facts after checking | whether a guard terminates, the paths a verifier needs | nothing; #925 needs them |

## Evidence

- `tests/run/machine/upload.fl`: the `Upload` of #2417. An oracle written as a
  table of the issue decides 26 states against 13 events and 5 completions,
  468 pairs. It runs on JS, Go, the VM, Flick's own runtime and the reference
  model with the same output.
- `tests/check/fail/machine/`: duplicate and terminal rules, wrong payloads,
  an effectful guard.
- `plugins/machine/tests/expand.rs`: the expansion, each refusal, the layout.

## Reference model and Lean

Unaffected. A block expands to data types, functions and `match` before type
checking, so typing, effects and execution keep their rules.
