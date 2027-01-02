# `machine` blocks (#2417, #924, #925, #2419)

Status: accepted, with the machine as a value, its paths, its checked
description, `spec` blocks and states inside states.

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
| Machine as a value | `model : Machine.Model State Event Command Reason View` holds `initial`, `step` and `observe`. It has no way to a completion. `Machine.make` gives a hand-written one the same type, so having a `Model` proves nothing about its rules. | #2417 §3, §6 |
| Paths | `Path "Writing" "Sealed"`: the ends are type-level strings, the names of the states. A type for each state would hide the module's own type of that name, and nested states have no such type: `"Active.Uncertain"` needs none. | #925 |
| What a path is | Events and a test for its first state. It holds no state, command or right to confirm one. `walk` keeps the state in which an event was refused. | #925 |
| Path names | `paths.writing_seal`: one record with a field for each rule that accepts an event. Two words in a name are never a keyword, as `error` or `import` would be. | |
| Description | Read from the typed IR of `step` and `complete` by evaluating it on unknown inputs (`flick-spec`), not written by the plugin. What the plugin meant and what the program does cannot differ, and a guard may call any pure function of the project. | #925 |
| Finding a machine | The package labels its type `Checked` with `@label machine`, and the block gives a value of it, `State$machine`. The compiler knows the label and no package by name. | #925 |
| Code without a description | `Unsupported`, with its place: functions of a class, foreign functions, loops, a function as a part of a value, and a function that calls itself with no known number, list length or function that changes from call to call. A reading has a limit of steps and of depth, so such a function that has no end is code without a description too. It stays in the rule even where the answer does not need it, because the program runs it and it may stop. The rule stays in the graph with both answers, and no tool may count it as proven. | #926 |
| `@native` clauses | A description reads the body in Flick, which [defines the meaning](../src/content/docs/reference/ffi.md) of the function; that a clause does the same is the promise of who wrote it. In a compilation where a clause for the target replaces the body, the function is code of the host. | #926 |
| Digest | A hash of the code the machine reaches and of the types of its values, with `semantics`, the version of what a description means. `publish model` changes it too. Absent when that code has a foreign function, which has no address of its own. The six that a description knows, `from_result`, `length`, `at` and `initialize` of a list, `Int.to_float` and `BigInt.from_number`, have a fixed one: what they mean is part of `semantics`. | #925 |
| Services and errors | A `try` or a `provide` pushes what it answers, and a call runs the arm of the nearest one with only the handlers around that one, as the runtimes do. An error or an `abort` leaves the code for the nearest handler outside which it was not raised; an error of an operation of a record given by `provide` is raised at the call. Nothing is resumed twice: `control` is `Unsupported`, and so is an error in one branch of an unknown condition. Unknown code that ran before an error makes the result unknown, since it may never come back. `tests/run/effect/handled_pure.fl` runs on each backend and is read by the same test. | #2460 |
| Interface | The graph and the digest, with names the module does not export as `_1`, the place in the block; events, completions and internal events are counted as one list, as an id of a transition names its input alone. The rules only after `publish model`: they show the code of guards. Neither is part of the fingerprint, so a changed guard rebuilds no importer. | #925 |
| Arithmetic | That of Flick's `Int`, which wraps. The block adds no checks. The fixture compares by subtraction and covers both limits. | [numeric policy](../backends/numeric-policy.md) |

## Expansion

```text
Phase, Event, Command, Reason    a type for each clause, or an alias of Never
State = State$Make Phase data    its constructor is not a name users can write
View, initial, observe
step                             match state with | Terminal… | (phase, event) -> rule | _ -> Unhandled
Completion, complete             only with a `completion` clause
model                            Machine.make { initial; step; observe }
State$machine                    model with `complete` and `publish`, for the compiler
Path, paths                      a request for each rule that accepts an event
```

With completions, `step` and `complete` share one private function over the
sum of both inputs. The SDK lets an expression of the user stand in the
expansion once.

The user's patterns and expressions keep their places, so the type checker
reports a wrong payload or an effectful guard inside the block. What it could
not explain is the plugin's own to refuse: a second rule for a pair, a rule
out of a terminal state, an unknown state, event or field, a missing clause.

## States inside states

| Question | Decision | Basis |
| - | - | - |
| Semantics | The code of the block: `step` itself runs the internal events, through `Machine.settle`. Nothing else defines it, so the description that is read from that code cannot differ. | #2419 |
| A nested state | A constructor that holds the type of the states inside, `Open Dirty`. A value of `Phase` is a whole path, so no state is active without the one inside it, and `match` covers all of them. | #2419 |
| Names | Different at every depth. A rule names a state without its path; a `spec` and the graph write `Open.Dirty`. | #2417 §5 |
| Priority | The innermost state with a rule whose condition holds. A false condition falls through to the state around, `reject` does not. One rule for a state and an event at each depth, so nothing is ambiguous. | #2419 |
| Order | Exits from the inside out, on the data before the rule; the commands of the rule; entries from the outside in, on the data after it. What two paths have in common is neither left nor entered. | #2417 §5, SCXML |
| Self-transition | `stay` leaves nothing, `reenter X` leaves `X`. `-> X` in a rule of `X` is refused when `X` holds states or has work on `entry` or `exit`, as readers of SCXML and of UML expect different things of it. A rule of a state around may lead to an active leaf: what the paths have in common stays, so no work runs. | #2417 §5, #2419 |
| Internal events | A type of their own, which no caller can send. A queue, first in first out, taken to its end before the answer. The start works the same way and counts as one rule. | #2419 |
| `limits` | Both numbers are required with `internal`, 1 to 100. They bound the program, not only a search. | #2419 |
| An input that does not settle | `Fault`: no state and no commands. The three ways are told apart. | #2419 |
| `step` or `try_step` | `step` when the plugin shows that every input settles, with any answer of the conditions; `try_step` otherwise. The check is over the rules by name and may refuse a machine whose conditions exclude the fault. | #2419 |
| `try_start` | None. A start that may not settle is refused in the block: a program could do nothing with a machine that has no first state. | differs from the proposal in #2419 |
| `internal events settle` | A condition that `flick spec verify` adds. It names the input, the single rules and, for a loop, the state and queue that come back. More rules than `microsteps` without such a repetition is no loop. | #2419 |
| The graph | One transition for a stable state and an event, with the commands of the whole step: the projection to a flat machine. `rules` has the single ones as the block has them, with a target and no work of other states. Ids are the path and the event, `Open.Dirty+Close`. A flat machine keeps its ids, digest and code. | #2419, #2446 |
| Where the graph has its rules from | `chart`, a value of the block marked `@label chart`: its states and rules by their names, and the functions of each depth that `step` calls. A name in it stands where the source has it, so its place is that of the rule. A machine made by hand has none, and its graph has states and transitions alone. | #2446 |
| Version of the graph | `graph.version`, apart from `semantics`: that says what `model` means, this how the graph is written. | #2446 |
| Source map | Beside the graph, never in it or in an interface: the graph says the same after a change of layout. It has the SHA-256 of its text, and in another text its places say nothing. | #2446 |
| Why a decision | `Machine.Inspect.explain` asks the functions in `chart`, each once, and is no second reading of the rules. The parts of a `chart` are sealed: its rules answer with a state, and a module that has only the type `State` must not make one the rules never lead to. The JS of `chart` is marked pure, so a bundler drops it from a program that does not use it. | #2446 |
| A long chain | The step as one term may be too large to read when its length depends on data. The rule is then `Unsupported` in the graph; a search still follows it by the single rules. | #2419 |
| A path in the graph | Which states hold others is read from `chart`, not guessed from the types: `state Failed Failed` of a flat machine, where the module has a `type Failed`, holds a value. | #2446 |
| Names that a block may not give to such a state | Those of the types of the block, and `Never`. | #2419 |

## Specs

| Question | Decision | Basis |
| - | - | - |
| Where the expectations are | In a block of their own, `spec Rules for Upload`, which names the exported `model`. The type checker sees it as one value, `Rules$spec`, of the type the package labels with `@label spec`, and refuses a wrong payload or condition where it stands. | #2417 §2, #926 |
| What runs them | `flick-explore`, on the description of the machine. It applies the rules to values, so it runs no code of the project. `flick spec` is a command of the compiler, as `flick prove` is. | #926 |
| A decision | The conditions of a rule in their order, each a value after the state and the input are put in. One that stays unknown makes the scenario `Unsupported`. | #926 |
| Numbers of a condition | All whole numbers, as the clauses of a contract. `step` wraps as the program does, so a condition sees the sum that wrapped. | [numeric policy](../backends/numeric-policy.md) |
| Results of commands | `expect commands [… as first]` binds a command of the last step. A completion of another command is an error. A command is settled when the machine took a completion of it and its state takes no other. A step that asks for the command again settles it too, when that step took a completion of it or the state before took none. A state takes a completion when one of its cases accepts it and no guard of that case is known to be false. A later one never reaches the machine. One command has one name. | #926, #927 |
| Functions of the library | Read by their bodies in Flick, whatever the target selects. `flick spec` compiles the project the same way. | #926 |
| A search | Breadth first from the initial state, each input in the order of the declarations, so a counterexample is a shortest one and the same each time. A condition of a state is asked once for each state, one of a step also for a step into a known state. | #926 |
| The machine of a spec | The `machine` block of the state type, when the spec has the very `model` of the block: the same code over the same values. Another model of these states, as one by `Machine.map_view`, has no rules to read, and the command refuses it. The type of the completions must be that of the machine: `of_model` cannot tie it, as `Model` has none. | #926 |
| States that are one | Equal terms of the whole state, not of what `observe` shows. The text of a state only finds the ones to compare. | #926 |
| `verified` | No limit was met, no code was unknown, and every field had all values of its type. The values are listed for `Bool`, `Unit`, tuples, closed records and types that do not hold themselves. A constructor that fixes an argument of its type is not listed: the field needs a domain. The constructors of a type that hides them are listed too: more values than there are cannot hide a fault. | #926 |
| Limits of a search | `max_states`, 10000 by itself; ten million characters of states, or 300 for each of `max_states` when that is more; 1000 values of a field and as many combinations for an input; values of 110 levels, as in a file. Past one of them the answer is not known. | #926 |
| Completions in a search | Each in every state, with no regard to the commands that were asked for. What holds then, holds for those that do arrive; a counterexample may need an environment that never is. | #926 |
| A machine and what is around it | One value, `Machine.System`, that the package labels with `@label system`: a world, and a pure `step` over a closed type of actions. The author writes who may act and what may arrive, and calls the machine for its decisions, so no rule is written twice. The spec names it with `adapter`. It has no phases of its own to list rules by, so its code is read on the values of each state. | #2417 §3, #2426 |
| What identifies a system | A digest of its own beside that of the machine. A system that calls no code of the machine is refused, since a finding would say nothing of it. | #2426, #2431 |
| `no deadlock` | A state where `done` does not hold and every action is refused or leads back to it. With values that were not tried it stays `unknown`. | #2426 |
| Conditions of a run | `always P`, `eventually P` and `P leads_to Q`, that is `□(P ⇒ ◇Q)`, over every run without an end. They do not nest. A side is `phase X`, a condition on `state`, or some of them with `or`: the type checker sees a list of phases and functions, so a mistake stands where it was made. | #2427 |
| Rest | A run may stop in any state and stay in it, as `[][Next]_vars` allows. So nothing that happens is certain without a clause, and a terminal state needs no rule of its own. | #2427, #2429 |
| What `vars` is | The whole state and all commands so far. A step that leaves the state and has no command cannot be told from rest: it neither keeps a promise nor counts as possible. One with the same command as before is a new occurrence. Refused inputs are no steps. | #2427 |
| `fairness` | A pattern for inputs. `weak` and `strong` are `WF_vars` and `SF_vars` of the action that some input like it is taken, so `Send _` is one promise for the family and `Send 1` one for a member. Each clause is in the claim with its own digest. Only an action that the author wrote can be fair, and nothing is derived from a row of effects. | #2427 |
| The search for a run | The usual method for strong fairness: the parts of the graph outside `Q` in which each state leads to each other one, without the states where a strong promise would be broken, and again. It gives the shorter of the first fair circle and the first state to rest in. | #2428 |
| What is found | A `lasso`: steps, the number of the first that repeats, and for each clause the step that keeps it or the state in which it cannot. Before it is shown it is checked from the initial state by decisions alone, without the graph; `replay` does the same with a file. | #2428 |
| Promises that exclude each other | Cannot be written. A clause is about one action of the system, so every run that has begun can go on without breaking one. A test checks this on random graphs. | #2428 |
| `vacuous` | No state is like `P`, in a search that saw all. It does not pass. | #2427, #2428 |
| A search with a limit | It shows a run that breaks a condition when each step and each `cannot` in it is known. It never says that a run comes somewhere: past `max_depth` one may go on. With values that were not tried, a clause for another action is still judged. | #2428 |
| What a file establishes | Its kind of evidence, with no field for success. A reader checks the form and what contradicts itself; only a replay on the project shows that it is true. Inputs of a file are checked against their types before the machine gets them. | #2431 |
| What has to pass | `bounded` evidence, or what `--require` and the file of `--policy` say. The file names conditions of a spec, and each of them has to be checked: a condition that was removed, or left out of the command, is a failure. `states` is the one number for the scope of a search, since a lower limit, a shorter domain and a machine with fewer actions all reach fewer. | #2440 |
| A theorem of another prover | An entry of its own beside the findings, since it is about a function and no condition of a spec. It has no kind and no field for success. `Theorem::stale` compares it with the function and the artifacts as they are and names the first part that differs; an entry with a gap between its artifacts, without assumptions or without commands is refused by the reader. `replay` shows the commands and counts it as not enough to pass. | #2431, #2439 |
| A violation in a file | `replay` says that it is still the same, and does not pass. So a job that only replays a file cannot be green with a violation in it. | #2440 |
| The form of a file | `docs/public/schemas/evidence-v1.json`. A file with every kind of evidence is kept in the tests, and a reader of version 1 has to take it unchanged. | #2440 |
| What a tool outside gets | `SystemDescription`, made from the same `Explored` that a search walks: the first state, the inputs, the models, the operations that the code calls and what is asked. It has a digest without any place, and the places beside it. The rules are not in it as a table, their digest is; a second reader of rules would be a second meaning. | #2464 |
| A call without an answer | Does not reach a description: the type of a `System` leaves no row open, so a service without a model is an error of the type checker, and `model Wire = todo` makes the description fail at its place. `calls` lists what the code does call, which may be less than a row names. | #2460, #2464 |
| The module of TLA+ | The graph of a whole search as tables, and the conditions as formulas over what is shown. TLC checks the conditions, `fairness` and how Flick judges both; it cannot check the search. A condition without a formula is a list of states or steps, and the map says so. | #2465 |
| A step in that module | `[Next]_changes`, where `changes` has every variable but `last`. `turn` alternates at a step that leaves the state and has commands, so two reports in a row are two steps and rest is none. `last` is there only for a condition on a step and for one with `fairness`, as it makes one state several. Two inputs that join the same states are one step without it, and TLC names only one of them. | #2465 |
| A part of a graph in it | `max_depth` and sampled values go into the map. A condition that needs the rest is left out with a reason, and so is one that Flick cannot decide or finds `vacuous`, since TLC would say no error of it. The head of the module and the command name what was not tried. A search that met `max_states` makes no module. | #2465 |
| A module of rules | `--symbolic`. `Init` and a `Decide_N(s)` for each input are terms of the same reader with the state unknown, so no state is made before TLC. An `Int` wraps around through `Plus` and `Minus`. Code without a formula is an `Assert` that fails when TLC comes to it, named under `stops`: a rule is never left out in silence. A condition is a formula or is under `left`, as there are no states to list. `verify --backend tlc` stays with the states: its evidence counts them, and a run of either module is made again the same way. | #2466 |
| A list of unknown length in it | The code is read once for each way that its conditions on the length go, up to 8 items, then 4, then 3, and the answers are one term again. A longer list is an `Assert`. | #2466 |
| Which of the two to keep | Both, and TLC stays a tool that the user brings. The states are what evidence is of, and they serve code that has no formula. The rules are for a large graph, and the only check of the search by somebody else. No build runs either. The costs are below. | #2429 |
| Who runs TLC | Nobody but `--backend tlc`: a check needs no Java, and Flick loads nothing down. One run of TLC for each condition, so that an answer is of that one, with one worker and one hash function, so that it is the same each time. It runs in a new directory that nobody else writes to, and `--out` gets a copy. The jar is named by the user; its version and SHA-256 go into `checker` of the evidence, as upstream builds the file of 1.8.0 anew. | #2467 |
| An answer of TLC | Trusted only where Flick has nothing against it. "No error" with a run of Flick's own that breaks the condition is an `error`; no answer in time is `inconclusive`. `internal events settle` stays as Flick finds it, since TLC cannot be asked. | #2467 |
| A run in JSON | Read without Java, by the numbers of the states and not by their order. It gives the inputs and nothing else: the machine makes the states and commands, and the first one that differs is an `error`. The last edge `n → n` is rest, `n → k` is a step that leads back, and `fairness` is asked over what repeats. | #2468, #2469 |
| A file to open | `--out` leaves `evidence.json`, and a file there that Flick did not write is an error. VS Code finds the module of the machine by the name in the file, nearest to it on disk, and the language server makes every step again, so the page trusts nothing but the inputs. It opens at the first condition that does not hold. The playground has one module and a `spec` needs two, so a result of `verify` opens in VS Code alone. | #2470 |
| Identity of a property | A digest of the term that its condition gives for unknown values, so names and layout are no part of it and helpers are. A condition that no such term says, as one with a pattern of a list, has the digest of its whole spec. | #2431 |
| A machine of a package | Only after `publish model`; the command names what is missing. | #925 |
| What a program records | What it knows where it decides: the input, its answer, the view and commands, each try of a command by a name of its own. Values are text as `show` writes it, so any language can record, and a reader checks them against the types of the machine. `Machine.Trace` has the types; the format is versioned JSON lines. | #927 |
| A program and its machine | Compared line by line up to the first difference. A gap, a hidden value or a missing end is not a difference, but it takes away `conforms`. The digest is the one of the machine the program was written against; with another one nothing is compared. | #927 |
| What a record cannot say | Whether a command had an effect, and what the adapter left out. That a state was not stored it says only where the program tells so. The assumption `adapter-tells-all` is in each claim, and the attempts that no outcome settles are listed. `End` counts the lines, so one that was lost on the way shows. A record without a turn shows nothing. | #927 |
| Two attempts of one command | The rule of a scenario says when an attempt is settled. While the same command, sent or not, waits for its first outcome, a second outcome of an attempt may be the one it waits for: the answer is `partial`. | #927, #1899, #1900 |
| A decision that was not kept | A line of its own, `Undone`, with the last turn that the program knew of. It is checked in the state after that turn and changes nothing, so a writer that lost a race is no difference. | #2453 |
| Following a running program | The program gives the lines of a record to a `Machine.Live.Feed`, so what a reader puts together is a file for `flick spec trace`. There is one format, and the compiler knows nothing of the feed. | #2453 |
| Who waits | Nobody for a reader. The feed is a ring in memory that a line enters by one atomic step; a reader asks for the lines after the last one it has. Lines have two numbers, in the feed and in their machine, so a reader knows how many are gone and writes a `Gap`. The list of machines keeps the last view of each, the state to go on from. | #2453 |
| How a reader gets in | The program makes a key and opens the feed. A wrong key and a closed feed have the same answer. A question has nothing that a machine could take. Without `values` neither a value nor a reason in the words of the program enters the feed, save that of a `Gap`. | #2453 |
| The way to a reader | A text for a question and a text for its answer. The program has the route, so the package brings no server and a program without the feed has no code of it: `tools/bundle-size` checks that for JS. | #2453 |
| What the view of a program checks | The whole record again, from its first line, each time that lines have come. A reader who looks at the newest step stays there; one who looks back is left alone. | #2453 |
| What it does not show | Which machine started another one, and the machines of a program in one picture: a record is of one machine. A decision is told by the program after its rules have run, so inner steps are those that the machine takes now, not those that were seen. | #2453 |
| What a model of a service is | A value of `Machine.Service`: a function for each operation and one for what may happen by itself. A record of functions gives each operation its own types without one type for all requests, and a package adds a model with no part of the compiler knowing it. | #2460 |
| Whose arms answer the calls | Those of the adapter, which gives `provide` a record of `Service.ask`. The code that a check goes through is then ordinary code that the compiler types and every target runs. | #2460 |
| A client that waits in the middle of a step | The step is left by an `abort` and begun anew later. A call before that place asks the model as it was then, so a continuation is never resumed twice and the log holds no replies of mixed types. The states at those calls are a part of the state of the system. That may tell apart more states than there are different futures, never fewer. | #2460 |
| A failure of a model | It arrives at the call, so the client's own `try` sees it, as with a layer. That is how `provide` with a record works on every target. | #2460, #2889 |
| How a system gets its models | `model Wire = …` is a field of the one record that the function in `adapter` takes. The block defines the record and the system as values of their own, so the reader finds the system as it finds any other, and the type of the record says which model is missing. | #2461 |
| What `Wire.deliver` is of | The model has a record of conditions on its choices, and the clause takes one by its name. The names are typed, a package gives its own, and the plugin does not know the constructors of a choice. | #2461 |
| Places in a channel | A type with four values and no number, so that a search knows all of them. An answer that passes more than three others is not a choice of the model, which the docs say. | #2461 |
| Creation and delivery | Two choices, as each needs a promise of its own. Putting an answer on its way is a part of its creation: a third choice would need a third promise and shows nothing new. A request reaches the one asked at once, since a late request is a late answer to whoever sees only answers. | #2461 |
| Which moments a clock has | Those that the spec lists and those at which a timer is due. A clock that goes on by one millisecond has too many states. So a result is of these moments only: an answer between two deadlines, and a client that decides by the time it reads, need theirs in the list, which the docs say. | #2462 |
| Timers in a clock | Operations of the model without a service in the library: a program sleeps in a fiber, which a pure step has not. A client declares the service that it needs, and the same model answers it and `Host.Clock`. | #2462 |
| A timer that is late | The clock waits for a timer that is due unless `late` says otherwise. A timer that may always be late would hide in each result what the program does when it is not. | #2462 |
| A call that hands something over | The change of a call that waits is kept (`Service.leaves`), and the same call finds it when the step begins anew. So the store may decide while the client waits, and also when the client is gone. The turn of the call is kept apart from those handed over before: only its answer goes to the client, and an older turn with the same `id` stays with the store. | #2463 |
| The moment of a commit | One choice, `Decide`, after which the turn outlasts everything. The answer is a second one. A loss, an end of the client and the turn of another come before, between and after them, so each side of the moment is searched with no name of its own. | #2463 |
| A turn that arrives late | It stays with the store after `Unacknowledged` and after the client ended, since a real request does. `find` with `None` therefore says nothing final, and the store takes one `id` once. | #2463 |
| What outlasts the client | All of the store, by its type `Kept`, save who waits for an answer. The system drops its memory itself: only it knows what that is. | #2463 |
| One step and a journal | The run in memory goes to `Publishing` with both commands at once. The run with a journal is the same only where no stored command is left to send. A crash is possible in between, so a proof about the first run is none about the second. | #2463, #2429 |
| A proof for every run | `--backend proof` makes two functions of a machine, `first` and `step`, and the conditions of the spec are their contracts. The prover of `flick prove` looks for a certificate of each, and its checker reads it again. There is no second prover, and nothing to install. | #2436 |
| Which conditions help each other | All conditions on a state are assumed before a step and shown after it. One without a proof is taken out and the others are tried again without it, so what is `proved` rests on conditions that are proved too. An answer names the one that was missing. No word for a lemma is needed: an invariant is one. | #2436 |
| A step that breaks a condition | It is a reason for no proof and not a fault, since a run may never come to its state. The answer is `unproved`, with the state and the input. A search goes on beside it and tries that input as well. Only a run from the first state is a `FAIL`. | #2436 |
| Numbers in a proof | A condition computes over the whole numbers and the program wraps around, so the prover has to show that no sum of a rule leaves the range of `Int`. Where it cannot, no condition is proved, as the state after that step is not the one that it computed. | #2436 |
| What a proof does not look into | A text, a list or a function is a value without parts. Whether two of them are equal is a parameter more, with any value at each step. So the proof is of more runs than the program has, and never of fewer. | #2436 |
| A proof in a file | The kind `inductive` with the names of the conditions that were proved together, and no certificate: `replay` looks for the proof anew. A certificate in a file would say what the project at hand has to show anyway. | #2436 |
| A proof of a system | There is none. The state of a system has models with functions and lists in it, which the prover does not read. An invariant there needs a search that saw all. | #2436 |

## Expressions

Guards, new values, commands and reasons are any Flick expressions of the
right type. The compiler proves them pure. It proves neither that they
terminate nor that they have no defect such as an out-of-range index, and a
defect in a guard is a defect of `step`, not `GuardFailed`. The description
covers a smaller fragment and says `Unsupported` for the rest.

## Not supported

Timers, parallel regions, history, rules without an event, `invoke` and a last
state inside another. The plugin refuses each by its name and says what to write
instead. History would have to be a part of the state, or two states that differ
only in it would be one to a search.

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
| An expression stands in the expansion once | the guards and updates are read by `step` and by `complete` | one private function decides both inputs |
| User code sees no generated name | `data.bytes` in a guard | the clause word `data` is bound as the user's own pattern |
| A constructor has no place of its own | going to the definition of a state | it leads to the clause with all of them |
| No opaque declaration | `State` | the module exposes `State` without `(..)`; the constructor has a name users cannot write |
| Facts after checking are types and calls, not bodies | what a guard computes, which a verifier needs | the compiler reads the checked code itself, found by the label |

## Evidence

- `tests/run/machine/upload.fl`: the `Upload` of #2417. An oracle written as a
  table of the issue decides 26 states against 13 events and 5 completions,
  468 pairs, and the 338 of events again through `model`. Paths reach their
  end, stop at a false guard with the state kept, and refuse another start. It
  runs on JS, Go, the VM, Flick's own runtime and the reference model with the
  same output.
- `tests/run/machine/order.fl`: an order against the function one would write by
  hand, and an adapter that runs the commands of any machine through a service,
  with commands and views that no longer tell the cases apart.
- `tests/check/fail/machine/`: duplicate and terminal rules, wrong payloads,
  an effectful guard, an adapter that hides its service.
- `tests/check/projects/machine/`: another module joins paths and reads a
  state. A reversed path, a false end, a made-up state, a completion sent as an
  event and a call of `complete` are errors. An event may hold a value of a type
  that hides its constructors.
- `tests/run/machine/nested_upload.fl`: `Upload` with four states inside `Active`
  against the oracle of the flat one, all 468 pairs. `tests/run/machine/editor.fl`:
  the table of #2419. Both on JS, Go, the VM, Flick's own runtime and the
  reference model.
- `flick-core/tests/compiler/charts.rs`: a machine with three depths, entry and
  exit work and a queue against a flat one written by hand in Rust, state by
  state and step by step. Seven wrong versions of it differ: a changed priority, a
  negated condition, a missing entry or exit, a reversed queue and a wrong order. A
  loop, a full queue, a refused event and too few `microsteps` are each shown.
- `plugins/machine/tests/expand.rs`: the expansion, each refusal, the layout.
- `flick-core/tests/compiler/machine_editor.rs`: what an editor shows and offers
  in a `machine` and a `spec` block and in a module that imports from one.
- `flick-core/tests/compiler/machines.rs`: the rules read from a block, what
  changes a digest, what an interface keeps, and the place of code without a
  description. `machines/hard.rs` hides such code in each way a program can.
- `flick-core/tests/compiler/specs.rs`: the decisions on values against the same
  oracle, three wrong machines that a scenario finds, each way an expectation
  is not met, and a sum that wraps around.
- `flick-core/tests/compiler/searches.rs`: four wrong machines that a search
  finds, each limit, a complete and an incomplete domain, a sum that wraps
  around, and two states that look alike. Each counterexample is run again.
  `searches/values.rs`: types that cannot be listed, and machines that are too
  large.
- `flick-core/tests/compiler/records.rs`: two runs leave one file; what makes a
  claim stale and what does not; files a reader refuses; counterexamples that a
  replay shows to be false.
- `flick-core/tests/compiler/traces.rs`: a record that conforms and each way one
  can be wrong, incomplete or no record, and values in each form `show` has.
- `examples/traced-upload`: an uploader with rules of its own, a real file, a
  rename that times out and its late answer. It records the same run on the VM,
  JS and Go.
- `flick/tests/cli/spec_simulation.rs`: a model of that uploader beside the
  machine, with one fault at a time, and three faulty records
  ([adapter-simulation.md](../formal/adapter-simulation.md)).
- `flick-core/tests/compiler/systems.rs`: the client of `examples/verified-upload`
  against a transcription of the TLA+ module of #2429, state by state and step
  by step, for the client that is right and the one that is not; a channel with
  two orders, late and repeated answers and no room; a journal with a conflict;
  states that are a deadlock and those that only look like one.
- `flick-explore/src/runs/tests.rs`: 4,000 small random graphs with promises,
  against every set of states and edges that a run can come to for ever.
- `flick-core/tests/compiler/waits.rs`: the four sets of promises of #2429 with
  the verdicts of TLC 1.8.0; weak against strong, a family against a member,
  steps that change nothing, limits, what makes a claim stale, and changed files
  that a replay refuses.
- `tests/check/projects/machine/src/App/Rules.fl`: where a wrong name, field,
  effect or value of a clause is shown.
- `flick-core/tests/compiler/witnesses.rs`: runs that TLC 1.8.0 wrote, each made
  again by its machine, and each way such a file can be wrong.
- `flick/tests/cli/spec_tlc.rs`: `--backend tlc` with a script in the place of
  Java that is late, cut off or wrong; every night `just e2e-tlc`: the five
  configurations of #2429 with the real TLC, and the graph of a module written by
  hand against the exported ones, step by step.
- `flick-core/tests/compiler/ruled.rs`: each rule of a module against the program
  in every state that Flick found, for the client, its channels, a chart and small
  generated machines. Every night the real TLC makes the same graph and answers of
  the rules as of the states, and a guard, a sum, a queue, a step to the same state
  and a promise that were changed by hand do not stay unseen.
- `flick-core/tests/compiler/inductive.rs`: what has a proof and what has not, for
  a machine with a budget and changes of its first state, a guard, a step and the
  condition that helps the others; each rule as the prover reads it against the
  machine, at many states and inputs.
- `flick/tests/cli/spec_proof.rs`: `--backend proof`, a file with proofs and its
  `replay`, and a run that the input of a failed step leads to.
- `flick-core/src/project/machine_induction/tests/replay.rs`: the same questions and
  certificates in Lean.
- `flick/tests/cli/spec_command.rs`: the command on a machine of a package, and
  specs of what is not the machine of a block.
- `flick/tests/cli/spec_system.rs`: the command on that example.
- `flick/tests/cli/spec_policy.rs`: a search that got smaller, a condition that is
  gone, an empty selection and a violation in a file do not pass; the schema
  describes each kind of evidence and what the commands write.
- `flick/tests/cli/spec_trace.rs`: the record of that uploader, as it is, with a
  changed input, cut off, and for another machine.

- `flick/tests/cli/spec_watch.rs`: the uploads of `examples/watched-upload`,
  followed over HTTP while they run: two at once, a conflict, a failed commit, a
  second attempt and a late answer. The record is the same on the VM, JS and Go
  and in a release build, and `flick spec trace` accepts it.
- `flick/tests/cli/spec_closing.rs`: the close of a `scope` in
  `examples/closing-scope`. It ends as long as six promises are kept, and has a
  run without an end when one is missing; three closes that look at what is left
  in a wrong way fail. Recorded closes of the JS runtimes and Go conform, and
  spoiled ones do not.
- `tests/run/machine/live.fl`: a reader that is late, falls behind, has a wrong
  key and is locked out, on every target.
- `editors/vscode/scripts/open-result.test.mjs`: which file and module the command
  takes, and what it says of a file that it cannot open.
  `result-integration.test.mjs` beside it runs `flick spec verify` on
  `examples/verified-upload` and asks the real language server, and
  `docs/e2e/statechart-result.spec.ts` plays those answers in a browser: a
  duplicate at step five, its cause at step four, both ways to wait for ever and a
  cycle of two steps.
- `docs/test/statechart/test/FollowTest.fl` and
  `docs/e2e/statechart-follow.spec.ts`: what a page makes of the lines, of lost
  ones, of another start, of a key that is taken away and of answers that no
  feed gives, that nothing is asked while the page shows no program, and that an
  input by hand stays on the page.

## Two machines

`Descriptions::simulation` (`flick-core/src/project/machine_sim.rs`) compares a machine
with one that keeps its states in another form, say packed into one number. Both are run
from their first states, with every input in every pair of states. They have to refuse
the same inputs for the same reason, give the same commands in order, show the same, and
reach states that stand for each other one for one. The last one finds a state that
forgets something which shows only later.

| | |
| - | - |
| What the answer is | `MachineSim`: both machines with the digests of their code, and the pairs of states |
| Who checks it again | `Descriptions::simulates`, which runs both machines anew. A pair too many, one too few, or other code is an error |
| The file | An optimizer's `Run` with the outcome `["machines", …]`; `Run::machines` gives the claim only after the check |
| No answer | A payload without an end, more than 200,000 inputs tried, a machine that the reader does not understand |
| What it is not | A proof about `Machine.Live`, `Machine.Journal` or an actor around the machine. They have effects, and the machines here have none |

That a part of a program may be replaced by what is left of a step is another question,
with the profile [`machine-step`](../formal/rewrites.md#8-evidence-and-answers).

## Cost

The order of `tests/run/machine/order.fl` in a program with one `step`, against
the same types and `match` written by hand, on 2026-12-30 (x86-64 Linux, median
of 11):

| | Block | By hand |
| - | - | - |
| `flick check` after a change of the module | 50 ms | 37 ms |
| JS of the module, release | 3.8 kB | 1.2 kB |
| the program bundled by rolldown, without the runtime | 342 bytes | 303 bytes |

The rest of the module's JS is `model`, `paths`, `chart` and `State$machine`. Each is
marked pure, so a bundler drops those that nothing uses. No tool that checks
a machine is part of a build.

`flick spec` in a release build, on 2026-12-30 (x86-64 Linux, median of 7). `check`
reads the project and searches nothing, so the rest is the search:

| | `check` | `verify --json` | `replay` | File |
| - | - | - | - | - |
| `examples/verified-upload`: three specs of 26, 26 and 23 states | 660 ms | 667 ms | 714 ms | 36 kB |
| a machine with 18,522 states and 44,541 steps, two invariants and one `leads_to` | 583 ms | 2,113 ms | 2,012 ms | 3 kB |

A replay repeats the search, except for a counterexample, whose steps it walks. The
file grows with the counterexamples and not with the states. The most memory was
341 MB.

`flick spec export UploadSafety` and TLC 1.8.0 on its module, on 2027-01-01 (x86-64
Linux on a busy machine, optimized build, best of 3, one worker, `-Xmx2g`). The
client may try 3, 100, 1,000 or 5,000 times, and the spec has an invariant, a
`leads_to` and two promises:

| Distinct states of TLC | | Export | Module | TLC | Memory of TLC |
| - | - | - | - | - | - |
| 27 | states | 1.0 s | 10 kB | 0.5 s | 167 MB |
| | rules | 1.1 s | 6.5 kB | 0.5 s | 169 MB |
| 1,094 | states | 1.3 s | 333 kB | 0.9 s | 468 MB |
| | rules | 1.0 s | 6.5 kB | 0.6 s | 248 MB |
| 10,994 | states | 2.7 s | 3.4 MB | 2.8 s | 1,215 MB |
| | rules | 1.0 s | 6.5 kB | 1.0 s | 429 MB |
| 54,994 | states | 12.0 s | 17 MB | out of memory after 28 s | 2,298 MB |
| | rules | 1.8 s | 6.5 kB | 2.6 s | 800 MB |

A line of a running program, from the decision on, on 2026-12-31 (x86-64 Linux on a
busy machine, best of 5 runs of 200,000 turns; a feed of 1,000 lines). A turn of the
same upload without a feed takes 5 to 65 ns:

| | Told without values | With values |
| - | - | - |
| Go, release | 0.7 µs | 0.5 µs |
| JS, release | 0.7 µs | 0.7 µs |
| JS, debug | 5.6 µs | 6.2 µs |
| VM | 4.8 µs | 5.0 µs |

A line becomes text only when a reader asks for it.

A step of the upload of `examples/verified-upload` in a release build, asked through
its `model` with `Machine.map_command` and `Machine.map_view`, on 2027-01-01 (x86-64
Linux on a busy machine, best of 5; five steps of one walk, both builds in turn).
"Before" calls the functions of the model:

| | Before | Now | The block's own `step` |
| - | - | - | - |
| JS, any event | 36.9 ns, 689 B | 18.5 ns, 259 B | 11 to 13 ns, 170 B |
| JS, `Publish` known | 37.1 ns, 661 B | 9.0 ns, 120 B | |
| JS, `observe` of the view | 19.0 ns, 263 B | 2.6 ns, 0 B | |
| Go, any event | 1,151 ns, 20 allocations | 21 ns, 1 allocation | 7 to 11 ns, none |

No rule of the optimizer knows a machine. `Machine.map_command` and `Machine.map_view`
give a record of functions, which the evaluator takes apart at compile time; a large
`step` is written back as its name; and a call that names an event is expanded as any
call that names the case of a parameter ([known cases](../src/content/docs/reference/codegen.md#release-profile)).
What stays a call, and why:

| Site | Reason |
| - | - |
| A model that is a parameter, a field or a choice | Nothing is known of it. |
| A block whose module does not export `step` | Another module may not name it. |
| A known event that leaves more than 32 nodes | The limit on growth of one call, which keeps a big decision from being copied to every caller. |
| The VM | It gets the program as it is written, without the release optimizer. |
| `List.map` over the commands of an unknown event | How many there are is known only when it runs. |

### A step of a chart

The `Editor` of `tests/run/machine/editor.fl` in a release build, on 2027-01-02 (x86-64
Linux on a busy machine, median of 3, both versions in turn). "Before" joined the events
that wait and the events of the rule at each internal step, and counted them anew:

| | Before | Now | By hand |
| - | - | - | - |
| JS, an event with two internal ones | 180 ns | 110 ns | 8 ns |
| JS, `Refresh`: out of a state and into it | 16 ns | 16 ns | |
| JS, `Close { force = true }` | 13 ns | 13 ns | |
| Go, an event with two internal ones | 308 ns, 23 allocations | 281 ns, 24 allocations | |
| Go, `Refresh` | 41 ns | 41 ns | |
| Go, `Close { force = true }` | 39 ns | 40 ns | |

The times of Go vary by a tenth, so its first line is no gain. A third of what is
left of the JS time is one join of two short lists (#2938).

The search from the innermost state outwards and the work on leaving and entering are
written out by the plugin for each rule. The queue and the count of steps stay in the
program. An arm for each known chain of internal events was tried on the emitted code:
58 ns with calls of the rules, 28 ns with the rules put in. It is left for later (#2939),
since every block would carry the loop a second time.

| Question | Answer |
| - | - |
| How a release build is compared with the block | The profile [`machine-step`](../formal/rewrites.md#8-evidence-and-answers) runs the code before and after in every state, to the place where the chart comes to rest: `flick-core/tests/compiler/steps/charts.rs`. Queue, order, limits and faults are inside the run, so an answer that came too early or from a shorter queue is another value. |
| What must not pass | The rule of the state around first, a lost exit, events in another order, commands of half a step, a lost refusal, a fault taken for an answer, another value in an event that waits. `tests/run/machine/fused_chart.fl` has the same for each target. |
| What the comparison leaves out | Single internal steps, whether a machine gets somewhere, and effects around it |
| Breakpoints | The debugger runs the code as it is written. Nothing is put into a call there, so `:break machine` stops at a call that names its event as well. |
| The single rules of a step | `Machine.Inspect.explain` asks the functions of the `chart` and runs the queue itself. It tells what the rules give for this state and input, and is no record of the build that ran. |
| Source map | A rule that is a part of `step` has its own line. Code put into a caller has the line of the call, and the loop over the events that wait has the lines of the package. In a debug build the rules keep their lines everywhere. |
| Without the release optimizer | The VM and a debug build |

## Reference model and Lean

Unaffected. A block expands to data types, functions and `match` before type
checking, so typing, effects and execution keep their rules.

`formal/Formal/Contract/Machine.lean` shows what a proof of `--backend proof` says:
[proofs.md](../formal/proofs.md), section 13.
