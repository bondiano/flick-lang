# Comparing two revisions: `flick prove --against`

Status: **specification** (epic #2220, #2221). The command (`flick/src/commands/prove/`) uses the proof engine of `flick prove` (`PureTotalV2`, `flick-core/src/logic/contract/`). This page fixes what a reader may conclude from a comparison, and what the command must refuse to claim. The cases of §6 and their expected results are in `tests/revisions/`, and `flick/tests/cli/prove_revisions.rs` checks them with the engine alone and with the command.

References as in [`core.md`](core.md). Paths are relative to `flick-core/src/`.

## 0. Scope

`flick prove --against <rev> [paths...]` compares the functions of one pinned Git commit, the **baseline**, with those of the working tree, the **candidate**.

| It says | It does not say |
| - | - |
| on every input the baseline allowed, the two checked bodies give the same value | that JS, Go, Wasm or VM code of either revision computes that value |
| every input the baseline allowed is still allowed | anything about inputs the baseline did not allow |
| what the baseline promised of a result still follows from what the candidate promises | that either contract says what its author meant |
| which selected functions it could not compare, and why | that a function it could not compare changed, or did not |

`flick prove` without `--against`, `check`, `build` and `test` keep their behavior.

## 1. The two revisions

- **The baseline is one commit.** `<rev>` is resolved to a commit once, when the command starts. The report names the full hash. With `--watch` a save checks the candidate again; the baseline stays, also when the branch or tag `<rev>` named moves.
- **The candidate is the working tree**, with uncommitted and untracked files, as `flick prove` reads it. The report says whether it differs from its commit.
- **Each is a whole project of its own.** The project is the one `--project` or the current directory selects; the baseline's is at the same path from the repository's root. Each is loaded, resolved and checked with its own `flick.toml`, lock file and Flick dependencies. No type, contract, proof or certificate of one is an assumption of the other.
- **One exception, which the report names.** The packages of the target's package manager are those installed in the working tree, as for `flick diff`. If its manifest or lock file differs between the revisions, a function that reaches Flick code of such a package is `incomplete` with the reason `dependency-not-isolated`.
- **A broken revision gives nothing.** If the baseline has no project at the path, or either revision has an error, its diagnostics are reported and every selected function is `incomplete` with `baseline-broken` or `candidate-broken`.

## 2. Which functions are compared

**Selection.** A path selects the source modules at or under it in *either* revision, so the path of a deleted file is valid. Without paths, all source modules of both are selected; test and proof modules are not. In the selected modules these functions are selected, taken from the union of the two revisions:

- those the module exposes, in either revision;
- those with a contract, in either revision.

Every other function is a helper. It has no line of its own: a comparison unfolds it, and a change to it affects what reaches it. A new internal helper therefore asks for nothing.

**Matching.** Two functions are a pair when they have the same module and the same name. A rename is a removal and an addition; the command never guesses a pair. In a pair, arguments are matched by position, and their names do not matter. The number of arguments, their types, the result type and the effects of the arrows must be the same up to the names of type parameters: a function that starts to log can no longer be called where nothing may. A data type is the same when its module, name, parameters and constructors with their fields are.

**Unchanged functions.** A pair is `unchanged` when its checked definition, its contract and everything they reach are identical. Equal definitions need no proof, so an unchanged function may be outside the fragment of §4. All other pairs are **affected**, also when only a helper in another module changed. A file of the host that a binding names by a relative path is reached too, with the files a target takes in its place (`x.rt.mjs`, `x.go` or a system library beside `x.mjs`), and a file that one revision lacks is a difference; what such a file or inline host code imports is not followed, so a change only there leaves the function `unchanged`. Of a function with `@native`, a clause for another target than the project's is not compared; of one in the standard library, all clauses and the Flick body are, with everything they reach.

**The denominator.** The report counts every selected function. A function that was deleted, made private or lost its contract is selected through the baseline, so its line cannot disappear.

| Edit | Outcome (§5) |
| - | - |
| a function is added | `added`; its own contract is proved, nothing else is asked |
| a function is removed, or its module is | `changed`, `removed` |
| a function is renamed | the old name is `changed`, `removed`; the new one is `added` |
| an exposed function becomes private | `changed`, `no-longer-exposed`; callers lost it even if its body is the same |
| the type of an argument or of the result changes, or an effect is added or removed | `changed`, `signature` |
| an internal helper is added, removed or renamed | no line; the functions that reach it are affected |
| a clause is deleted | affected; an omitted clause is `true` (§3) |

## 3. The four obligations

For a pair let `P` be the conjunction of its `require` clauses, `Q` that of its `ensure` clauses, `x` the arguments and `r` any value of the result type. An omitted clause is `true`. Each obligation has its own evidence and its own line.

| | Obligation | A failure means |
| - | - | - |
| **own** | each revision meets its own contract, and some `x` has `P_old(x)` | the pair has no meaning to compare |
| **domain** | `P_old(x) → P_new(x)` | an input that was allowed is not any more |
| **guarantee** | `P_old(x) ∧ Q_new(x, r) → Q_old(x, r)` | callers lost a promise |
| **body** | `P_old(x) → old(x) = new(x)` | the function gives another result |

- **The comparison domain is `P_old`.** The candidate may allow more. What it does there is not compared, and the report names an input that only the candidate allows, if the search finds one.
- **They are independent.** `body` is about the two definitions, never about their contracts: two functions that meet the same weak contract may differ. `guarantee` is about the two contracts, never about the bodies: a weaker promise is reported even when the bodies are equal. `domain` and `guarantee` read only the clauses, so they are checked even when a body is outside the fragment. A refuted `own` stops the other three: a contract that its own body breaks is no basis for them. When `own` fails in more than one way it names the first of these: the baseline does not meet its contract, no input meets `P_old`, the candidate does not meet its contract.
- **Equality is of values.** `Bool` and `Int` are equal when they are the same; `Unit` always; tuples and data when they have the same constructor and equal fields; values of a type parameter when they are the same argument. No `Eq` instance is read.
- **Ranges.** Every intermediate `Int` of a body stays within `-2147483648..=2147483647`, or the value does not exist. An expression that leaves the range and comes back, as `n + 1 - 1`, fails `own`.
- **A clause is read over the integers**, as in `flick prove`: `0 <= n + 1` is true at 2147483647. A range is an obligation of a body and never of a clause, so an input is allowed when each clause is true of it over the integers. The arguments and `r` themselves are `Int`s. The program would wrap where a function that a clause names adds, so arithmetic there is refused (§4).
- **Each clause has the definitions of its own revision.** Before a clause is assumed or shown it is read with them for all inputs that the clauses before it leave: `P_old` for all arguments, `P_new` where `P_old` holds, `Q_new` for each `r` where `P_old` holds, and `Q_old` where both do. An `r` that no body returns counts. If `Q_old` calls a function that requires `0 <= r`, and no clause before it says so, `guarantee` is `unproved`: at a negative `r` the call is outside its contract. The way on is `ensure (fun r -> 0 <= r)` before it.
- **An unchanged contract needs no proof.** If both revisions have the same clauses in the same order, up to the names of parameters, and all that they reach is identical (§2), `domain` and `guarantee` are `proved`: the same clause has the same value in both. This holds of the whole contract and not of one clause. A clause that names the function itself reaches its body. `body` still assumes the clauses, so it is open when they cannot be read. The model shows the rule for arguments and results without functions in them. A function that takes or returns one is outside the fragment: its `own` is `refused` and it is `incomplete`, whatever these two lines say. A value of a type parameter may be a function too, and there the model shows `domain` and not `guarantee`.
- **No contract.** With no clause in either revision `domain` and `guarantee` hold with nothing to check. `body` is then about every value of the argument types, and `own` asks both bodies to stay in range on all of them. An unguarded `n + 1` fails `own`; the way on is a `require` in both revisions.
- **An impossible domain.** If no `x` has `P_old(x)`, every implication holds and says nothing. `own` is `empty-domain`; the warning for it in one revision is `FLICK-T146`. When neither a witness nor a certificate is found, `own` is `unproved`.

## 4. The fragment

An affected function is compared when both definitions and everything they reach are in `PureTotalV2` as the engine admits it (`logic/contract/term/extract.rs`, `logic/contract/defs.rs`):

- **types:** `Bool`, `Int`, `Unit`, tuples, data types without recursion, type parameters;
- **expressions:** literals, `let` of a name, `if`, `match` without guards, `not`, `&&`, `||`, comparison and `+`, `-`, unary `-` of `Int`, `==` of `Bool` and of data types whose constructors have no fields, constructors, total calls of admitted functions;
- **calls:** a function without a contract is unfolded. One with a contract is known by its contract in `own`, as in `flick prove`, and is unfolded in `body`: a summary does not say which value it returns. Its contract holds of `Int` arguments only, so a clause that calls it must show that each integer it passes is one. It must show the `require` clauses of the function as well: no obligation assumes a clause that does not.

Anything else that an affected function reaches makes it `incomplete` with `outside-fragment`, the place and the engine's reason:

| Refused | Example |
| - | - |
| recursion, direct or mutual | a loop over `List` |
| effects, mutable variables | `->{Async}`, `let mut` |
| `foreign` functions, and functions with `@native`, whatever their Flick body | `String.length`, `Int.max` where it has a clause |
| other types | `Float`, `BigInt`, `String`, `List`, functions as arguments or results |
| other operators | `*`, `/`, `%`, `++`, `==` on data with fields |
| an operator or method whose instance is not known to be the built-in one | `Numeric` of a type parameter |
| a guard, or a pattern in a `let` | `(n, _) if n > 0` |
| code that exists for some targets only | a body under `when` |
| arithmetic of a helper or of a class method in a clause; in the clause itself it is allowed | `require (total a b <= 10)` where `total` adds |

A function with `@native` is refused although its Flick body could be read: the host code is what runs, and the comparison would not be about it (#2237 compares the two).

## 5. Outcomes

**Of an obligation.**

| Status | Meaning |
| - | - |
| `proved` | the independent checker accepted a certificate |
| `refuted` | a concrete input shows the failure, and evaluating both revisions at it confirms it |
| `unproved` | no certificate was found, and no input was confirmed. The statement may be true |
| `refused` | outside the fragment (§4) |
| `exhausted` | the budget of steps, depth, paths or arithmetic ran out. Nothing is proved |
| `invalid` | a certificate was made and the checker rejected it. This is a fault of the tool, not of the code, and says nothing about the statement |
| `empty-domain` | only of `own`: a certificate shows that no input meets `P_old` |
| `not-checked` | `own` is `refuted` or `empty-domain`, so the statement has no meaning yet |

`refuted` needs a replay. An assignment the solver suggests and the evaluation does not confirm is `unproved`. A counterexample to `guarantee` is a **contract witness**: its `r` is a value the new promise allows, not one a body returned. The report never calls it a behavior.

**Of a function.**

| Outcome | When |
| - | - |
| `unchanged` | the pair is identical with all it reaches (§2) |
| `preserved` | all four obligations are `proved` |
| `added` | only the candidate has it, and its own contract, if any, is proved |
| `changed` | at least one obligation is `refuted` (`own`: see §6), or the function is `removed`, `no-longer-exposed` or has another `signature` |
| `incomplete` | anything else |

**Of the command.** `preserved` when every selected function is `unchanged`, `preserved` or `added`; `changed` when one is `changed`; else `incomplete`. If no function is selected in either revision the outcome is `incomplete` with `empty-selection`. That differs from a selection in which nothing is affected, which is `preserved` and says `0 affected`.

**Exit codes**, as for the other commands:

| Code | When |
| - | - |
| `0` | the outcome is `preserved` |
| `1` | the outcome is `changed` or `incomplete`; the revision is unknown, Git is missing or the directory is in no repository (`FLICK-P025`); a path is in neither revision (`FLICK-P001`) |
| `2` | the arguments or `flick.toml` of the working tree are wrong |
| `3` | an internal error |

`changed` and `incomplete` share a code and differ in the report's `outcome`. A CI job fails on both.

## 6. Decision table

`consume` requires `0 <= used && used <= available`, ensures `0 <= remaining && remaining + used == available`, and its baseline body is `if used == available then 0 else available - used`. A dash is an obligation that is proved.

| Change | own | domain | guarantee | body | Outcome |
| - | - | - | - | - | - |
| the body is `available - used` | — | — | — | — | `preserved` |
| the same body, and it ensures only `0 <= remaining` | — | — | `refuted` | — | `changed` |
| both ensure only `0 <= remaining`, and the new body is `available` | — | — | — | `refuted` at `(1, 1)`: `0`, `1` | `changed` |
| the boundary moves: `if available <= used then 1 else available - used`, both ensure `0 <= remaining` | — | — | — | `refuted` at `(0, 0)`: `0`, `1` | `changed` |
| it requires only `0 <= used` | `refuted` at `(-2147483648, 1)`: the range, where the baseline allowed nothing | `not-checked` | `not-checked` | `not-checked` | `incomplete` |
| it requires `0 <= used && 0 <= available`, ensures `remaining == (if available < used then 0 else available - used)`, and does so | — | — | — | — | `preserved`, and the wider domain is named |
| it also requires `used == 0` | — | `refuted` at `(1, 1)` | — | — | `changed` |
| `available - used + 1 - 1` | `refuted` at `(2147483647, 0)`: the range | `not-checked` | `not-checked` | `not-checked` | `changed` |
| the last `ensure` is deleted | — | — | `refuted` | — | `changed` |
| both require `used < 0 && 0 < used` | `empty-domain` | `not-checked` | `not-checked` | `not-checked` | `incomplete` |
| the baseline does not meet its contract | `refuted` in the baseline | `not-checked` | `not-checked` | `not-checked` | `incomplete` |
| both have the effect `Host.Console`, and the new body logs another text | `refused` | — | — | `refused` | `incomplete` |
| the budget runs out in `body` | — | — | — | `exhausted` | `incomplete` |
| the certificate of `body` is altered | — | — | — | `invalid` | `incomplete` |

A refuted `own` is `changed` only when the candidate breaks what the baseline met, at a confirmed input the baseline allowed. When the baseline fails, or the candidate fails only at inputs the baseline did not allow, the outcome is `incomplete`: the first has nothing to preserve, the second is an error of the new contract.

## 7. Reports

Both reports come from one value, so they agree on the scope, the outcomes and the reasons. The example compares one module: `consume` lost its needless branch, the boundary of `reserve` moved, `label` now builds a `String`, `refund` is gone, `restock` is new and three functions did not change.

The human report is on standard output, a line per function that is not `unchanged`, in the order of modules and names:

```text
Comparing with 0ee625f798c19b1f82dc078fc5f278df90a5c0ad (v0.5.0), the working tree has local changes

App.Inventory
  preserved   consume
  incomplete  label     body: outside the fragment: `++` on `String` is outside the domain
                          src/App/Inventory.fl:31:3
  changed     refund    removed
  changed     reserve   body: at available = 0, used = 0 it gave 0 and gives 1
  added       restock

8 functions selected: 5 affected, 3 unchanged
1 preserved, 2 changed, 1 incomplete, 1 added
Changed: `refund` is gone, `reserve` gives another result. Not a full comparison: `label` was not compared.
```

A changed contract has these lines. The last one is no failure: it names an input that only the candidate allows (§3).

```text
  changed     narrowed   domain: at n = 9 the input was allowed and is not any more
  changed     weakened   guarantee: at n = 4 the contract now also allows the result 5
  preserved   widened    it also allows n = 9, where nothing is compared
```

With `--diagnostics json` the same is one event of the stream on standard error:

```json
{
  "schema-version": 1,
  "type": "comparison",
  "compiler": "0.5.0",
  "domain": "PureTotalV2",
  "baseline": { "revision": "v0.5.0", "commit": "0ee625f798c19b1f82dc078fc5f278df90a5c0ad" },
  "candidate": {
    "commit": "3b52d0ed9e898ad1810349c505a706b4506f6313",
    "dirty": true,
    "digest": "sha256:af043b9036e638a2c666ae8e0bdd4572936fc0e0de7eb5f5966bda52266cbde0"
  },
  "scope": { "project": ".", "paths": ["src/App/Inventory.fl"] },
  "outcome": "changed",
  "selected": 8,
  "counts": { "unchanged": 3, "preserved": 1, "changed": 2, "incomplete": 1, "added": 1 },
  "functions": [
    {
      "module": "App.Inventory", "name": "consume", "outcome": "preserved",
      "obligations": { "own": "proved", "domain": "proved", "guarantee": "proved", "body": "proved" }
    },
    {
      "module": "App.Inventory", "name": "label", "outcome": "incomplete", "reason": "outside-fragment",
      "obligations": { "own": "refused", "domain": "proved", "guarantee": "proved", "body": "refused" },
      "detail": "`++` on `String` is outside the domain",
      "at": { "revision": "candidate", "file": "src/App/Inventory.fl", "line": 31, "column": 3 }
    },
    { "module": "App.Inventory", "name": "refund", "outcome": "changed", "reason": "removed" },
    {
      "module": "App.Inventory", "name": "reserve", "outcome": "changed", "reason": "body",
      "obligations": { "own": "proved", "domain": "proved", "guarantee": "proved", "body": "refuted" },
      "counterexample": {
        "kind": "behavior",
        "arguments": { "available": "0", "used": "0" },
        "baseline": "0", "candidate": "1"
      }
    },
    { "module": "App.Inventory", "name": "restock", "outcome": "added" }
  ]
}
```

- **What was compared.** Two reports are of the same comparison when `compiler`, `domain`, `baseline.commit`, `candidate.digest` and `scope` are the same. A reader that wants a report on a certain commit asks for its hash in `candidate.commit` and for `dirty` to be `false`.
  - `candidate.commit` is the commit checked out in the working tree, and is missing where there is none. `dirty` says that the repository has a change which that commit lacks, also a file git does not track.
  - `candidate.digest` is of the files the comparison read: `flick.toml`, `flick.lock`, all modules of the project, those they reach in the repository, and the files of the host that a binding names by a relative path. It is the same for the same files in another directory or commit. For the standard library it has the texts of its modules, and a package that Flick fetched stands in `flick.lock` by its hash.
  - Of the packages of the target's package manager it has the Flick modules, and the manifest and lock file of the project (`package.json`, `package-lock.json`), which decide `dependency-not-isolated`. The version of an installed package and its other files are not in it: the comparison is of its Flick modules.
  - It has all modules of the project, so it also changes with one that no selected function reaches. A file that only a plugin reads (`fs-read`) is the exception: it can change what is compared and leaves the digest as it is.
  - `scope.project` is the directory of the project from the top of the repository, `.` for the top itself, and `scope.paths` has the paths of the command from the project, none for the whole project.
  - `domain` names the rules of the proofs: a certificate carries the name and the checker refuses another. A corrected rule may keep it, so `compiler`, the version of Flick, is needed beside it. Two development builds of one version have the same `compiler`: it tells releases apart, not builds.
- `unchanged` functions are counted and not listed.
- The diagnostics of a revision with an error come before the report.
- Arguments have the names of the working tree; those of `own` have the names of the revision that does not meet its contract.
- In a `counterexample`, `baseline` or `candidate` is missing where it was not evaluated, and `null` where an `Int` leaves its range, so that there is no value.
- `file` is the path as `git show <commit>:<file>` takes it for the baseline, and as a diagnostic shows it for the candidate.
- `reason` is one of `body`, `domain`, `guarantee`, `own`, `removed`, `no-longer-exposed`, `signature`, `outside-fragment`, `unproved`, `exhausted`, `invalid-certificate`, `empty-domain`, `baseline-broken`, `candidate-broken`, `dependency-not-isolated` and `empty-selection`. The last is a reason of the command, not of a function; when the baseline or the candidate is broken and no function is selected in the other, that is the reason of the command.
- `counterexample.kind` is `behavior` for `body` and `own`, `input` for `domain` and `contract` for `guarantee` (§5). Only `behavior` has `baseline` and `candidate`. `contract` has `result`, the value that the new promise allows: `{ "kind": "contract", "arguments": { "n": "4" }, "result": "5" }`.
- `also-allows` has the arguments of an input that only the candidate allows: `{ "n": "9" }`. The human report has it for a `preserved` function; the line of another is about what failed.
- `invalid-certificate` is never written as a refuted theorem: it has no counterexample, and the human report asks to report a fault of Flick.

## 8. Trust boundary

**Checked again.** Each `proved` has a certificate that `logic/contract/verify/` accepts without the search that found it. Each `refuted` has a replayed input.

**Trusted:**
- Git, for the files of the commit;
- the parser, the checker and the lowering to IR, for both revisions, and the extraction of terms from the IR (`logic/contract/term/`);
- the independent checker itself;
- the identity of definitions that makes a function `unchanged`;
- the matching of §2, which is by name and is no proof that an author meant the same function.

**Outside the claim.** A result is about checked source definitions. The optimizer, the backends, the runtimes and the hosts run after them; `flick test` and the reference model examine those.

**What the model has to state (#2230).** The table below names the theorems for each.
1. If the four obligations hold of two definitions of λPT, then in every context that meets `P_old`, replacing the old definition with the new one keeps the value and every promise of `Q_old`.
2. How a clause is read where a result in it is not an `Int`. It is read over the integers, as in `flick prove`, on both sides of an obligation.
3. Equality of values at a type parameter is identity of the argument.
4. Unfolding a contracted callee in `body` and summarizing it in `own` are both sound for the same pair.

**What is in the model.** The Lean development covers `PureTotalV1` ([`proofs.md` §11](proofs.md#11-trust-boundary)), the contract checker of one revision ([§12](proofs.md#12-the-contracts-of-puretotalv2)), and in `formal/Formal/Revision/` what may be concluded of two. Each revision is a program of its own there, and neither gives the other a fact. `Revision/Obligations.lean` states the four obligations.

| Item | Theorem | It says |
| - | - | - |
| 1 | `Run.alike` | where the definitions of two programs match pair by pair, a term has the same value in both. A definition that reaches itself is compared with itself taken as matched, since each call of a finite run is a shorter run |
| 1 | `preserved` | from `own`, `domain` and `body`: at all arguments `P_old` allows, both bodies have one and the same value, and it keeps the promises of both contracts |
| 1 | `still_promised` | from `own`, `domain` and `guarantee` without `body`: whatever the new body returns, it keeps the old promise |
| 1 | `Run.kept` | a term that calls each changed function inside its old contract has the same value after the change |
| 3 | `Den.unique` | two bodies with the same symbolic result return the same value; at a type parameter that is the same argument |
| 4 | `Run.unfolded`, `Own.unfolded` | unfolding every function with a contract changes no value, and what a contract promises is true of the value found so |
| §2 | `Unchanged.returns` | an unchanged function, also a recursive one, gives the same values in both revisions, and has none in the one where it has none in the other |
| §2 | `Unchanged.allows`, `Unchanged.promises` | its contract allows the same arguments and promises the same of a result |
| §2 | `unchanged_sound` | the search for what a function reaches accepts only unchanged functions |
| §3 | `preserved_free` | without `require` clauses, `own` of each side and `body` are all there is to show |
| all | `compared` | if the checker accepts the contract of the function in each revision and the statements of `domain`, `guarantee` and `body`, then at all arguments `P_old` allows, `P_new` allows them, both bodies have one and the same value, and it has what both contracts promise. No obligation is left to assume |
| all | `compared_contracts` | the same without `body`: whatever the new body returns has what the old contract promises |
| all | `Pair.compared` | the same of a pair that the compiler lowered and compared, with its certificates and without the hypotheses below: a check decides them |
| all | `Pair.asks_sound` | if the check passes, the questions the model makes of the pair are those the compiler asked |
| **own** | `Inhabited.of_allowed` | arguments at which each `require` evaluates to `true` are allowed, so the contract allows some |
| **own** | `not_inhabited_of_never`, `not_inhabited_of_vacuous` | the contract allows none: if the checker accepts that a function whose value is always `false` promises `true` under the same `require` clauses, which is what the compiler asks, or if it reports that no path reaches the body |
| **domain** | `domain_of_statement` | an accepted statement shows it, if the contract of each revision is accepted. `domain_of_premised` asks less of the new one: that its clauses are admitted where the old ones are true |
| **guarantee** | `guarantee_of_statement` | an accepted statement shows it, if the `ensure` clauses of both revisions are admitted for any result: the new ones where `P_old` is true, the old ones where `P_old` and `Q_new` are |
| **domain** | `domain_of_same` | clauses of the same code that reach only what is unchanged need no certificate. The two contracts are accepted, and the arguments may have functions in them. For `guarantee` it is `Unchanged.promises`, for values without functions |
| **body** | `sameBody_of_accepted` | if the checker accepts the contract of the function in each revision and the statement about both bodies, and `domain` holds, then the new body has the value of the old one at all arguments `P_old` allows. This is so for clauses read over the integers (`exact`), and for clauses that have a value only where each result is an `Int` (`ranged`) |
| 2 | `Allows.exact` | a clause that is true in the second reading is true in the first, so the statement about both bodies assumes no more than the program allows |
| 2 | `session_admitted`, `checkFn_required` | in a clause that the checker accepted, each result of a definition that the clause names is an `Int`. This is the condition under which the definitions may be put in place (`Admitted`) |
| 3 | `Image.same` | two results that are equal whichever `Int`s stand for the values of type parameters are the same value, so the statement may take each type parameter as `Int` |
| **body** | `equalTerm_same` | the comparison by constructors and fields is `true` exactly for one and the same value |

`Revision/Examples.lean` has pairs that fail one obligation and pass others: `body` refuted under equal weak contracts, `domain` and `guarantee` refuted under equal bodies, the rows of §6 with `(1, 1)` and `(0, 0)`, two helpers that swap their names under a caller that nobody touched, a renamed parameter of a recursive function, and De Morgan's law shown by evaluation at every `Bool`, which knows nothing of the checker.

`Revision/BodyExamples.lean` is about the statement of `body`. Accepted: a generic pair with a helper, a data type that each revision declares in its own way, constructors in another order (a certificate has the cases in the order of the new revision), a parameter that only one revision names, and a branch that a clause makes dead. Refused, whatever the certificate: the assumption dropped, the sides swapped, one branch changed, and `x + 1 - 1` against `x`, which give the same value (§3). `helper_wraps` shows why a clause has to be admitted: `require (total x 1 <= 10)` wraps in the program and does not once `total` is put in place, so the statement is accepted for two bodies that differ. The checker accepts no certificate of that contract (`helper_refused`).

`Revision/ContractExamples.lean` is about `domain` and `guarantee`. Five pairs have all obligations shown by certificates: one with a wider `require` and another promise, one where a clause calls a function within its contract only because of the clauses in front of it, a generic one, one with a parameter that no revision names, and one whose clauses look into a type that the revisions declare in another order (`reordered_compared`). No certificate proves that a narrower contract allows what the old one did (`narrowed_never`). `unchecked` shows why the clauses have to be admitted for any result: the promise `r <= succ r` is kept by both bodies, and over the integers it is always true, so the statement of `guarantee` is accepted for a new contract that promises nothing. The largest `Int` is a result that the new contract allows, and there `succ` wraps and the old promise is false. No certificate admits that promise for any result (`unchecked_refused`).

`FormalCert/Gen/Revision.lean` has five pairs as the compiler lowers them, with what `project/comparison/pairs.rs` asked of each and the certificates it found: a wider `require` with another promise, a private data type of one name in both revisions, constructors in another order, a parameter without a name in each revision, and a generic function. `just formal-proofs` writes the file, and a test of `flick-core` fails when it is stale. For each pair Lean checks three things, and `Pair.compared` then says all of `compared` with nothing assumed:
- **The questions are the same** (`Pair.asks`). A comparison asks seven: whether the clauses are admitted, four times, and the statements of `domain`, `guarantee` and `body`. The model makes each from the two functions, and it has to be the one that the compiler asked. Only the names that a term binds itself may differ. Those of parameters, constructors and data types are the same, and no two of them share a number.
- **The certificates are accepted** (`Pair.accepts`), those of the seven questions and of the contracts in both revisions.
- **The hypotheses hold** (`Pair.check`): `Comparable`, `Separate` and `Free`.

Refused there: `domain` with the sides swapped and `guarantee` without the new promise, each because it is another question, because the certificate does not fit it, and because it is false at arguments written by hand; and the certificate of one obligation offered for another.

**An impossible `P_old`.** `compared` is about the arguments that `P_old` allows. If it allows none, `compared` says nothing, and `domain`, `guarantee` and `body` hold of any new function (`says_nothing`). So the command asks for it apart and answers `empty-domain`. Each of the five replayed pairs allows some arguments (`formal/FormalCert/Revision.lean`, with values written by hand). For its own witness the compiler does not evaluate the clauses: the checker accepts that they are true of it.

**How a clause is read** (item 2). The comparison reads clauses over the integers (`exact` of `Contract/Run.lean`), those it assumes and those it has to show. §3 has the rule. The range of a result is an obligation of a body alone. So `require (x + 1 > x)` is true of every `Int`, the largest among them. What a clause calls is a function of the program, and computes as the program does. The certificates show the obligations in this reading, and `sameBody_of_accepted` also for clauses that have a value only where each result is an `Int`.

**What is not, and is open:**
- **`body` without the other obligations.** `sameBody_of_accepted` asks for `own` of both revisions and for `domain`. If one of them is `unproved`, a `proved` in `body` is not covered: a new body may have no value at an argument that only the old contract allows. `sameBody_of_statement` asks for less, that the new body has a value of its type wherever `P_old` holds.
- **A refuted obligation.** Nothing is proved of a witness. The checker evaluates the clauses and the bodies at its values.
- **The making of the statements.** The model closes bodies and clauses and builds the statements by its own functions (`Revision/Close.lean`, `Revision/Statement.lean`, `Revision/Contracts.lean`), after `closed.rs`, `equality.rs` and `implication.rs`. That both make the same ones is compared on the five replayed pairs, and no theorem says it of every pair. As there, the parameters of a statement are those of the old function for `body` and `guarantee` and of the new one for `domain`, a term with other names or types for them is applied to them, and of two declarations of a data type that both revisions have the first counts: that of the new revision for `body` and `domain`, of the old one for `guarantee`. A pair for which the statement is not made, for a lack of steps or a budget, is `incomplete` and outside the theorem, and so is the search for a difference.
- **What the compiler knows of a pair before it proves anything.** These are hypotheses of `compared`, and no certificate is about them. For the replayed pairs `Pair.check` decides them; for any other:
  - *The type of the functions* is the same in both revisions, and each data type in it is declared the same way up to the order of its constructors (`Comparable`). The compiler finds that from the interfaces (`same_signature` in `project/comparison/identity.rs`). The types of the model have no capture rows, so how those are compared is outside it.
  - *No name twice.* No declaration has two constructors of one name, and no function two parameters of one name (`Comparable`). `FLICK-R008` and `FLICK-S012` see to it.
  - *The names of parameters* (`Asked`, `Free`). A parameter that the source does not name is `$unusedN` in the terms and `_N` in a statement, and the result is `_N` for `N` parameters (`named` and `nameless` in `logic/contract/closed.rs`). No source can write `_N` for a name (`FLICK-S021`), and none starts with `$`, so no term looks one up.
  - *The names of data types* (`Separate`). A type that both revisions share, because the parameters reach it, or for `ensure` and `body` the parameters and the result, keeps its name. Every other one gets the name of its revision, with a space in it that no module has (`Apart` in `logic/contract/closed.rs`). In the model names are numbers and a renaming keeps them apart. It follows that the clauses of one revision change no declaration that the other one uses (`Separate.apart_new`, `Separate.apart_old`).
- **The range of each intermediate result.** `own` in the model speaks of the value. The checker also shows the ranges, and `hidden_range` is why it must: `x + 1 - 1` agrees with `x` at every `Int` and leaves the range on the way.
- **Functions as values.** What is said of unchanged functions is about arguments and results without a function in them. With one they are the same up to the code in it (`Unchanged.returns_alike`).
- **The Rust code of the comparison.** The model follows its rule for definitions, contracts and data types. The terms of the model do not carry the types of their parts, which the compiler compares too. The files of the host, modules with parameters and the shared standard library are outside the model. So is the canonical form of a definition: that `canonical_body` forgets only names, places and what changes no value, as `@inline`, is trusted.
- **Clauses for the host.** The model has one body for each name. The clauses of `@native`, and which of them a target takes, are outside it; of a function in the standard library the compiler compares every clause and the Flick body, so more than the model there and never less.

## 9. Relation to other work

- #650 and #773 own the meaning of `require` and `ensure`. This page adds no clause and changes no rule for one revision.
- #1152 compares programs an optimizer finds. Here a person supplies both, and nothing is searched for.
- `flick diff` compares interfaces. It reports a changed type or a removed name of the public API and says nothing of values; a comparison here never replaces it.
