---
title: Checking a refactoring
description: Compare a change with a Git revision using flick prove --against, and see whether each function still does what its callers rely on.
---

`flick prove --against <rev>` compares the functions of your working tree with
those of a Git revision. For each function that changed it asks whether the new
one accepts every input the old one accepted, promises at least as much, and
returns the same result. An answer is a proof for all inputs or an input that
shows the difference. If the command finds neither, it says so.

## Try it

[`examples/verified-refactoring`](https://github.com/bondiano/flick-lang/tree/main/examples/verified-refactoring)
has one function with a [contract](../../reference/proofs/#function-contracts):

```flick
/// How many of the `available` parts an order for `asked` gets.
take : Int -> Int -> Int
let take available asked
where
  require (0 <= available && 0 <= asked)
  ensure (fun taken -> 0 <= taken && taken <= available)
  ensure (fun taken -> taken <= asked)
=
  if asked <= available then asked else available
```

Its directory `changes/` has three changes to it. The first moves the decision
into a helper with a type of its own:

```flick
type Answer = Whole | Part Int

answer : Int -> Int -> Answer
let answer available asked = if available < asked then Part available else Whole

take : Int -> Int -> Int
let take available asked
where
  require (0 <= available && 0 <= asked)
  ensure (fun taken -> 0 <= taken && taken <= available)
  ensure (fun taken -> taken <= asked)
=
  match answer available asked with
  | Whole -> asked
  | Part some -> some
```

The second keeps the body and deletes the last `ensure`. The third is the first
with a mistake in its last line, `| Part _ -> 0`: an order for more than there
is gets nothing. Run all three from the directory of the example:

```sh
./review.sh
```

The script makes a Git history in a temporary directory, with the example as the
baseline, and deletes it at the end. Your own checkout and branch stay as they
are. This is what it finds:

| Change | `flick check` | `flick test` | `flick prove` | `flick prove --against` |
| - | - | - | - | - |
| `preserving` | passes | passes | passes | preserved |
| `weaker-promise` | passes | passes | passes | changed: the contract allows more results |
| `wrong-result` | passes | passes | passes | changed: another result for some orders |

Each command answers its own question:

- `flick check` finds that the types fit.
- `flick test` runs the program on the inputs someone thought of. The test of
  the example orders fewer parts than there are.
- `flick prove` proves that a function meets the contract it has now. Zero parts
  meet this one.
- `flick prove --against` compares the function with what it was. The text may
  differ, as in `preserving`: what counts is the value for each input.

## Read the report

For `wrong-result` the report is:

```text
Comparing with b8fba23a1695de016fca4e818e98fd546cb666ac (baseline), the working tree has local changes

App.Stock
  changed     take   body: at available = 1, asked = 2 it gave 1 and gives 0

1 function selected: 1 affected, 0 unchanged
1 changed
Changed: `take` gives another result.
```

Each function that is not `unchanged` has a line with one of these outcomes:

| Outcome | Meaning |
| - | - |
| `unchanged` | the definition, the contract and everything they reach are the same. These are counted and not listed |
| `preserved` | all four statements below are proved |
| `added` | only the working tree has it, and its own contract is proved |
| `changed` | an input shows a difference, or callers cannot use it as before: it is gone, no longer exposed, or has another type or effect |
| `incomplete` | the command could not decide. The function may be the same or not |

A pair of functions is `preserved` when four statements are proved:

| Name | Statement |
| - | - |
| `own` | each revision meets its own contract, and some input meets the old `require` |
| `domain` | each input the old `require` allowed is still allowed |
| `guarantee` | what the old `ensure` promised follows from the new one |
| `body` | on each input the old `require` allowed, both give the same result |

The first is a check of feasibility. A contract that no input meets, such as
`require (n < 0 && 0 < n)`, would make the other three true and empty, so the
command reports `empty-domain` and stops there. It also stops when a function
breaks its own contract.

`guarantee` reads only the contracts. For `weaker-promise` the report says that
`the contract now also allows the result 1`. No body returns it. A caller that
relied on the deleted promise has lost it all the same.

The candidate may accept more than before. The report then names one such input,
and nothing is compared there.

The command exits with `0` when every selected function is `unchanged`,
`preserved` or `added`, and with `1` when one is `changed` or `incomplete`, when
nothing is selected, or when it does not find the revision or a path. Wrong
arguments or a wrong `flick.toml` give `2`.

## What is compared

- **The baseline** is the commit that `<rev>` names when the command starts. It
  is read with its own `flick.toml`, `flick.lock` and dependencies. With
  `--watch` each save compares again with the same commit.
- **The candidate** is the working tree, with files you have not committed.
- **Paths** select modules in either revision:
  `flick prove --against main src/App/Stock.fl` works for a file you have
  deleted too. Without paths, all source modules are selected. Test and proof
  modules are not.
- **Functions:** those that a selected module exposes, and those with a
  contract, in either revision. A private function without a contract has no line
  of its own. It is compared through the functions that call it, so a change to
  a helper in another module counts.
- **Names:** two functions are a pair when the module and the name are the same.
  After a rename the old one is `changed` with the reason `removed`, and the new
  one is `added`.
- **Without a contract** a function is compared on every value of its argument
  types.

An `unchanged` function needs no proof, so it may use anything the language has.
An affected one has to stay within what the prover reads: `Bool`, `Int`, `Unit`,
tuples, data types without recursion and type parameters; `if`, `match`, `let`,
comparison, `+` and `-`; and calls of functions that do the same. Recursion,
effects, `String`, `Float`, `List`, `*`, `/`, `%` and `foreign` or `@native`
functions are outside. The function is then `incomplete`, and the report has the
place and the reason. The
[specification](https://github.com/bondiano/flick-lang/blob/main/docs/formal/revision-comparison.md#4-the-fragment)
has the full list.

## Decide what to do

**`changed`, and you did not mean it.** The report has the input. Put it in a
test, then correct the function.

**`changed`, and you meant it.** The command has no switch to accept a
difference. Name it in the description of the change, look at every caller, and
keep the report with the review. The new revision is the baseline of the next
change. When a change does two things, make two commits: the refactoring, which
is `preserved`, and the change of behavior.

**`incomplete`.** Nothing was found out, so rely on tests and review, or help the
prover:

| Reason | What you can do |
| - | - |
| `outside-fragment` | move the part the prover can read into a function with a contract, in a commit before the refactoring |
| `own`, `unproved` | add what is missing to `require` or `ensure`, in a commit before the refactoring |
| `empty-domain` | correct the `require` that no input meets |
| `exhausted` | give the function fewer branches: they multiply |
| `candidate-broken` | correct the errors that stand before the report |
| `baseline-broken` | compare with a revision that has no errors |
| `dependency-not-isolated` | change the packages of the package manager in a commit of its own |

**A new public API.** `added` asks only that the function meets its contract. To
replace a function, add the new one first and remove the old one later. The
removal is `changed`, and that is the moment to look for its callers.

## What a result promises

`preserved` is a statement about the two checked definitions, for every input
that the old `require` allowed. It holds under these conditions:

- The compiler and the runtimes that run the program are trusted, as is the
  reading of the program into the prover. No code of a target was compared.
- `require` is not checked when the program runs. For an input it does not
  allow, the result says nothing.
- Time and memory are not compared.
- The contract may not say what you meant.

[Lean](https://github.com/bondiano/flick-lang/blob/main/docs/formal/revision-comparison.md#8-trust-boundary)
proves that the rules of the comparison are sound for a model of the language.
Tests remain the check of the program as it runs.

## Use the report in a tool

With `--diagnostics json` the comparison is one line of standard error, the event
with `"type": "comparison"`. For `wrong-result` it is, laid out for reading:

```json
{
  "schema-version": 1,
  "type": "comparison",
  "compiler": "0.5.0",
  "domain": "PureTotalV2",
  "baseline": {
    "revision": "baseline",
    "commit": "b8fba23a1695de016fca4e818e98fd546cb666ac"
  },
  "candidate": {
    "commit": "b8fba23a1695de016fca4e818e98fd546cb666ac",
    "dirty": true,
    "digest": "sha256:4ab323946ca5f21221e406a35082a580e1fa600a0fa1acea46e621e2cfc3b67c"
  },
  "scope": { "project": ".", "paths": [] },
  "outcome": "changed",
  "selected": 1,
  "counts": { "unchanged": 0, "preserved": 0, "changed": 1, "incomplete": 0, "added": 0 },
  "functions": [
    {
      "module": "App.Stock",
      "name": "take",
      "outcome": "changed",
      "reason": "body",
      "obligations": {
        "own": "proved",
        "domain": "proved",
        "guarantee": "proved",
        "body": "refuted"
      },
      "counterexample": {
        "kind": "behavior",
        "arguments": { "available": "1", "asked": "2" },
        "baseline": "1",
        "candidate": "0"
      }
    }
  ]
}
```

- `outcome` tells `changed` from `incomplete`, which have the same exit code.
- `selected` is the sum of `counts`. `functions` has each function that is not
  `unchanged`.
- `baseline.commit`, `candidate` and `scope` say what was compared. `dirty` is
  `true` when the working tree has a change that its commit lacks, and `digest`
  is a hash of the files that were read.
- An obligation is `proved`, `refuted`, `unproved`, `refused`, `exhausted`,
  `invalid`, `empty-domain` or `not-checked`.
- `counterexample.kind` is `behavior` for two results, `input` for an input that
  is no longer allowed, and `contract` for a result that only the contract
  allows.

The [specification](https://github.com/bondiano/flick-lang/blob/main/docs/formal/revision-comparison.md#7-reports)
has every field and reason. A reader should refuse a `schema-version` it does not
know.

## Compare in CI

The example has a
[workflow](https://github.com/bondiano/flick-lang/blob/main/examples/verified-refactoring/.github/workflows/prove.yml)
for GitHub Actions. Copy it to `.github/workflows/` of your project. It compares
a pull request with the commit it would be merged into, writes the report to the
summary of the run and fails on `changed` and on `incomplete`. It is given no
secrets and may only read the repository.

Start without making it a required check. A pull request that changes behavior on
purpose fails it, and so does one the prover cannot read.
