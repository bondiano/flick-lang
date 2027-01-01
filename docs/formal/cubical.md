# Proofs across representations: experiments in cubical type theory

Can a library author prove a law once and reuse it when a protocol or a
collection changes its representation? This page records experiments on that
question (#2420). In cubical type theory an equivalence of two structures is
a path between them, and a proof of one is *transported* to the other. The
control is the same work in Lean with ordinary maps and relations.

Nothing here is a feature of Flick. No conversion, cast, erasure or syntax
follows from it, and no build or check of Flick runs it: the prover has its own
Nix shell beside the flake.

| Part | Where |
| - | - |
| Cubical Agda sources, what must be refused, a compiled program | `cubical/` ([README](../../cubical/README.md)) |
| The prover, pinned | `cubical/shell.nix`, by the `nixpkgs` revision of `flake.lock` |
| A theorem bound to the machine that Flick publishes | `cubical/bind/` |
| Four edits of both proofs, and a script that measures them | `cubical/edits/` |
| The control in Lean | `formal/Formal/Representation.lean`, `formal/Formal/Representation/` |
| Axiom pins of the control | `formal/Formal/Axioms/Representation.lean` |

## 1. The rules, side by side

*λPT* is the logic of `proof` ([proofs.md](proofs.md)), *TypeIndex* the calculus
of type-level computation ([type-level.md](type-level.md)). *Lean* is Lean 4
with a relation written by hand. *AnTT* was read and not run: its column
repeats the overview of its repository at commit `3237c1496bb7`.

| | λPT | TypeIndex | Lean | Cubical Agda 2.8.0 | AnTT |
| - | - | - | - | - | - |
| Conversion | β, ζ, ι; no η | β, ι by need; a call that waits equals only the same call | β, δ, ι, η, proof irrelevance | β, η, and the rules of the interval | typed; η for functions and records |
| Logical equality | a judgment of the logic, `funext` a rule | none; only conversion | `Eq`, with `propext`, `Quot.sound` and choice as axioms | a path, `funext` and univalence are programs | a path, univalence computes |
| Two proofs of one equality | not expressible | not expressible | always equal (`Prop`) | may differ | may differ |
| Universes | none: type variables are rigid | kinds, no tower | `Prop` impredicative, `Type u` predicative | `Type ℓ`, predicative, polymorphic levels | `Type ℓ`, predicative, prenex levels |
| Π, Σ | no; functions and products | no | yes | yes | yes |
| Data | a type that does not name itself, and `List` | strictly positive kinds | strictly positive families | strictly positive families and higher constructors | strictly positive and higher, by its signatures |
| Elimination | `match`, once for each variable | `match` | recursors; `match` is elaborated | `match`, checked by the same program | eliminators in the kernel |
| Termination | every term ends: a function or a lemma uses itself only at the rest of a list that it split | structural on one parameter | structural or well-founded, elaborated to recursors | its own checker, trusted | none needed: no recursion in the kernel |
| Opacity | definitions folded in lemmas | bodies hidden by an interface | `irreducible`, `opaque` | `opaque`, `abstract` | sealing |
| Interval and composition | no | no | no | De Morgan interval, `transp`, `hcomp`, `Glue` | Cartesian interval, `coe`, `hcom`, V types, extension types |
| Erasure | the whole proof | the whole index | `Prop` and types | `@0`, and only in the erased variant (§3) | not evaluated |
| Who checks | `logic/check.rs`; its rules are proved sound | `checkConv`, proved sound | a separate kernel | one program: no separate kernel | a separate kernel, and a second one |

**Two presentations.** Cubical Agda follows Cohen, Coquand, Huber and Mörtberg:
the interval is a De Morgan algebra with `∧`, `∨` and `~`, transport goes from
`0` to `1` only, a face is `i = 0` or `i = 1`, and univalence comes from `Glue`.
In the Cartesian presentation the interval has no such operations. There
`coe` and `hcom` go from any `r` to any `s`, a diagonal `r = s` is a face too,
and univalence comes from V types or from `Glue`. A reversal of a path is a
program there and an operation of the interval here, so a proof term does not go
from one tool to the other. The statements of §2 to §5 use neither.

**What metatheory covers.** [Normalization for cubical type theory](https://arxiv.org/abs/2101.11479)
is proved for the *Cartesian* theory with Π, Σ, paths, `Glue` and a higher
inductive circle. From it follow a decision procedure for conversion and the
injectivity of type constructors. Its authors leave out universes and the
changes for the De Morgan theory, and expect the argument to carry over to
both. [Canonicity](https://arxiv.org/abs/1607.04156), that a closed
number computes to a numeral, is proved for the De Morgan theory. Neither covers
Cubical Agda as it is used here: indexed families, set quotients,
`match` with its checker of termination, levels, `--erasure`. For the tool
these are tested properties. This matters in §3, where a closed term of `Bool`
does not compute.

**When a tool cannot do it.** A case that a tool cannot express or check is
recorded with its message, in `cubical/refused/` or here. The claim is then made
in Lean with a relation, or left open by name. No axiom takes its place.

## 2. Flick's judgments, each in its place

`cubical/src/Flick/Judgments.agda` has one example for each.

| In Flick | What it says | Here | Computes |
| - | - | - | - |
| `same_type (Rep Number) Int` | both types reduce to one | conversion: `refl` | yes, in the checker |
| `TypeEq a b`, `cast` | a value that only `Refl` builds | an inductive family; `cast Refl x ≡ x` by `refl` | `cast` is the identity, so it may be erased |
| an `erased` equality witness | the body is checked under `a ~ b`, and no value is passed | a premise under `@0` | nothing is left to compute |
| `funext` in a proof | functions equal at every argument are equal | a path between functions; applying it gives back the proofs | no in Flick, yes here |

- **An equivalence is no `TypeEq`.** With univalence each path gives a `TypeEq`
  too, and then `cast` along the negation of `Bool` takes `true` to `false`
  (`cast-moves`). In Flick `Refl` is the only constructor and there is no such
  rule, so a `cast` that is erased is right *because* nothing else can prove a
  `TypeEq`. A rule that made one from an equivalence would make every erased
  `cast` unsound.
- **The erased witness (#2355).** The IR keeps the witness in the type of the
  function and no value for it, and the reference model reads `a ~ b` from there.
  The equality is one of the checker, so the erased body is the identity. This
  would fail for a path that moves values, as §3 shows.

## 3. What transport does to a value

`Transport.agda`, `Lengths.agda`, `Erased.agda`, `run/Main.agda`.

| Claim | How it holds |
| - | - |
| `transport (ua idEquiv) true ≡ true` | by computing |
| `transport (ua notEquiv) true ≡ false` | by computing |
| `transport (ua e) x ≡ e x` for every `e` | a lemma (`uaβ`) |
| the two paths `Bool ≡ Bool` are not equal | proved from the first two |
| `true ≡ false` by `refl` | refused (`FalseEquality`) |
| transport along `r ∙ s` is one after the other | a lemma; on `true` along `q ∙ q` by computing |
| a path over the family `q i` from `true` to `false` | a dependent path (`over`) |
| a vector moved along `+-comm 1 1`, its first element by a function of every length | by computing |
| the same with `head : Vec A (suc n) → A` | **stuck** (`StuckHead`), though the term is closed; a lemma proves it (`moved-head`) |
| the same vector as nested pairs over a number | by computing |
| the same for an unknown length | stuck (`OpenLength`), as it must be |

A stuck term is no counterexample: the equation is true and has a proof.
It is a limit of computing. Agda gives an indexed family
a constructor for transport, and a function that matches on the index does not
see through it.

**Erasure.** A program that forgets the path and keeps the value is right for
`ua idEquiv` and wrong for `ua notEquiv`, though both ends are `Bool`
(`forget-is-wrong`, `ErasedNegation`). It is right for an equality of two
numbers, because all proofs of such an equality are equal (`nothing-moves`).

In the variant that compiles (`--erased-cubical --erasure`), `ua`, `Glue` and
all of a module in full Cubical Agda may stand only where nothing is
left at run time. So `transport` along a path of types is refused in code
(`RunTransport`, `RunPath`). What does compile is a record with the function in
code and, erased, a path and a proof that the function is the transport
along it. `run/Main.agda` is such a program. It prints `false`, and its generated
Haskell has the function and nothing of the path.

**Recommendation.** Paths, equivalences and laws stay in proofs. A
conversion that reaches a program is a function in its code, and the proof that
it agrees with a path may be erased beside it. An equality of indices that
carry no data (lengths, labels) may be erased. Flick's erasure does not change.

## 4. One protocol, two encodings of its states

The model is `Shop.Upload` of `examples/traced-upload` with at most four bytes:
25 states, 13 inputs. `named` has a constructor for each phase; `coded` has a
number, and its rules are written by input. The two tables are written
independently of each other.

A protocol is a first state, a step, a view and a mark of the end. A step
accepts, with a next state and commands in their order, or rejects with a
reason. `Preserves` asks for one equation for each of the four operations, and a
step with its state mapped must be the other step:
commands and reasons are the same on both sides.

- **With paths** (`Protocol.agda`, `UploadLaws.agda`). From an equivalence of the
  states and `Preserves` follows a path between the two structures. This is the
  half of the structure identity principle that a transfer needs. Then *each*
  property of protocols moves in one line.
- **With squares, in Agda.** Each law finds its own way through the equations:
  10 to 18 lines.
- **With a map, in Lean** (`Representation.lean`). A law that speaks only of what
  others see (the view, the end, a decision with the view of the next state)
  moves by one theorem, `Preserves.holds`. It needs no equivalence, only that
  the map reaches every state. The three laws here are of this form, and each
  moves in one line.

| Law | Of |
| - | - |
| the end refuses every input | terminal mark, decision |
| a rejection sends nothing | decision |
| only `Append` changes the number of bytes | view before and after |

**What is compared.** The next state, the kind and the value of a refusal, and the
commands with their values, number and order: what the simulation of machine
steps in #1167 compares. Here the first state, the view and the end are compared
too. A refusal keeps the old state, so nothing is asked of it there.

**Wrong implementations.** Six of them keep the codes of the phases and change
one thing. The proof fails at the operation that was changed, in both tools,
though the law of the end still holds of the first five.

| Change | Fails at | The end still refuses |
| - | - | - |
| starts with the file closed | first state | yes |
| takes an unknown outcome for success | step: next state | yes |
| commits before the audit | step: order of commands | yes |
| refuses for another reason | step: reason | yes |
| shows an unknown outcome as published | view | yes |
| says that every state is the end | end | no |

**Codes that are no phase.** With three bits there are eight codes for five
phases. All four equations hold of the map, and the law is false at code 7. The
map is no equivalence (`no-path`). Two ways are right: the subtype of
valid codes, which has an equivalence of its own to prove, or a relation on the
states that a run reaches (`law-of-runs`, `holds_of_runs`). In Agda they cost
about 40 lines each. In Lean one theorem for all such laws does the second. It
gives no path.

These are theorems about the models, not about a program that is to follow one.

## 5. Bags: many values for one

`Bags.agda`, `Permuted.agda`, `BagsLimits.agda`, `Representation/Bags.lean`.
Lists over three letters stand for bags. Two are one bag when they have the same
number of each letter, which is the same as being permutations of each other
(`to-same`, `from-same`). The other representation is the three numbers.

What may be asked of a bag is inserting, union and how many there are of a
letter. Order is not among it.

- **Computes:** counting in a union of two written bags, and transport
  between bags and counts of written values, in both directions.
- **Needs the path of the quotient:** that `[a, b, a]` and `[b, a, a]` are one
  bag. The lists differ.
- **Needs truncation:** every function out of the quotient, and every law
  proved for it, asks that its target is a set or a proposition.
- **Descends:** each operation only with a proof that it takes alike lists to
  alike ones. For `union` this is the work, and no path saves it.
- **Does not descend:** the first letter (`no-first`, `FirstOfBag`). A
  representation that keeps only which letters there are has no count
  (`no-count-of-seen`).

**The relation.** The paper on [internal representation independence](https://arxiv.org/abs/2009.05547)
makes one quotient of two types from a relation between them. The library (0.9,
`Cubical.Relation.ZigZag.Base`) asks three things of a `QuasiEquivRel`: each side
covers the other, and from `R x y`, `R x′ y`, `R x′ y′` follows `R x y′`. `stands`
proves the three for lists and counts. "No longer than" covers both sides and
is not closed (`within-not-closed`). Counts with one more letter are not covered
(`wider-not-covered`).

**In Lean** there is a quotient too, and the laws are as short: with the relation
alone, in `Quotient`, or by `counts`, which is one to one and keeps the
operations. The last is a transfer without a path.

**A list of commands is no bag.** `[Audit, Commit]` and `[Commit, Audit]` would
be one value. To forget the order of two actions one must first prove that
they commute for the observer, for cleanup and for the property at hand. No
optimization may reorder commands because of this experiment.

## 6. What is assumed

| | Cubical Agda | Lean |
| - | - | - |
| Version | 2.8.0, library 0.9, by `flake.lock` | `formal/lean-toolchain` |
| Options | `--cubical --guardedness --safe`, one warning off about indexed matches | `lake build --wfail` |
| Axioms | none: `--safe` refuses `postulate`, unfinished proofs, and modules checked without it | pinned for each theorem by `#print axioms` |
| Trusted | Agda's checker as a whole, GHC for `run/` | Lean's kernel |
| Outside `--safe` | `run/Main.agda`: one `postulate` to print a line | none |
| Cache | `_build/`, deleted by `check.sh` first | `.lake/` |

To check it again:

```sh
nix-shell --pure cubical/shell.nix --run cubical/check.sh
cd formal && lake build --wfail
```

On one machine (x86-64 Linux, no other limit) a file takes 0.8 to 1.5 s with the
library already checked, of which 0.75 s is the start of Agda, and 170 to
270 MB. Its interface file has 50 to 200 KB. The whole script takes 25 s. The
three Lean files take 1.3 s together and up to 530 MB, and their `.olean` files
have 1.8 MB.

`check.sh` checks each file from nothing and fails unless each file of
`cubical/refused/` is refused *with the text that its first line names*. Three of
them test the checks themselves: `Postulate`, `Hole` and `TrustMe` try to bring
in an axiom, an unfinished proof and a module outside `--safe`.

The library itself is taken as `nixpkgs` builds it, with its interface files.

## 7. Rules for the decision, fixed beforehand

Written after the first correspondence of §4 and §5 was proved in both tools,
and before the edits below were made or measured.

**Edits.** Each is made to both tools, to the upload or to the bags:

1. *An observation more:* the protocol also tells whether a publication waits.
2. *A step that changes under the same signature:* after a failure the file is
   open again.
3. *A new representation:* the phase and the bytes in one number.
4. *A broken correspondence:* two codes of phases exchanged on one side.

**Measures.** Lines added and changed, apart for the correspondence and for each
law; time from nothing and with a cache, peak memory, and the size of the checked
file; annotations that a person had to add; whether the first error names the
operation that is wrong.

**Out of question for production** is a tool with one of these: erasure whose
effect is not clear, authority that passes unchecked, a wrong case accepted, or
a theorem whose subject is not the model that was published.

**Worth a proposal** is a bridge only when, over the second and the third law and
the four edits together, paths need at most half the lines of the relational
proofs, the correspondence counted. **Otherwise** relations in Lean stay, and
these files stay as examples. The experiment stops there: a near miss is no
reason for more edits.

## 8. A chart and its table

`Chart.agda`, `ChartLimits.agda`, `Representation/Chart.lean`,
`Representation/Editor.lean`. The chart is `Editor` of `tests/run/machine/editor.fl`:
a parent with a rule of its own, entry and exit commands, and two events
raised inside. `Flick.Chart` runs it by the rules of a chart. Its flat table has
two states and six rows.

| Seen by | `Refresh` against an event that stays | Relation that is right |
| - | - | - |
| who looks between two turns | `[Stop, Flush, Start]` at the same leaf | equality of structures (`flat-keeps`), with two states on each side |
| who looks at each step within | the leaf is left and entered again (`was-left`) | none to the table: it does not have these steps |

**Between two turns nothing is hidden.** The state is the leaf, the table has a code
for each, and the laws move along the path as in §4 (`never-twice-flat`). The run
of the test comes out of both by computing, with the output that the compiler's
test expects.

**Within a turn the path stops.** Many states stand beside one of the table: the
leaf with each queue and with what was sent so far. Two of them have the same
leaf and another future (`leaf-is-not-enough`, `same_leaf_other_future`).
An equivalence would have to keep the queue, and then it is no table. So here is a
simulation, in Lean, for every chart and table with the same turns (`Flat`):

| Claim | Needs | Theorem |
| - | - | - |
| what the chart shows, the table shows; safety | that the table has the turns | `Flat.follows` |
| what the table shows, the chart shows | the same | `Flat.back`, `Flat.runs` |
| a run that goes on shows turns again and again | a weight of events that gets smaller | `settles`, `goes_on` |
| a promise of the table for later | all of this, and fairness | `Simulates.leads_to`, `strong_fairness_stays` |

- **A chart that raises for ever** follows the table as well (`again_follows`): all
  that it shows is right. After one event it shows nothing more, and has no
  weight (`again_for_ever`). Finite runs cannot tell it from a right one.
- **Fairness is not kept by itself.** Within a turn nothing is taken from outside.
  So a user who refreshes for ever and never closes is weakly fair to the chart,
  where closing is not possible all the time, and not to the table, where it is
  (`fairness_is_lost`). A chart that takes again and again what it *can take again
  and again* is enough (`strong_fairness_stays`).
- **Wrong tables:** without the exit command, with the parent's rule first, and
  with the newest raised event first. Each fails at its row in Agda, and in Lean no
  relation at all exists for it (`no_exit`, `outer_first`, `newest_first`).

**Flattening is safe** when the observer looks only between two turns, each
row is the whole turn, and every raised event weighs more than what it raises.
For a promise that rests on fairness, the fairness of the chart must be the strong
one or be asked between two turns. With a history the remembered leaf belongs to
the state. The profile of charts has none, and no example here has.

**Cost.** Two states between turns. In Agda 190 lines for the chart, its table and
two proofs, which check in 0.9 s. In Lean 200 lines once for all charts, and 50
lines for this one: its table, its turns and its weight.

## 9. From a theorem back to the published machine

`cubical/bind/`. A proof in another tool is about a model that somebody typed
in. Here the statement is made from the machine that Flick publishes:

```text
Shop.Upload ── flick inspect --emit machine ──> digest, graph ─┐
     └──────── Table.fl, run by the VM ──> 273 rows ───────────┤ cross-checked
                                                               v
                       src/Flick/Published.agda: the rows and the Statement
                                                               v
   Bound.agda, written by the check:  bound : Statement ; bound = proof
```

- **The rows** come from the machine itself: 21 states that a run reaches, each
  with 13 inputs. The graph that the compiler publishes is the second reader. Each
  row must be one of its transitions, or one of its refusals.
- **The statement** is made from the rows and never from a proof. It says that the
  numbered implementation gives the answer of each row, that the end refuses
  every input, and that only `Append` changes the bytes.
- **The record** (`record.json`) names the digest of the machine, the domain of the
  inputs, the SHA-256 of the rows, of the statement and of each Agda file that the
  proof reads, and the exact build of Agda with its library and options. It holds no
  verdict. `bind.mjs` makes all of it again, compares, and runs Agda on the
  goal that it wrote itself.

| Outcome | When (`bind.test.mjs`) |
| - | - |
| `holds` | nothing changed, or the block only moved in its file |
| `stale` | two exchanged completions, two commands in another order, a helper in another module with another body, another goal beside the proof |
| `unproved` | the same machines after the record is made anew |
| `refuted` | the rows themselves break a law |
| `assumption` | the proof has a `postulate` |
| `unbound` | a name that the statement does not know, a row that the graph does not have |
| `other-checker` | the record names another Agda |
| `no-checker`, `no-compiler`, `timeout`, `malformed` | as they say |

A check takes 5 s, of which Agda 3 s from nothing and 1.2 s with its cache, and
0.9 GB. The fields follow the record of `flick spec verify --json`. The format is
another one on purpose: `flick spec replay` refuses the file, and nothing in Flick
reads it as evidence.

**Trusted:** the compiler and the VM that made the rows, the names in
`statement.mjs`, Agda's checker and library. **Not covered:** other counts of
`Append`, states that no run reaches, and whether a program follows the
machine.

## 10. The decision

`cubical/edits/measure.sh` makes the four edits of §7 in a copy of both proofs.

| | Cubical Agda | Lean |
| - | - | - |
| Correspondence of the upload | 86 lines, 45 of them rows closed by `refl` | 25 lines, 12 of them to let `decide` go over phases and inputs |
| The general theorem | 30 lines | 21 lines |
| The second and the third law | 2 lines each | 1 line each |
| 1. An observation more | 27 lines | 7 lines |
| 2. A step that changes | 2 lines | 2 lines |
| 3. The phase and the bytes in one number | 37 lines | 27 lines |
| 4. Two codes exchanged | refused: `publishing != sealed`, at the code itself | refused: `step`, `observe`, `reaches`, without the state |
| Lines by the rule of §7 | 158 | 65 |
| Time of a check after an edit | 4 to 6 s | 1 s |
| Peak memory | 270 MB, 0.9 GB with the published rows | 530 MB |
| Checked files | 0.8 MB for the upload | 1.5 MB |

The bags give the same picture with a smaller distance. The correspondence takes
37 lines in Agda and 26 in Lean, and a law then takes 2 or 3 lines in either.

**Chart and quotient.** The simulation of §8 has no counterpart along a path. It
took 200 lines for all charts and is where the work is. For a quotient the work is
that each operation respects it, and it is the same in both tools.

**What is left of the advantage.** A path moves *every* property, also one of the
states themselves. "Two states that look alike are one" takes one line in Agda. In
Lean it is no law of what is seen, and takes four lines of its own
(`view_tells_coded`). Agda also names the state and the input where a table is
wrong, and `decide` names only the operation.

**Decision: relations in Lean stay.** Paths needed more than twice the lines, and
the rule asked for at most half. These files stay as examples outside the
build. There is no bridge in the compiler, and no proposal for a small
dependent kernel.

- None of the reasons that rule a tool out was met. Erasure is clear (§3),
  each wrong case was refused (§4, §5, §8, §9), and the theorem is about the
  published machine (§9). The cost decided.
- **Limits.** Two small models with at most 25 states. Agda had no tactic or
  reflection, which could close the 45 rows at once; without them it
  still has more lines than Lean. AnTT was not run. Each proof was written
  once, and both sides by the same author.
- **The smallest thing to do next** needs none of this: laws of what can be seen
  move along a map that keeps the operations. A check of two Flick machines
  for the same decisions (#1167, #2443) can use `Preserves.holds` as its
  argument, and for a chart `Flat` with its weight and its strong fairness.
