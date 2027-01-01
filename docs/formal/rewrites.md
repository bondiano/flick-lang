# Rewrites: when one part of a program may stand for another

Status: **contract** of the checker of optimizer rewrites. The admission of a
region is implemented in `flick-core/src/logic/rewrite.rs`, and how it is read
from a program in `flick-core/src/ir/region.rs`. Certificates and the rules that
use them are not yet: [the catalog](rewrite-catalog.md) lists the
rules and says when a proof may apply one. [Changing the release
optimizer](../architecture/optimizer-experiments.md) says when a rewrite needs
this checker.

A rewrite is **checked** when the kernel of [proofs](proofs.md) accepts that the
new part equals the old one. That says something about the program only if the
equation is about the right terms, in the right place, and about every run. This
page fixes those three.

## 1. What is observed

A **profile** names what an accepted rewrite keeps. It has a version, and
evidence for one version is none for another. There is one:

| | `pure-value`, version 1 |
| - | - |
| Value | The same value. Two values are the same when they have the same constructor with the same fields, when they are the same literal, or when they are functions that give the same value for each argument. |
| Runs | Every run. What holds only for some runs is no evidence (§4). |
| Defects | Neither side has one. They are not compared, because the domain has no term with a defect. |
| Divergence | Neither side diverges, for the same reason. |
| Identity | Not observed. A rewrite may share two equal values, or build one value twice. |
| Numbers | A literal equals itself: an `Int` by its value, a `Float` by its bits, so `0.0` is not `-0.0`. There is no arithmetic. An `Int` operation is refused, since `Int` wraps and the integers of a proof do not. |
| Cost, memory and the stack | Not observed. A rewrite can change what a program allocates and how deep it goes. |
| Contexts | Every place where the region stood. |

The region and its replacement stand at the same place and are evaluated when
that place is. So the rewrite moves no effect, and a region inside a function, a
task or a branch that never runs is no special case.

## 2. What is admitted

A region is a part of the checked IR with its type, the locals bound around it
and the facts of its branches. All of it is read from the program. A plan names
a profile, the theorems it wants to use and the facts it relies on. It asserts
nothing: `admit` finds out the rest.

| Checked | Refused when |
| - | - |
| The profile | its name or version is unknown |
| The form of the region | it has a form outside [`PureTotalV1`](proofs.md#3-the-domain-puretotalv1): an effect, a loop, a mutable variable, arithmetic, a record |
| What it calls, and what that calls | a definition is foreign, calls itself, or takes dictionaries |
| The locals it reads | one is not bound there, or may hold a function |
| The facts of the plan | the branches around the region do not give them |
| The theorems of the plan | one speaks of fewer runs than the profile keeps |
| The types, and the cases of each `match` | a part has the wrong type, or a `match` leaves a value out |
| The replacement | any of the above holds of it, or it is not of the type of the region |

`foreign pure` is refused like any foreign code. The word says that the author
promises no effect. It does not say that the code ends, that it has no defect or
that it gives the same value twice.

Refused parts of a program are left as they are. They can still be rewritten by
the passes of the reference optimizer, which this page does not describe.

## 3. Totality, congruence and symmetry

**Totality** is found, and never given. The terms of the domain have no
recursion and no foreign code, so each ends with a value. Lean proves it of the
calculus: `terminates` in `formal/Formal/Proofs/Fundamental.lean`.

The theorem is about terms with a type, whose matches cover every value. The
type checker has seen the program, and it has not seen a replacement. The kernel
does not notice: it compares values, so `let x = match b with | true -> 1` before
`y` equals `y` for it, and fails when it runs with a `b` that is `false`. So
admission finds the type of each term and the cases of each `match` itself
(`flick-core/src/logic/rewrite/typed.rs`). It reads the bodies of the
definitions, and no type that the IR says. A `let` has one type there: a term
that uses one local at two types is refused.

The same theorem needs every function parameter of a statement to be total. In
a proof that is part of the statement. In a program a parameter `f : a -> b` can
be any function, also one that never ends. So a local whose type has a function
in it, alone, in a tuple or in a field of a constructor, is refused. A value of
a type variable is accepted, because a term of the domain can only pass it on.

**Congruence.** If two closed total terms are equal, a program with one is
equal to the program with the other, since the relation of `fundamental` is kept
by every form of the calculus. Inside a certificate the rule `cong` does it for a
part of a term. It needs no check of the context, but only because of the row
"Defects" and "Divergence" above. A profile with terms that can fail has to say
in which places they are evaluated.

**Symmetry.** Equality of every run is symmetric: a theorem can be used from
right to left, with `symm`. A theorem about what a run may give can hold in one
direction only, and one that holds both ways still says nothing about defects.

## 4. Every run and some runs

| | `Runs::Every` | `Runs::May` |
| - | - | - |
| Says | The two sides have the same outcomes | What one side may give, the other may give too |
| Silent about | | A run that fails, gets stuck or never ends |
| Example | Dropping a lazy cell that nothing reads (`o1a_all`) | A cell that is born done (`o1b`); hoisting a lazy cell out of a loop (`o4`) |

The examples are of [lazy cells](lazy.md#6-optimizations-as-equivalences). `o1b`
and `o4` are proved of the literals a program may end with. Two threads that
force one cell may still fail on one side only. `pure-value` keeps every run, so
it uses no theorem of the second kind, whoever proved it.

A theorem of the kernel of [proofs](proofs.md) is of every run: its terms are
total, and evaluation in the domain is deterministic.

## 5. Theorems and definitions

A theorem is about the definitions its statement names, and about the instances
that its methods were resolved to. It is used for exactly these. The kernel
compares the instance of a theorem with the goal without unfolding a definition,
so a theorem about `M.same` proves nothing about `M.twin`, even if both have one
body. The same holds for two instances of a class with the same type.

A certificate can also unfold definitions itself, without a theorem. Then the
two bodies are compared, and the names do not matter.

## 6. Taking a region and putting one back

`Source::take` goes from the body of a function to the region, one step into a
part at a time. On the way it collects what the next part may use:

| The way goes | Bound | Known after |
| - | - | - |
| into a function | its parameters | |
| past `let x = e` in a block | `x` | `e` is `x` |
| into a branch of `if c` | | `c` is `true`, or `false` |
| into an arm of `match e` | the names of the pattern | `e` is the value of the pattern, if the pattern says all of it |
| past a guard `if c` | | `c` is `true` |
| into an argument, a tuple, a list, a field, an operand or a task | | |

- A name that is bound anew hides the old local and ends every fact about it.
  `let x = not x` gives no fact: its two `x` are not the same.
- A fact whose expression is outside the domain is not written down.
- The way ends at any other form: a loop, a handler, a local function, an update
  of a record. They bind names or run their parts in ways that are not read yet.
- The type of the region is the one in the IR. Without one, there is no region.

What is taken is bound to its source by three digests: the place (the code of the
function and the path), the region with its locals and the code it reaches, and
the declarations of the program. The last one is there because a proof by cases
names the constructors of a type, and the code may not: with one more colour, two
functions with a wildcard arm can differ where they did not before.

`Source::put` takes the region again from the program it is given. When one of the
three has changed, or when the replacement is not the expression that was
checked, it changes nothing. So a checked replacement outlives an edit elsewhere
in the program, and no edit of what it speaks about. The new body has to pass the
validation of the IR, as the result of every pass.

## 7. Evidence and answers

`Admission::decide` answers whether a candidate stands for its region. The
proposer chooses what to offer, and no answer rests on its word:

| Offered | The checker | Can answer |
| - | - | - |
| `Proof`, a certificate | asks the kernel | equal (`Kernel`) |
| `EveryCase`, nothing | runs both sides on every value of the locals, when there are at most 4,096 | equal (`Cases`), different |
| `Samples`, some values of the locals | checks their types and the facts of the place, then runs both sides | different |

- **Different** comes with a witness: values that the place allows, and what the
  two sides gave for them. It comes only from a run here. When the kernel refuses
  a certificate, that says nothing about the two sides.
- **Samples prove nothing**, even if they are all the values there are. They end as
  `Tested`, which is no answer.
- **No answer** has a reason, and the reasons stay apart: the question is outside the
  domain (`Refused`), the evidence is not about it (`Invalid`), the checker has no way
  to decide it (`Unsupported`), or the work for one answer is done (`Exhausted`).
  Trying again with more work can help only with the last one.

`Source::replace` makes the new module after the answer *equal*. In every other case
it gives the reason, and the program is the one it was given.

## 8. What is trusted

- The kernel and its reading of the IR into terms, as in [proofs §11](proofs.md).
- That the locals, their types and the facts of a region are those of its place.
  Only `Source::take` makes one from a program, and a plan cannot write to it.
- That the emitted code of a pure total term computes its value. This is
  the same trust as for a program without rewrites.

Checked by: `flick-core/src/logic/rewrite/tests.rs`,
`flick-core/src/logic/rewrite/tests/decide.rs` and
`flick-core/src/ir/region_tests.rs`.
