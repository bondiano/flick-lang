# Rewrites: when one part of a program may stand for another

Status: **contract** of the checker of optimizer rewrites. The admission of a
region is implemented in `flick-core/src/logic/rewrite.rs`, and the stored proof
of §7 in `flick-core/src/logic/rewrite/proof.rs`. No pass writes such proofs yet.
[The catalog](rewrite-catalog.md) lists the rules and says when a proof may apply
one. [Changing the release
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
| The replacement | any of the above holds of it |

`foreign pure` is refused like any foreign code. The word says that the author
promises no effect. It does not say that the code ends, that it has no defect or
that it gives the same value twice.

Refused parts of a program are left as they are. They can still be rewritten by
the passes of the reference optimizer, which this page does not describe.

## 3. Totality, congruence and symmetry

**Totality** is found, and never given. The terms of the domain have no
recursion and no foreign code, so each ends with a value. Lean proves it of the
calculus: `terminates` in `formal/Formal/Proofs/Fundamental.lean`.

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

## 6. What is trusted

- The kernel and its reading of the IR into terms, as in [proofs §11](proofs.md).
- That the locals, their types and the facts of a region are those of its place.
  `Region` holds what the reader of the IR found, and a plan cannot write to it.
- That the emitted code of a pure total term computes its value. This is
  the same trust as for a program without rewrites.
- For a stored proof (§7), that one step of it is one question to the kernel: the
  check of the types of its terms and the way its steps are put together.

Checked by: `flick-core/src/logic/rewrite/tests.rs`.

## 7. The stored proof

A proof is a list of steps in canonical CBOR, `"flick:rewrite-proof:v1"`. Each
step has a scope, a profile and an equation, and says why the equation holds:

| Step | Gives the equation from |
| - | - |
| Compute | nothing: both sides have one normal form |
| Flip | a step with the sides exchanged |
| Chain | two steps with a common middle |
| Under | a step, and a term with a hole: each side stands in the hole |
| Pointwise | a step about the two functions at a new local |
| Cases | a step for each form of one local |
| Given | a fact of the place, by its name |
| Apply | a rule in one version, a type and a term for each of its variables, and a step for each of its premises |

The first scope has the locals and the facts of the place. Another one adds a
local of any value, or says which constructor a local has and names its fields. A
step uses steps of its own scope and of those around it. Only Pointwise and Cases
use a step of an inner scope, and only of the one that they open. So nothing that
is known in one case is used in another.

**The header** has the key of the [claim](../architecture/semantic-code-identities.md#rewrite-tasks-and-claims-v1)
and the version of the registry. Nothing in a proof says that it was checked.

**One form.** A local is a number, and so is a name that a term binds. Equal
terms, types, scopes and steps are written once. Steps that nothing uses are
dropped, and the others stand in the order of a walk from the last one. So the
names that a prover chose and the order of its work do not change the address of
a proof. A reader refuses any other form of the same steps.

**Limits.** A step uses only steps before it, so there are no cycles. A reader
accepts at most 1 MiB, a depth of 256 and 262,144 items, and checks that before it
builds anything. A proof has at most 4,096 steps, 16,384 uses of a step and a
chain of 1,024 of them. A scope has at most 256 locals. A term is written once and
can be used by each step, so the sum over all uses is limited too, to 1,048,576
items.

**Replay** checks a proof against a question: the claim, the registry, the
profile and the statement that `Admission::statement` built from the program. The
locals, the facts and the last equation have to be the same. Then each term is
typed in its scope and each step is asked of the kernel, with the steps it uses as
premises. Steps meet only in terms that are written the same. A rule is looked up
by its name and version, and the proof cannot bring one. The answer is one of
four: accepted, another question, a step that does not follow, or too much work.
The last one says nothing about the proof.

Checked by: `cargo test -p flick-core --lib logic::rewrite::proof`. One test
changes every number, text and row of four proofs, one at a time, and all changed
proofs are refused.
