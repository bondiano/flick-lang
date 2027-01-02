# Rewrites: when one part of a program may stand for another

Status: **contract** of the checker of optimizer rewrites. The admission of a
region is implemented in `flick-core/src/logic/rewrite.rs`, how it is read from a
program in `flick-core/src/ir/region.rs`, the stored proof of §7 in
`flick-core/src/logic/rewrite/proof.rs`, and the answer of §8 in
`flick-core/src/logic/rewrite/decide.rs`. `Source::certify` writes a proof for
what a pass of the optimizer did (§8), and `flick-core/src/logic/rewrite/numbers.rs`
checks what is about numbers. The release build does not ask for one yet.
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
evidence for one version is none for another. The first one is `pure-value`,
version 1:

| | `pure-value` |
| - | - |
| Value | The same value. Two values are the same when they have the same constructor with the same fields, when they are the same literal, or when they are functions that give the same value for each argument. |
| Runs | Every run. What holds only for some runs is no evidence (§4). |
| Defects | Neither side has one. They are not compared, because the domain has no term with a defect. |
| Divergence | Neither side diverges, for the same reason. |
| Identity | Not observed. A rewrite may share two equal values, or build one value twice. |
| Numbers | Two literals are equal when they have one value: `16n` is `0x10n`, and a `Float` goes by its bits, so `0.0` is not `-0.0`. All `NaN`s are one value. A pattern matches as it does in a program, where `0.0` takes `-0.0` too. There is no arithmetic. An `Int` operation is refused, since `Int` wraps and the integers of a proof do not. |
| Cost, memory and the stack | Not observed. A rewrite can change what a program allocates and how deep it goes. |
| Contexts | Every place where the region stood. |

The second one is `numbers`, version 1, for a region that only computes with
numbers and compares them. It differs in one row. The arithmetic is that of the
[numeric policy](../backends/numeric-policy.md): a width wraps, and a division by
zero gives zero.

The third one is `machine-step`, version 1, for a region about the states of a
[state machine](../architecture/machine.md). Here the program is run, so the region
may have records, numbers, recursion that ends and functions of the host that the
reader of machines knows. Its value has to be data. The two sides then give the same
value: the whole next state, and not what the machine shows of it; whether the step
is accepted, and the reason if not; and each command with its data, in order.
Code that two backends may run in another way has no value, so it equals nothing:
an operator on numbers of another type than its own, a handler with two answers to
one call, a pattern or `===` of NaN, and code that does not end, in a place whose
value nobody asks for too. The length of a text counts as work.

Evidence for one of the three is refused for the others.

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
| The form of the region | it has a form outside [`PureTotalV1`](proofs.md#3-the-domain-puretotalv1): an effect, a loop, a mutable variable, arithmetic, a list, a record |
| What it calls, and what that calls | a definition is foreign, calls itself, or takes dictionaries |
| The locals it reads | one is not bound there, or may hold a function |
| The type of the region | the program may give its value a function, as in `(a -> b) -> c` |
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
A region whose own value takes a function is refused for the same reason:
`fun h -> true` and `fun h -> let y = h true in true` have one value for each `h`
that ends, and the program around them may have another one.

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
| into an arm of `match e` | the names of the pattern | `e` is the value of the pattern, if the pattern says all of it. A zero does not say its sign |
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

**What is refused.** `pure-value` speaks of little of an ordinary program today. A region
is left as it is when it, or code that it calls, has one of these:

- a record, also to read one field or to update it, and a list;
- an operator: arithmetic, a comparison, `not`, `++` of texts;
- a `match` with a guard, and a `let` that takes a value apart;
- a literal of a type with a fixed width, such as `Int64`, and a `Char`;
- a function with constraints, since it takes dictionaries, and a local that may hold
  a function;
- a definition that calls itself, also one that only walks a list, and foreign code.

What is left are constructors, tuples, functions, calls of them, `if` and `match` on
literals and constructors. `numbers` adds `Int` arithmetic on its own terms (§8).

**The form of a new part.** A term of the kernel drops what only a backend reads. So
the new part is compared with what the compiler writes, before anyone looks at the
evidence and whatever its kind is (`flick-core/src/ir/region/strict.rs` and
`flick-ir/src/validate/part.rs`):

| In the new part | Has to be |
| - | - |
| A name that it binds | a name of a source program, or one that the old function bound. It is bound once in the whole function, and is no value of the module |
| A constructor | as its type declares it, with its number of fields, its dictionaries and its representation |
| A value of another module | exported by that module, or named in this one before |
| A function, a tuple | with a parameter or more, with two parts or more |
| An integer without a limit | digits, at most 1,000 |
| A pattern | not `NaN`, since no value matches it |
| An expression, a local that is bound | with its type |

The optimizer counts on names that are bound once, and a backend prints names and
digits as they are. The validation of the IR looks at the characters of both in every
program, also in one without evidence.

Only the forms of a list are taken, and any other one is refused by its name, so
that no form passes because nobody looked at it. The types of each are compared
inside the part and with what is around it:

| Form | Its types |
| - | - |
| A literal, a local | that of the literal, that of the binder |
| A global, a constructor | its declaration with the type arguments that it names. A constructor names all of them |
| A call | the function takes the argument and gives the result |
| A function, a tuple, a list, `if`, a block of `let` and of local functions | those of the parts |
| `match` | each pattern is of the type that it takes, and each arm gives the result |
| A record, a field, an update | each field is one of the type, once, with its type |
| Arithmetic, `++`, `and`, `or`, `not` | the sides and the result are of the type of the operator |
| A comparison | both sides have one type and the result is `Bool`. `<` takes numbers and texts. What compares identity takes only values whose identity is equality, so no `Float` |
| A change of the stage of a function | the two types differ in the stage only |
| `try` for errors | the value, the error and the result of each arm |
| An operation, a method of a class | the type that the program already uses it with: the IR has no declaration of either |

Not on the list, and so refused: a handler of operations, since nothing in the IR
says what an operation takes; dictionaries, services and labels; variables, loops,
sequences and `yield`; the early return of `?`; memory that is written to; tasks, and
the forms that ask who owns a value. In a pattern, a constructor that says what a
type variable is, as in an indexed type, is refused too.

Looking at a part spends the same work as its evidence: for each expression of its
function, each name around it and each part of each type. A type in the bytes of a
program has at most 131,072 parts and is at most 1,024 deep. Types share their parts
there, so without that limit forty entries would make one that nobody can read to its
end.

**What is refused though it is right.** Of the 2,351 functions of the library,
1,976 pass when they are given back as they are. The others have a form that is not
on the list, or an expression for which the lowering writes no type, such as an
operator that stands for a function. Code that the optimizer wrote is refused more
often: it has names with `$` in them that were not in the function before, and nodes
without a type. So a plugin writes such a part in the forms above.

`Source::put` takes the region again from the program it is given. When one of the
three has changed, or when the replacement is not the expression that was
checked, it changes nothing. So a checked replacement outlives an edit elsewhere
in the program, and no edit of what it speaks about. The new body has to pass the
validation of the IR, as the result of every pass.

It also has to leave true what the module says about who owns its values.
`(first p, last p)` has the value of `p`, but it is a new pair, and a caller that
holds the only one may write to it. When such a summary or claim of any function
in the module does not follow from the new code, `put` answers `Ownership`.

The two sides are compared in the program as it was. There `turn x` may be equal to
the whole body of `turn`, and with it in that place `turn` never ends. So `put` also
looks at the program as it will be, and answers `Recursive` when the new part
**reaches** the function that it stands in: through functions, instances and
dictionaries, also those of the library (`flick-core/src/ir/region/after.rs`).

This is enough. What the new part calls lies below the recursive group of its
function, so by induction over the groups it has its old values there, and the new
part has the value of the old one. The rest of the function makes the calls that it
made before, or fewer. Some right replacements are refused too, such as one that
keeps a recursive call of the old part.

A new part may not name a module that needs the module it stands in (`Cycle`), because
then neither of them can start first. In one module a backend finds the order of the
values itself.

Three things are not in the checked IR, so nothing here looks at them: that a type
is linear, how often a function may be called, and the mode of a capture. A term
of the domain has no effect, so it cannot give a resource back, and a replacement
cannot lose the place where that happens.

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

## 8. Evidence and answers

`Source::replace` takes a region, the
[task](../architecture/semantic-code-identities.md#rewrite-tasks-and-claims-v1) it
was taken for, and an offer: a candidate, the facts of the place that it relies on,
and some evidence. It makes the new module, or says why the region stays. What
the offer says is not believed:

- The task has to be about this region: the place, the code, the declarations and
  the version of the semantics are compared with what was taken.
- The equation, the locals and their types come from the program, as in §2.
- The address of the candidate and the key of the claim are computed here.

| Evidence | The checker | Can answer |
| - | - | - |
| `Proof`, a stored proof | checks every step again (§7) | equal (`Kernel`) |
| `EveryCase`, nothing | runs both sides on every value of the locals, when there are at most 4,096 | equal (`Cases`), different |
| `Samples`, some values of the locals | checks their types and the facts of the place, then runs both sides | different |
| `Folds`, what each operator of literals gives | computes each of them again | equal (`Folds`) |
| `Linear`, nothing | asks the prover of contracts about both sides | equal (`Linear`), different |
| `Steps`, a machine with the number and the digest of its states | finds the states again, shows that the program has no others, then runs both sides | equal (`Steps`), different |

`Folds` and `Linear` are for `numbers`, `Steps` is for `machine-step`, and the others
are for `pure-value`.

A proof may apply a rule in the version that the task allows, if the registry of
the checker admits it too, both as it was for the task and as it is now. The
theorem of the rule comes from the checker.

A rule of the [catalog](rewrite-catalog.md) also has premises that no equation
states. The application names a term for each variable, and the checker finds out
the rest in the scope of the step (`flick-core/src/logic/rewrite/premise.rs`):

| Premise | The term | Refused, for example |
| - | - | - |
| `Value` | is a literal, a function, a definition, a local or a constructor of such | `f x` |
| `Local` | is a local | `next x` |
| `Total`, for `DropSafe` and `TotalPure` | calls no function that the domain does not know | `h true` where `h` is a local of the step |
| `Exact` | is a definition, or a method of one instance | a local of the same type |
| `Fact` | is an equation of the theorem, proved by a step of its own | `go = true` where the branch gives `go = false` |

An application has no field for a claim that a premise holds. Recursion, foreign
code and an open `match` are refused in each term of a proof, as they are in a
region.

The step also has to be **written** as the rule is, up to the names that it binds
(`flick-core/src/logic/rewrite/written.rs`). Where a side of the theorem calls a
variable that stands for `fun x -> e`, it is `e` with the argument for `x`, and no
name of the place is caught by a binder. The kernel would ask for less. It
compares values, so `let x = a in e` and `e` are equal to it for any total `a`, and
the name of a rule would not say what was done.

**Writing a proof.** The passes of the optimizer do not say what they did, and need
not. `Source::certify` takes the region and what a pass made of it, and tries each
rule of the task on the two sides (`flick-core/src/logic/rewrite/certify.rs`). The
proof names the first rule that says this step, or none, if both sides only compute
to the same. It is a proof like any other: `replace` checks it, and a mistake in the
writer loses a proof and accepts nothing.

**Numbers.** The kernel has no arithmetic, so there are two other ways. Neither
looks at the facts of the place, and an offer that names one is refused.

`Folds` is for a region of operators and literals alone, and needs the rule
`RW-N01/literal`. The certificate names the version of the policy and, in the order
in which they run, each operator with its type, its operands and its result. The
checker takes the operators from the region and computes them in integers of 128 bits
before it wraps them, without the functions that the optimizer and the backends
share. A float is added, subtracted, multiplied and divided by the machine of the
compiler, in its own width. What is not in the list has no answer: `**`, `%` of a
float, `BigInt`, a text, a call, a method of a class, and a local, since `x + 0.0` is
not `x` for `-0.0`.

`Linear` is for two sides that add, subtract, negate and compare `Int`s, with `if`,
`let`, `&&`, `||` and `not`. Their types are found out here, from the operators and
from the locals of the place. `Int` wraps and the integers of a proof do not. So the
prover of [contracts](proofs.md#12-the-contracts-of-puretotalv2) has to show that the sides are equal **and** that
each step of both is in the range of `Int`, and its own checker accepts the
certificate. `a + 1 - 1` is `a` for every `Int`, and still has no answer: `a + 1`
wraps for the largest one, and the proof would be about another sum.

**Steps of a machine.** Most parameters of a step have values without end, and its
states have not: the machine reaches few, and nobody else can make one. `Steps`
rests on both halves (`flick-core/src/ir/region/steps.rs`).

1. The machine is the value of a `machine` block, by its label. Its states are found by
   trying every input in each state, from the first one. An input with a count or a
   text has no end, and there is no answer. The number of states and the SHA-256 over
   their sorted digests, each as `flick spec` writes it, have to be those of the
   evidence.
2. The constructor of the states has a name with a `$`, which no source can write, so
   another package makes no state. A function of the host whose type names the state,
   also in a field or inside a function, leaves no answer. One with a type like `a -> a`
   is trusted to give back what it was given. In the program, each function that uses
   the constructor is run too, for all states and all values of its other parameters.
   It may use the constructor only for what it gives back, and each state that it gives
   has to be one of those found. So no local of the program holds another state.
3. A local that a side reads is then one of these states, or has a type with at most
   1,000 values. Both sides are run for each choice, at most 200,000 times, and have to
   give one value. A float is the same by its bits.
4. All of this holds in the program with all of its changes too: one change may bring a
   state that another relies on never to see.

The IR comes from a plugin, and no source gives all that it can say. A constructor in
another form than its type declares, and `===` of values that have parts, are not read.

Nothing of the facts of the place is used, so an offer that names one is refused, and
a difference may be at values that the place does not allow. An effect, a cell, a
function of a class, a value that is or holds a function and a run that does not
end have no answer. So there is none for an actor or for a journal, which keep their
state where other code can write.

A machine with [states inside states](../architecture/machine.md#states-inside-states) is
compared where it comes to rest. What its internal events do on the way is inside one
run: the answer says nothing of these steps one by one, and nothing of whether the
machine ever gets somewhere. A machine that passes through a state where it never rests
has no answer yet: its code builds that state, which is not one of those found.

What the release optimizer leaves of `step state Seal` is checked so in
`flick-core/tests/compiler/steps.rs`, against a table written by hand as well, and a
second process checks the file of it again.

- **Different** comes with a witness: values that the place allows, and what the
  two sides gave for them. It comes only from a run here. When the kernel refuses
  a proof, that says nothing about the two sides.
- **Samples prove nothing**, even if they are all the values there are. They end as
  `Tested`, which is no answer.
- **No answer** has a reason, and the reasons stay apart: the question is outside the
  domain (`Refused`), the proof is about something else or a step does not follow
  (`Invalid`), a number does not come out or a step may leave the range of `Int`
  (`Numbers`), a sample does not fit the locals (`Sample`), the checker has no way
  to decide it (`Unsupported`), or the work for one answer is done (`Exhausted`).
  Trying again with more work can help only with the last one.

The replay of one proof may take 2,000,000 steps, and `EveryCase` 200,000.

Only the answer *equal* changes the program. It says that the candidate may stand
there, not that it should: the grammar, the feasibility and the budget of the task
are for whoever searches and chooses.

## 9. What a plugin gives back

An [IR plugin](../src/content/docs/reference/plugins.md#evidence-for-a-rewrite)
may send evidence with its program, as the frame `"flick:certified-ir:v1"`:

```text
[input, program, [change, ...]]
change   = [module, function, [step, ...], [fact, ...], evidence]
evidence = ["proof", bytes] | ["every-case"] | ["folds", bytes] | ["linear"]
         | ["steps", module, machine, number of states, digest of the states]
```

`input` is the SHA-256 of the bytes that the plugin got, and `program` a `Program`
in CBOR. A change names a region by the way to it (§6) and the facts of the place
that its evidence uses.

The host takes all of it or nothing. It looks, in this order, at:

1. the digest of the input, so a result is taken once and not for another program;
2. the form and the types of the program, as for a plugin without evidence;
3. each change: the region at its place, taken from the program of the host, the form
   of what stands there now, as in §6, and then the evidence for it, as in §8;
4. the rest of the program: the input with exactly these parts replaced has to be
   the program of the plugin, down to the types and the spans, it says the same
   about who owns a value, and no new part reaches the function that it stands in;
5. the states of each machine that the evidence names, found once more in the program
   with all of its changes.

Each change is checked against the program before all of them. That alone is not
enough: with equal bodies, `a x` may become `b x` and `b x` become `a x`, and neither
ends. So the host puts all changes in place first, and then refuses a new part that
reaches the function it stands in, as in §6. What the other parts reach lies below
their functions, so every definition keeps its values, and what was shown of one part
still holds with the others. No two changes may lie inside one another.

All changes of one result share 200,000,000 steps, some ten seconds of a processor. A
result that needs more is refused, and the answer names the function where they ran out.

A result has no field for a profile, a rule or a registry. The kind of evidence
decides the profile, and the host says which profiles and rules it takes.

The plugins of a build are a **chain** (`flick-core/src/ir/region/chain.rs`). Each
step has the digest of its component, the digest of the program it gave and the
claims that were checked. A step without evidence ends the certified part. What a
later step claims is then about the program that this one left, and not about the
source. The digest of the chain covers all steps in their order.

### A result that is kept

A `Run`, `"flick:optimizer-run:v1"` (`flick-core/src/ir/region/run.rs`), is the
record of one search, whether it found something or not:

| Part | What it has |
| - | - |
| request | The plugin, the digest of its component and the digest of the program it got |
| outcome | The program with its evidence, and the claims that were checked; or why there is none |
| report | Estimates of a model, raw measurements with their environment, the policy that says when a result is good enough, how much of which grammar was searched, and what is left without an answer |

Only the claims are verified, and the record keeps them apart from the report.
Nobody checks the report, and no build depends on it.

A replay believes nothing in the record. It compares the whole request with what the
build would ask now: the name of the plugin, the digest of its installed component and
the digest of the program. The component is read for that and not run. Then the replay
checks the evidence again, and compares the claims it finds with the recorded
ones. The key of a claim has the closed code that the region reaches, so an edit of a
private body, of an instance or of the library makes a record old, also when all
interfaces stayed the same. The rules and the version of the registry are in the
key too.

A record that says "nothing was found" has no evidence, and nobody can check it. The
program stays as it was, so nothing wrong comes of it but a slower program. The build
says it in a note with the reason of the record, also when it has to have a result.

A record is a file of the project, as a lock file is. Whoever can write it can also
write "nothing was found" with the right digests, and then a build that has to have a
result passes without the faster program. They could as well take the plugin out of
the project, so this is a matter of the review of the repository and not of the
checker. No wrong program comes of it.

Inside one process, a checked program is an `Accepted`. Only the checker makes one.
It has no copy and no bytes, and it gives its modules out for the program that it
was checked for. So there is no way to use a result of another process without a
replay.

## 10. What is trusted

- The kernel and its reading of the IR into terms, as in [proofs §11](proofs.md).
- That the locals, their types and the facts of a region are those of its place.
  Only `Source::take` makes one from a program, and a plan cannot write to it.
- That the emitted code of a pure total term computes its value. This is
  the same trust as for a program without rewrites.
- For numbers (§8), the floats of the machine that compiles, and the prover of
  contracts with its reading of the IR.
- For the steps of a machine (§8), the reader of machines with its arithmetic, and
  that a function of the host for any type gives back no state that it did not get.
- For the result of a plugin (§9), nothing that the plugin says. What a build
  takes without evidence is the plugin's to answer for.
- For a stored proof (§7), that one step of it is one question to the kernel: the
  check of the types of its terms and the way its steps are put together.

Checked by: `cargo test -p flick-core --lib -- logic::rewrite ir::region`. For the
stored proof, one test changes every number, text and row of four proofs, one at a
time, and all changed proofs are refused.
