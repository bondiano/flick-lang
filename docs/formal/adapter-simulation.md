# A program that follows a machine

`examples/traced-upload` has a machine, `Shop.Upload`, and an uploader,
`Shop.Uploader`, that does not call it. The uploader has rules of its own, a
real file, a rename that may take too long, and a queue of answers. This page
says in what sense the uploader keeps to the machine, what was proved of it,
what was only tried, and what is assumed.

There are three things, and each says something else:

| | What it is about | What it says |
| - | - | - |
| [`Formal/Simulation/Upload.lean`](../../formal/Formal/Simulation/Upload.lean) | a model of the uploader, with any number of bytes asked for and of renames | every run keeps to the machine |
| `Shop.Rules`, run by `flick spec verify` | the same model in Flick, `Shop.Model`, with two renames at most | the same, of 326 states; and the first wrong step of each fault |
| `flick spec trace` | the uploader itself, one run | this run keeps to the machine, as far as it was recorded |

Nobody proved that `Shop.Model` is `Shop.Uploader`. Section 6 says what
connects them.

## 1. Steps and what is seen of them

A step of the program is **seen** or **hidden**. What others see is this, and
nothing else:

| Seen | Who sees it |
| - | - |
| the program asks for something, and is taken or refused, with the commands in order | the caller |
| an answer to the rename `origin` is taken for one to `named` | the caller |
| the uploader gives up on a rename | the caller |
| it looks for the file, and says whether it is there | the caller |
| a rename takes place | whoever reads the directory |
| the directory is removed | whoever reads the directory |

Hidden are the fiber of a rename that starts, a rename that the disk cannot do,
and an answer that came late and changes nothing.

**Order.** One step shows all its commands at once, in the order in which the
machine gives them: `[Audit, Commit bytes]`. A step that refuses shows none.
What the program does with a command later is another step. So the contract
orders the commands of one decision and the decisions among each other. It says
nothing of the time between them, and a rename may take place at any time
between the command and the answer.

**When it happens.** A publication takes place at the step where the disk does
the rename. That is after `Publish` and its commands, and before the answer or
without one. A model that makes one step of the three is too coarse: it has no
run where the uploader gives up between them, which is the run that this
example is about.

The machine alone does not know whether a rename took place. `Ideal` in
`Shop.Related` adds the three facts that its surroundings keep: how many renames
were asked for, whether the disk did one, and whether the program is over.

## 2. The relation

| The uploader | The machine |
| - | - |
| `Open`, `Closed`, `Waiting`, `Lost`, `Done` | `Writing`, `Sealed`, `Publishing`, `Uncertain`, `Published` |
| bytes written | `bytes` |
| renames it asked for | how many times `Commit` was given |
| the file is there | a `Commit` took place |
| the directory was removed | the program is over |

`project` is this table. It is the view that the conditions of the machine are
about, so a condition that `flick spec verify --backend proof` proves of the
machine holds of the uploader (`Simulates.always`). `uploader_bytes` does this
for `at most four bytes`: the uploader compares other numbers than the machine.

The relation has a second half, which the machine does not say (`World.Ok`):

- Only the **last** rename may still take place, and only while the uploader
  waits for it or has given up on it.
- While it waits, the answer on its way agrees with the disk.
- Before the end nobody finds a file.

**Who may do what.** One answer ends a wait, and only an answer to the rename
that is waited for: `Waiting` keeps its name. An answer with another name is
hidden and changes nothing. Who gave up looks for the file, and nobody asks for
a second rename before that. The directory belongs to the scope of the program,
which ends once, and not while a rename is waited for or lost.

## 3. What is proved

In `formal/`, for the model with any number of bytes and renames:

| Theorem | Says |
| - | - |
| `Upload.follows` | each step that is seen is one of the machine that shows the same, and a hidden one leaves it where it is |
| `Simulates.traces`, `Simulates.always` | so what is seen of a run is a run of the machine, and what holds in each of its states holds here |
| `Upload.measured`, `Upload.goes` | each hidden step makes a number smaller, so a run that goes on shows something again and again |
| `Upload.may_give_up`, `Upload.may_look` | the uploader can give up or look whenever the machine can |
| `Simulates.leads_to` | with these, a promise of the machine is one of the uploader |

**Progress needs more than steps that match.** A program that hides for ever
follows every machine (`silent_simulates`), and no finite record tells it from
one that is slow. So `leads_to` asks for two things besides the simulation: the
number that hidden steps make smaller, and the fairness that the promise is
about. Here this is what `UploaderFollows` writes down: `fairness weak Timeout`,
the clock goes on, and `fairness weak Look`, the program asks. Neither is about
the disk. No promise here needs an answer to *exist*: the clock ends the wait.
A promise that says "published" would need one that the disk makes an answer and
one that the queue delivers it, and these are two different ones.

## 4. What the faults show

Each fault changes one thing in `Shop.Model`. Where a step has no match, no
relation at all would help, because what is seen is not a run of the machine
(`no_relation`).

| Fault | In the model | In a record |
| - | - | - |
| an answer is taken for one to another rename | refused | refused: no such attempt was sent |
| a late success counts for the next rename | refused | refused: it has its outcome already |
| a command on a refusal | refused | refused: the turn asked for no such command |
| commands when nobody asked | refused; in Lean such a step has no place for them | cannot be written: only a turn has commands |
| the directory is removed twice | refused | **not seen**: a record has no line for it |
| a rename is tried again in silence, for ever | every step matches; the hidden ones do not end, so no promise holds | **not seen** |
| a disk that says "done" before it is | refused | **not seen**: a record has what the disk said |
| a disk that does a rename after it was looked for | refused | **not seen**, as above |

The recorded run is the same story as the counterexample of the client in
`examples/verified-upload` that does not look at names: it publishes, gives up,
finds no file, publishes again, and then the answer to the first rename comes.
There it ends the second wait. Here the record has the line `Late`. Without
that line, and with the answer taken for the second, it is the second row above.

The last two are not faults of the uploader. They are the two promises of the
disk that it cannot do without.

## 5. What is assumed of the disk

1. **An answer is true.** A disk that answers and then loses the rename leaves
   the uploader at `Published` without a file (`early_answer`).
2. **What was looked for and not found does not take place later.** The
   uploader looks, sees no file and asks again. If the first rename takes place
   after that, the file is there while the program thinks that it is not
   (`late_rename`). A `rename` of an operating system that hangs, on a network
   disk for one, does not promise this. The example keeps the promise because
   its `Store` makes the first rename fail once it was given up on. A program
   that has to do without the promise needs a disk that refuses an old attempt,
   by a number that grows or by a name that only the last attempt knows.
3. **The disk does a rename at most once**, and not after the directory is gone.

The same three are asked of any provider. Beside the models of the package
`machine`:

| Here | The model of a service | What takes its step |
| - | - | - |
| a rename that hangs, or its answer in the queue | a message in `Machine.Channel.bounded` | `Deliver` is the answer that is taken, `Lose` a rename that never answers |
| the limit of a wait | a timer of `Machine.Clock` | `Fire`: the uploader waits no longer |
| what the disk keeps after the program ended | `Machine.Journal` | nothing: this uploader keeps nothing, so a crash is not in its model |

A call that none of these has a step for has no match, and the relation stops
there: `View.why` is the reason and the run is the way to it. It does not make
up an outcome.

The queue of the uploader has no limit, and the one of the model has one. That
is no difference here, as a rename answers once.

## 6. The trust boundary

Checked by a machine: the theorems above; the verdicts of `flick spec verify`
on `Shop.Model`; that a record is a run of `Shop.Upload`.

Written by hand, and trusted:

- `Shop.Model` from `Shop.Uploader`. It has one action for each place where the
  uploader waits or is called. The code between two of them runs without a wait
  on state that only the uploader has, so nothing comes between.
- `Formal/Simulation/Upload/World.lean` from `Shop.Model`. It counts bytes and
  renames where the Flick model has two sizes and two names.
- What the uploader records. It writes the record itself, so one that lies
  passes.

`flick/tests/cli/spec_simulation.rs` runs the specs and the faulty records.

**Ownership.** Two of the duties above could be types. A wait that gives its
name to one answer, and a directory with one end, are values to be used once,
as in [`ownership.md`](ownership.md): with them a second cleanup would not
compile, and neither would a second use of the same attempt. The scope of the
program already does this for the directory. Ownership says nothing of whether
an answer is for this attempt, of the order of commands, of what a disk did, or
of whether a program ever gets further.

**What lasts longer than the program.** Two neighbours ask for more.
[Keeping the state when a turn fails](https://github.com/bondiano/flick-lang/issues/1899)
is about a turn whose new state must not be half there. Here a turn is one pure
decision and one write of a `Ref`, so there is no half of it, and nothing is
promised when a write of the file fails.
[An actor that outlives its process](https://github.com/bondiano/flick-lang/issues/1903)
has to remember that it *may* have asked before it asks, and its attempts have
names that last. Of the two, this uploader has the first rule in memory only:
it is at `Waiting` before the rename starts. Its names end with the process. So
nothing here says anything of a run with a crash.
