# From a contract to the bytecode

`flick prove` says that a function keeps its contract. It says so of the term that
the compiler reads from the source, and the VM runs bytecode. For one function this
page joins the two: `Shop.Gate.admit`, whose contract, memory program and bytecode
Lean checks as one chain.

```flick
opposite : Bool -> Bool
let opposite shut = not shut

admit : Bool -> Bool
let admit closed
where
  ensure (fun open -> open != closed)
=
  if closed then opposite closed else true
```

`admit_runs` (`formal/FormalCert/Gate.lean`) says: from every state of the VM's
machine with fuel for 8 steps, a call of the bytecode asks nothing of the host and
halts with the expected `Bool`. That value satisfies the contract, and no run halts
in another way.

## The links

| From | To | Why it holds |
| - | - | - |
| Source | Term of the contract language | Trusted: the compiler extracts it. `Gen/Contract.lean` shows the term |
| Term | Contract | `session_meets`, on the certificate that the prover of `flick prove` found |
| Term | Memory program | `agrees`: Lean computes both for each argument. A `Bool` has two values, so this is every call and no sample |
| Memory program | Result of a call | `block_returns`: the machine returns the value of the block, whatever the heap, the globals and the host hold |
| Memory program | Bytecode | `translate_correct`, after Lean made the translation again and found the same instructions as the VM |
| Bytecode | Run on the VM | Trusted: the Rust executor follows `stepByte`. `the_vm_admits_when_the_gate_is_open` runs both arguments against results written by hand |

`contract_reaches_bytecode` (`formal/Formal/Bytecode/Contract.lean`) puts the links
together for any function of the fragment. `Gen/Contract.lean` and `Gen/Gate.lean`
come from the same source file, and a test fails when either is not what the
compiler makes of it now.

Trusted besides: the kernel of Lean, and the Rust code that writes the two files.
The axioms are pinned: `propext`, `Classical.choice` and `Quot.sound`.

## The evidence

`flick/tests/cli/evidence-v1-theorem.json` is the chain as a file that
`flick spec replay` reads. Its entry in `theorems` has

- the function as the compiler takes it out of the checked IR
  (`docs/formal/rewrites.md`): digests of its body, of the code it reaches and of
  the declarations they use, and the profile;
- the contract, the memory program, the bytecode of the base translation and the
  bytecode after the passes. Each is `covered`. The last two are the same bytes:
  the passes find nothing to change in `admit`, and the test fails if they do;
- the digest of `Gate.lean`, the assumptions above and the commands under
  [Running](#running).

The digests say what the theorem is about, and prove nothing. A change of the
helper, of a branch, of the types or of the profile gives another function, and
`Theorem::stale` names the part that differs. Other names and places do not. `replay`
never takes the entry for a check: only Lean can say that the chain holds.

## The fragment

- One parameter of type `Bool`, and a result of type `Bool`.
- Blocks of `dup`, `drop`, a `Bool` literal, `not`, `branch` and `return`.
- The release profile, where the helper is inlined. The development profile calls it
  through the heap. `returned` has no value there, and `development_refused` says so.
- The base translation, without fusion.

An `Int` is outside. The model of the machine gives a `binary` operation no value, so
a chain for `+` or `<` needs that first.

## Each link broken

| Change | What fails |
| - | - |
| The helper returns its argument | `other_way_admit_false`: the contract is false. `other_helper_refused`: the old term and the new program differ, though they agree for one of the two arguments |
| The results of the branches exchanged | `exchanged_refused` |
| A jump moved by one instruction | `jump_refused` |
| The bytecode of another build | `other_bytecode_refused` |
| The other profile | `development_refused` |

## What is not covered

- **The passes that the VM runs by default**, for a function that they change.
  `optimizeAll_translate_correct` proves that the seventeen passes, as modelled in Lean, keep a scalar result. A chain for
  them needs the instructions that the VM has after the passes, and a check in Lean
  that `optimizeAll` makes the same ones. That is the first optimized case to add.
- Native code of the VM, JavaScript, Go and Wasm, and the machine itself.
- The optimizer of the compiler. It runs before the memory program, and `agrees`
  compares its result with the source, so an error of it would be found here. Nothing
  is said of its other results.
- Functions with calls, allocation, effects or host requests.

## Running

```sh
just lean            # the chain and its refusals
just formal-proofs   # writes both generated files again
cargo test -p flick-model --test bytecode_certs gate
cargo test -p flick --test cli spec_theorem

# writes the evidence again
FLICK_GATE_EVIDENCE=$PWD/flick/tests/cli/evidence-v1-theorem.json \
  cargo test -p flick --test cli the_evidence_of_a_theorem
```
