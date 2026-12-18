import Formal.Elab.QuantHeld.Syntax
import Formal.Elab.QuantHeld.Ent
import Formal.Elab.QuantHeld.Subst
import Formal.Elab.QuantHeld.Value
import Formal.Elab.QuantHeld.Inv
import Formal.Elab.QuantHeld.Hyp
import Formal.Elab.QuantHeld.Eval
import Formal.Elab.QuantHeld.Bisim
import Formal.Elab.QuantHeld.Exact

/-!
# Coherence of held and rank-2 quantified constraints (`QuantHeldCoherence`)

Extends `Formal.Elab.QuantCoherence` to quantified constraints as GADT constructor contexts hold
them, as instance contexts and signatures carry them, and with quantified premises (rank 2),
leaving the existing theorems untouched (`docs/formal/elaboration.md`, "Held and rank-2
quantified constraints").

## Modules

- `Syntax`, `Ent`: rank-2 quantified constraints (`QSpec2`), forms (`HF`), assumptions with
  provenance (`HG`), instances with quantified contexts (`HInst`, `HProg`), closure (`HClo`,
  `HCloQ`), entailment (`HEnt`) and the strict relation with `FLICK-T114` (`StrictHEnt`).
- `Subst`: type substitution on forms.
- `Value`, `Inv`: dictionary values (`SV`) and their inversion; the fundamental lemma `HEnt.sv`
  (a derivation closed by values is a value).
- `Hyp`: the checker's guarantees (`HCoherent`).
- `Eval`: evaluation to head forms (`Ev`), the evaluation hypothesis (`Evaluates`) and subject
  reduction (`Ev.sv`).
- `Bisim`: relatedness, a coinductive bisimulation (`Rel`); `sv_rel`, `held_coherent`,
  `T6b_held`, `T6b_held_strict`.
- `Exact`: exact equality (`QEqv`, semantic equality) for closed derivations without lambdas
  (`held_exact`, `held_exact_sem`, `held_exact_strict`).

## Main theorems

- `held_value`: a held dictionary, built at its construction site by a derivation closed by
  values, is a value of the held form.
- `StrictHEnt.held_alone`: the strict relation uses evidence from a held dictionary only when no
  other plain evidence serves the constraint (`FLICK-T114`).
- `held_coherent`: under `HCoherent` and `Evaluates`, two derivations of the same forms, closed
  by values, give pointwise related dictionaries.
- `T6b_held`, `T6b_held_strict`: with an observer that respects relatedness (`HSim`), the two
  elaborations give the same result.
- `held_exact`, `held_exact_sem`, `held_exact_strict`: closed derivations without lambdas are
  `QEqv` and semantically equal under the plain part's `QCoherent`.

## Assumptions

- `Evaluates P`, a named hypothesis of the theorems, not an axiom: every plain value evaluates
  to a head form. Superclass and slot acyclicity (`FLICK-C008`) and the Paterson conditions are
  meant to ensure it; termination is not mechanized.
- Held dictionaries are construction-site values (`SVClose`): the model has no explicit
  dictionaries, which `FLICK-T114`'s distrust guards against in the checker.
- These are proofs about the model, not about the Rust checker.
-/
