import Formal.Elab.Quant.Syntax
import Formal.Elab.Quant.Rel
import Formal.Elab.Quant.Subst
import Formal.Elab.Quant.DictSubst
import Formal.Elab.Quant.Alpha
import Formal.Elab.Quant.Hyp
import Formal.Elab.Quant.HypEmbed
import Formal.Elab.Quant.EntServes
import Formal.Elab.Quant.CoherenceBase
import Formal.Elab.Quant.SlotOk
import Formal.Elab.Quant.Coherence
import Formal.Elab.Quant.CoreSem
import Formal.Elab.Quant.WitnessProg
import Formal.Elab.Quant.WitnessCoherent
import Formal.Elab.Quant.WitnessDeriv
import Formal.Elab.Quant.Witness

/-!
# Quantified superclass entailment coherence (`QuantCoherence`)

Conservative extension of `Formal.Elab.Coherence` (`T6` / `T6b`) to quantified superclass
entailment, keeping `Formal.Elab.Coherence` and existing `T6a`/`T6b`/`T6a_core`/`T6b_core`
completely untouched.

## Modules

- `Syntax`, `Rel`: quantified constraints (`QSpec`, `SuperDecl`), dictionary lambdas/applications
  (`QDict`, `qapps`, `liftD`, `dinst`), quantified projection paths (`QPath`), closure (`QClo`,
  `QCloQ`), entailment (`QEnt`, `StrictQEnt`), directed normalization (`QRed`, `QNormal`), and
  semantic dictionary equivalence (`QEqv`).
- `Subst`, `DictSubst`: capture-avoiding type/dictionary substitution and instantiation lemmas,
  `QPath.toLam_eqv`, `QRedStar.toQEqv`, and plain-calculus embeddings (`Clo`/`Ent`/`Eqv`).
- `Alpha`: named α-renaming (`NamedQSpec.alphaRename_toQSpec`) and binder-permutation
  equivalence (`QSpec.AlphaEquiv`).
- `Hyp`, `HypEmbed`: explicit coherence premises (`QCoherent`), slot-bounded derivations, and
  conservative embedding `Coherent.toQCoherent`.
- `EntServes`, `CoherenceBase`: variance preservation (`qent_serves`), transitive plain/quantified
  closure soundness (`qclo_rep`, `qcloQ_rep`), and closed dictionary uniqueness
  (`qclosed_unique_common`, `qclosed_unique`).
- `SlotOk`, `Coherence`: slot transport (`qslot_ok`), acyclicity/non-circularity
  (`no_cyclic_superclass`, `no_self_quant_premise`, `no_circular_instance_slots`), strict overlap
  rejection (`strict_rejects_*`), diamond equivalence (`qdiamond_equiv`, `qdiamond_equiv_strict`),
  and extended coherence (`T6b_quant`, `T6b_quant_strict`).
- `CoreSem`: operational soundness in λFlick⁺ (`qent_eval`, `qeqv_sem`, `qdiamond_eval_eq`).
- `WitnessProg`, `WitnessCoherent`, `WitnessDeriv`, `Witness`: concrete witness of `QCoherent`,
  transitive & diamond derivations, strict overlap rejections, normalization-vs-equivalence
  separation, and the counterexample showing α-equivalence without coherence does not imply `QEqv`.
-/
