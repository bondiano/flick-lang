import Formal.TypeIndex.Syntax
import Formal.TypeIndex.Positivity
import Formal.TypeIndex.Kinding
import Formal.TypeIndex.Reduce
import Formal.TypeIndex.Cert
import Formal.TypeIndex.Examples
import Formal.TypeIndex.Replicate
import Formal.TypeIndex.Induction.Sound

/-!
# Higher-Order Type-Level Index Reduction and Checked Conversion (`Formal.TypeIndex`)

Re-exports the mechanization of Flick's higher-order static index fragment
(`docs/formal/type-level.md`) and its checked conversion boundary
(`docs/formal/proofs.md` §2):

- `Formal.TypeIndex.Syntax`: `IndexKind`, de Bruijn `Term` with binder hints,
  parallel substitution laws (`Term.subst_comp`), α-equivalence
  (`eraseNames_alpha_eq`), and three-valued ordered matching with substitution-
  stable apartness (`apart_subst_stable`).
- `Formal.TypeIndex.Positivity`: `Symbol.Uncons` measure decrease
  (`symbolUncons_length_lt`), strict positivity checking (`checkKindDecls_sound`),
  and structural-descent recursion admission (`admitsRec_sound`).
- `Formal.TypeIndex.Kinding`: matchability subkinding (`arrow_sub_fun`,
  `not_fun_sub_arrow_type`, `subkind_iff`), environment validity (`Env.Valid`),
  substitution kinding (`HasKind.subst`), and α-invariant kinding
  (`AlphaEquiv.preserves_kind`).
- `Formal.TypeIndex.Reduce`: small-step reduction (`Step`) with kind preservation
  (`Step.preserves_kind`), declarative conversion (`Conv`), call-by-need NbE
  with single-force matching and neutral quotation (`quoteNeutral_isNeutral`,
  `evalTraced_quote_conv`, `normTraced_conv`), and fuel/α-determinism
  (`normTraced_fuel_det`, `normTraced_alpha_det`).
- `Formal.TypeIndex.Cert`: self-contained conversion certificates (`ConvCert`)
  and independent replay (`checkConv`) with soundness (`checkConv_sound`).
- `Formal.TypeIndex.Examples`: closed `Map Not [Yes, No] = [No, Yes]` (`rfl`),
  blocked `Map Id xs`, inductive `Map Id xs` laws, negative kind rejections, and
  counterexamples for noninjective inversion, unselected vs selected domain
  errors, and forged conversion witnesses.
- `Formal.TypeIndex.Replicate`: Peano `Add` conversion, canonical `Nat` boundary
  onto `Vec` (`vec_conv_of_cert`), and `replicate : ∀ n a. SNat n ->P a ->P Vec n a`
  (`replicate_typed`, `replicateRoots_typed`, `replicate_three_add_one_two_typed`).
- `Formal.TypeIndex.Induction`: an experiment that no checker of programs uses
  (`docs/formal/index-induction.md`): conversion of open terms at every instance
  (`Conv.subst`), explicit induction over a natural or a list, and the soundness
  of replayed evidence (`replay_sound`).
-/
