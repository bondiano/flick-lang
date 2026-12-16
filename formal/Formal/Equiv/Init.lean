import Formal.Equiv.EtaSuper
import Formal.HotSwap.Compat

/-!
# Contextual equivalence: module initialization

Top-level declarations are nested lets, initialized once in dependency order at the pure stage:
each right-hand side runs once, and every reference reads the value it gave. The core unfolds
`glob g` to its body at every reference instead (`Step.glob`). The two agree when the body runs
purely to a value (`PSteps`, a total run): a program ends with the literals of its copy whose
references to `g` read that value (`Ends.init`), which is what the program initialized once runs
after `let g = body` has bound it. A body that is no value runs where the global is named, on one
side of the simulation only (`Sim.globA`, `Sim.globC`, `Gives`): the left thread runs it while the
right one waits (`Run`), or the right one runs it as it catches up (`RJ.gives`). The value is
typed as the body is, so the roots with the body replaced by it are typed (`RootTy.init`).

Pure steps keep source code source code (`PSteps.src`): they allocate nothing and introduce no
run-time form.
-/

namespace Flick.Equiv

open Flick.HotSwap (rootsWithGlob)

variable {S : Sig}

theorem _root_.Flick.Frame.src_plug {F : Frame} {x : Tm} (h : (F.plug x).Src) :
    x.Src ∧ ∀ {y : Tm}, y.Src → (F.plug y).Src := by
  cases F <;> simp_all [Frame.plug, Tm.Src]

theorem src_plug : ∀ {E : List Frame} {x : Tm}, (plug E x).Src →
    x.Src ∧ ∀ {y : Tm}, y.Src → (plug E y).Src
  | [], _, h => ⟨h, id⟩
  | _ :: E, _, h => by
    obtain ⟨h₁, h₂⟩ := src_plug (E := E) h
    obtain ⟨h₃, h₄⟩ := Frame.src_plug h₁
    exact ⟨h₃, fun hy => h₂ (h₄ hy)⟩

/-- A pattern binds parts of the value it matches. -/
theorem matchP_src : ∀ (p : Pat) {v : Tm} {δ : List Tm}, matchP p v = some δ → v.Src →
    ∀ u ∈ δ, u.Src := by
  intro p
  induction p with
  | app p q ihp ihq =>
    intro v δ h hs u hu
    cases v <;> simp only [matchP] at h <;> try (cases h; done)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_append.mp hu with hu | hu
    · exact ihp ha hs.1 u hu
    · exact ihq hb hs.2 u hu
  | rfield l p r ihp ihr =>
    intro v δ h hs u hu
    simp only [matchP, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, a, ha, b, hb, rfl⟩ := h
    rcases List.mem_append.mp hu with hu | hu
    · exact ihp ha (Tm.Src.field hs hx) u hu
    · exact ihr hb hs u hu
  | or p q ihp ihq =>
    intro v δ h hs u hu
    simp only [matchP] at h
    rcases hp : matchP p v with _ | δ'
    · rw [hp] at h; exact ihq (by simpa using h) hs u hu
    · rw [hp] at h; cases h; exact ihp hp hs u hu
  | var =>
    intro v δ h hs u hu
    simp only [matchP, Option.some.injEq] at h
    subst h
    rw [List.mem_singleton] at hu
    subst hu
    exact hs
  | _ =>
    intro v δ h hs u hu
    cases v <;> simp only [matchP] at h <;> (try split at h) <;> simp_all

theorem _root_.Flick.Tm.Src.setField {l : Label} {w : Tm} (hw : w.Src) :
    ∀ {r r' : Tm}, r.Src → r.setField l w = some r' → r'.Src := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    intro r' hs h
    simp only [Tm.setField] at h
    split at h
    · cases h; exact ⟨hw, hs.2⟩
    · obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hs.1, ih hs.2 h₁⟩
  | _ => intro r' _ h; simp [Tm.setField] at h

theorem src_inst {δ : List Tm} (h : ∀ u ∈ δ, u.Src) (i : Nat) : (inst δ i).Src := by
  unfold inst
  split
  · exact h _ (List.getElem_mem _)
  · trivial

theorem src_inst1 {a : Tm} (h : a.Src) : ∀ i, (inst [a] i).Src :=
  src_inst fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact h

theorem src_inst2 {a b : Tm} (ha : a.Src) (hb : b.Src) : ∀ i, (inst [a, b] i).Src :=
  src_inst fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ha
    · exact hb

/-- A pure head step of source code gives source code. -/
theorem _root_.Flick.PHead.src {e e' : Tm} (h : PHead e e') (hs : e.Src) : e'.Src := by
  cases h with
  | @beta _ b _ => exact Tm.Src.subst (e := b) hs.1 (src_inst1 hs.2)
  | @fix _ f _ => exact Tm.Src.subst (e := f) hs.1 (src_inst2 hs.2 hs.1)
  | let_ => exact Tm.Src.subst hs.2 (src_inst1 hs.1)
  | letrec => exact Tm.Src.subst hs.2 (src_inst1 (show Tm.Src (.fix _) from hs.1))
  | @proj v _ _ _ hf => exact Tm.Src.field (r := v) hs hf
  | update _ _ hf => exact Tm.Src.setField hs.2 hs.1 hf
  | matchYes _ hm => exact Tm.Src.subst hs.2.1 (src_inst (matchP_src _ hm hs.1))
  | matchNo => exact ⟨hs.1, hs.2.2⟩
  | guardYes _ hm =>
    have hδ := src_inst (matchP_src _ hm hs.1)
    exact ⟨Tm.Src.subst hs.2.1 hδ, ⟨Tm.Src.subst hs.2.2.1 hδ, ⟨hs.1, hs.2.2.2⟩, trivial⟩⟩
  | guardNo => exact ⟨hs.1, hs.2.2.2⟩
  | tryVal => exact hs.1
  | intEq => trivial
  | funcRef => exact hs.2
  | _ => exact hs.elim

/-- **A pure step of source code gives source code**, the bodies of the globals being source code. -/
theorem _root_.Flick.PStep.src {root : Roots} (hR : root.Src) {a b : Tm} (h : PStep root a b)
    (ha : a.Src) : b.Src := by
  cases h with
  | head _ hh => obtain ⟨hr, back⟩ := src_plug ha; exact back (hh.src hr)
  | glob _ hg => obtain ⟨-, back⟩ := src_plug ha; exact back (hR.2 _ _ hg)

theorem PSteps.src {root : Roots} (hR : root.Src) {a b : Tm}
    (h : PSteps root a b) (ha : a.Src) : b.Src := by
  induction h with
  | refl => exact ha
  | step s _ ih => exact ih (s.src hR ha)

theorem Gives.of_psteps {R : Roots} {a v : Tm} (ha : a.Closed) (hcv : v.Closed)
    (hpe : PureEval R a) (hps : PSteps R a v) (hv : Value v) : Gives R a v := by
  by_cases hva : Value a
  · obtain rfl := hps.of_value hva; exact .inl ⟨rfl, hv⟩
  · exact .inr ⟨ha, hcv, hva, hpe, hps, hv⟩

/-- **The roots with the body of a global replaced by the value it gives are typed**: the value is
source code, and typed as the body is (`Typ.psteps`). -/
theorem _root_.Flick.RootTy.init {root : Roots} (hroot : RootTy S root) (hrs : root.Src)
    {g : Nat} {b v : Tm} (hg : root.glob g = some b) (hps : PSteps root b v) :
    RootTy S (rootsWithGlob root g v) where
  svc := hroot.svc
  glob h u hu := by
    simp only [rootsWithGlob] at hu
    split at hu
    · rename_i hh
      cases hu; subst hh
      obtain ⟨-, s, hs, ht⟩ := hroot.glob _ _ hg
      exact ⟨(hps.src hrs (hrs.2 _ _ hg)).noHas, s, hs, ht.psteps hroot hps⟩
    · exact hroot.glob _ _ hu
  globs h s hs := by
    simp only [rootsWithGlob]
    split
    · rfl
    · exact hroot.globs h s hs
  svcBelow := hroot.svcBelow

/-- The copy of a typed source program whose references to `g` read the value its body gives is
a program. -/
theorem Prog.init {root : Roots} {g : Nat} {b v C : Tm} (p : Prog S root C) (hs : C.Src)
    (hg : root.glob g = some b) (hps : PSteps root b v) (hv : Value v) :
    Prog S root (C.inl g v) := by
  obtain ⟨hroot, hrs, hb, t, φ, ht, hyf, hφ⟩ := p
  have hsv := hps.src hrs (hrs.2 _ _ hg)
  exact ⟨hroot, hrs, fun q h => hb q ((Tm.has_inl hsv.noHas _ _).mp h), t, φ,
    ht.inl (hroot.init hrs hg hps) (by simp [rootsWithGlob]) hv hs, hyf, hφ⟩

/-- **Module initialization**: a typed program ends with the literals of its copy whose references
to the global `g` read the value its body gives, when the body runs purely to a value. Without a
value body, the global unfolds and its body runs on one side only (`Sim.globA`, `Sim.globC`). -/
theorem Ends.init {root : Roots} {g : Nat} {b v C : Tm} (p : Prog S root C) (hs : C.Src)
    (hg : root.glob g = some b) (hps : PSteps root b v) (hv : Value v) (o : Lit) :
    Ends root C o ↔ Ends root (C.inl g v) o := by
  have hroot := p.1
  have hrs := p.2.1
  obtain ⟨-, s, -, ht⟩ := hroot.glob _ _ hg
  have hsv : v.Src := hps.src hrs (hrs.2 _ _ hg)
  have hcb : b.Closed := p.glob_closed hg
  have hgv : Gives root b v :=
    .of_psteps hcb (closed_of_typ (ht.psteps hroot hps)) (ht.pure_eval hroot) hps hv
  have p' := p.init hs hg hps hv
  have hc : Ctx (.glob g) v C (C.inl g v) := Ctx.of_inl hs
  have hA : ∀ {x : Pos}, Sim (World.empty root True True) x (.glob g) v :=
    .globA trivial trivial hg hcb hgv hv hsv.noIns (Sim.refl hsv _ (by decide))
  have hC : ∀ {x : Pos}, Sim (World.empty root True True) x v (.glob g) :=
    .globC trivial trivial hg hcb hv hgv hsv.noIns (Sim.refl hsv _ (by decide))
  exact ⟨Ends.sim (hc.sim_of (fun _ _ _ => hA) hsv (by decide) p.noLzTop p'.noLzTop) p p'
      hs.noSettle (Tm.Src.inl hsv hs).noSettle,
    Ends.sim (hc.symm.sim_of (fun _ _ _ => hC) trivial (by decide) p'.noLzTop p.noLzTop) p' p
      (Tm.Src.inl hsv hs).noSettle hs.noSettle⟩

/-- **Eta holds of a global whose body runs purely to a value** in the programs of a root: they
end as their copies whose references read the value, and `eta` of the value relates those. -/
theorem EtaHolds.glob_init {root : Roots} {g : Nat} {b v : Tm} (hg : root.glob g = some b)
    (hps : PSteps root b v) (hv : Value v) : EtaHolds S root (.glob g) := by
  intro C₁ C₂ hc p₁ p₂ o
  obtain ⟨-, s, -, ht⟩ := p₁.1.glob _ _ hg
  have hsv : v.Src := hps.src p₁.2.1 (p₁.2.1.2 _ _ hg)
  have hcv : v.Closed := closed_of_typ (ht.psteps p₁.1 hps)
  have s₁ : C₁.Src := hc.symm.src (show Tm.Src (.lam (.app (.glob g) (.var 0))) from ⟨trivial, trivial⟩)
  have s₂ : C₂.Src := hc.src trivial
  rw [Ends.init p₁ s₁ hg hps hv, Ends.init p₂ s₂ hg hps hv]
  have hc' := hc.inl (g := g) hsv
  simp only [Tm.inl, ite_eq_left] at hc'
  exact eta (f := v) (.inr hv) hsv root _ _ (by rw [hcv.rename]; exact hc')
    (p₁.init s₁ hg hps hv) (p₂.init s₂ hg hps hv) o

/-- **Eta-reduction of a computed global**: `fun x -> g x` and `g` are contextually equivalent when
every typed root gives `g` a body that runs purely to a value (`PSteps`, a total run): a global
initialized once, such as `pipeline = compose show double`, whose reference `let render n =
pipeline n` T097 writes `let render = pipeline`. A body that runs forever is excluded: the
expansion is made at once while naming the global runs it. -/
theorem eta_glob_init {S : Sig} {g : Nat}
    (hg : ∀ root, RootTy S root → ∃ b v, root.glob g = some b ∧ PSteps root b v ∧ Value v) :
    CtxEquiv S (.lam (.app (.glob g) (.var 0))) (.glob g) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨b, v, hgb, hps, hv⟩ := hg root p₁.1
  exact EtaHolds.glob_init hgb hps hv C₁ C₂ hc p₁ p₂ o

end Flick.Equiv
