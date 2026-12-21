import Formal.ScopeStep
import Formal.FunctionTyping

/-!
# `Scope.run`

`Scope.run : ∀r e a. (∀s. Owner s →R⟨Scope s | r; e⟩ a) →R⟨r; e⟩ a`, for a function of any
form, not only a lambda: it is a `scope` whose body gives that function the owner.
-/

namespace Flick

variable {S : Sig}

theorem Row.obs_ty (a : Atom) (r : Row) : Row.obs r a.ty = Row.disch a r := by
  funext x; apply propext
  cases x <;> simp [Row.obs, Row.disch, Atom.ty_reach, and_comm]

/-- The stage `Scope.run` gives its function, `R⟨Scope s | r + Provided r s; e⟩`, is the bound of
the body of a `scope` (Scope): its obligations are those the end of the region discharges. -/
theorem scopeRun_stage (r ε : Ty) :
    (Ty.rtob (.run (.caps (Ty.tvar 0).reach) (r.up 1)) (.tvar 0) (ε.up 1)).asStage =
      .rt (Row.union (Row.scope (.tvar 0)) (Row.union (r.asRow.substT (shiftV 1))
        (Row.disch (.v 0) (r.asRow.substT (shiftV 1))))) (ε.asRow.substT (shiftV 1)) := by
  simp only [Ty.asStage, Ty.up_def, Row.substT_asRow, Stage.rt.injEq, and_true]
  funext x; apply propext
  cases x <;> simp [Ty.asRow, Row.union, Row.obs, Row.disch, Row.scope, Row.ofCaps, Ty.reach] <;>
    grind

/-- The step of `Scope.run f` keeps the type, for a closed value `f`. In the live discipline
the qualifier of `f` is live in the rows around the scope (`Const.ok` of `.scopeRun`). -/
theorem scopeRun_body {Ψ Θ f t T φ φ₀} {r ε : Ty} {C : Caps} (hv : Value f)
    (h : Typ S Ψ Θ [] f (.ex (.all 1 (.arrow (.owner (.tvar 0))
      (.rtob (.run (.caps (Ty.tvar 0).reach) (r.up 1)) (.tvar 0) (ε.up 1))
      (t.up 1) (C.substT (shiftV 1)))) φ₀))
    (hφ : (Stage.rt r.asRow ε.asRow).le φ) (hT : LeLive S t T)
    (hC : Row.Sub (Row.ofCaps C) r.asRow) :
    Typ S Ψ Θ [] (.scope (.app (f.rename (· + 1)) (.var 0))) (.ex T φ) := by
  have hr := (Typ.allInv hv h).rename (Γ' := [.mono (.owner (.tvar 0))]) (ξ := (· + 1))
    fun _ _ hj => by simp at hj
  refine .scope (F := Facts.none) (φ' := (Ty.rtob (.run (.caps (Ty.tvar 0).reach) (r.up 1))
    (.tvar 0) (ε.up 1)).asStage) ?_ (fun _ _ h => h.elim) ?_ ?_ hφ hT
  · rintro (h' | h')
    · exact (h.noIns hv).rename _ h'
    · cases h'
  · refine (Typ.app (hr.sub ⟨LeLive.refl, Stage.pure_le _⟩)
      (.var (σ := .mono (.owner (.tvar 0))) (ts := []) rfl rfl
        (fun _ _ h => False.elim h) LeLiveI.refl) ?_ LeLive.refl).cut
      (Entails.union_left _ _)
    have hs := hC.substT (shiftV 1)
    rw [Row.ofCaps_substT] at hs
    rw [scopeRun_stage]
    exact ⟨fun x hx => hx.elim id fun h' => .inr (.inl (hs x h')), fun _ h' => h'⟩
  · rw [scopeRun_stage]; exact Stage.le_refl _

/-- `Scope.run (λ. b)` and `scope b` run the same way: each creates the region at the end of
the regions, leaves the store alone and runs `b` with its owner, inside the region. -/
theorem scopeRun_agrees {root : Roots} {Q : Lbl → Prop} (hrt : Q .rt) (hp : Q .pure) {Λ : List Rgn}
    {μ : List Tm} {b : Tm} (hb : (Tm.lam b).Closed) :
    Steps root Q Λ μ (.scope b) (Λ ++ [Rgn.new]) μ (.inside Λ.length (b.subst (inst [.own Λ.length]))) ∧
    Steps root Q Λ μ (.app (.const .scopeRun) (.lam b)) (Λ ++ [Rgn.new]) μ
      (.inside Λ.length (b.subst (inst [.own Λ.length]))) := by
  have hs : ∀ {e : Tm}, Step root .rt Λ μ (.scope e) (.cfg (Λ ++ [Rgn.new]) μ
      (.inside Λ.length (e.subst (inst [.own Λ.length])))) := Step.ofR .scope
  have hinst : (Tm.app ((Tm.lam b).rename (· + 1)) (.var 0)).subst (inst [.own Λ.length]) =
      .app (.lam b) (.own Λ.length) := by
    simp only [Tm.subst]
    rw [hb.rename, hb.subst]; rfl
  refine ⟨.step hs hrt .refl, .step (Step.ofR (.scopeRun .lam)) hrt (.step hs hrt ?_)⟩
  rw [hinst]
  exact .step (Step.pure (E := [.inside Λ.length]) (fun F hF => by simp at hF; subst hF; trivial)
    (.beta .own)) hp .refl

/-- A `scope` with no facts about its region types as `Scope.run` of a lambda. A body that uses
a fact has no such typing: an instance of the binder may be any region. -/
theorem Typ.scopeRun_of_scope {Ψ Θ Γ b t T φ φ'} {r ε : Ty} (hn : b.NoIns)
    (hb : Typ S (Ψ.map (Ty.up 1)) (Facts.union (Θ.substT (shiftV 1)) Facts.none)
      (.mono (.owner (.tvar 0)) :: Γ.map (Scheme.up 1)) b (.ex (t.up 1) φ'))
    (hφ' : φ'.le (.rt (Row.union (Row.scope (.tvar 0))
      (Row.union (r.asRow.substT (shiftV 1)) (Row.disch (.v 0) (r.asRow.substT (shiftV 1)))))
        (ε.asRow.substT (shiftV 1))))
    (hφ : (Stage.rt r.asRow ε.asRow).le φ) (hT : LeLive S t T) :
    Typ S Ψ Θ Γ (.app (.const .scopeRun) (.lam b)) (.ex T φ) := by
  rw [← scopeRun_stage] at hφ'
  -- the lambda uses nothing but its rows: its qualifier is empty
  refine .app (.const (c := .scopeRun) (ι := ⟨t, .base .unit, Caps.none, r, ε⟩)
    (fun x h => by cases x <;> first | exact h.elim | exact h.1.elim) .refl) (.allI .lam (.lam ((hb.cut Entails.union_none).sub
      ⟨.refl, Stage.le_trans hφ' (Stage.le_use _ _)⟩) hn .refl)) (by rw [Stage.use_none]; exact hφ) hT

/-- `Scope.run` of a lambda types as a `scope` of its body. -/
theorem Typ.scope_of_scopeRun {Ψ Θ Γ b T φ} (h : Typ S Ψ Θ Γ (.app (.const .scopeRun) (.lam b)) (.ex T φ)) :
    Typ S Ψ Θ Γ (.scope b) (.ex T φ) := by
  have hn : ¬ Value (.app (.const .scopeRun) (.lam b)) := by
    intro hv
    cases hv with
    | ctorApp _ hK _ => simp [Tm.head] at hK
    | constApp hc _ => simp [Const.arity] at hc
  obtain ⟨_, _, _, _, hf, ha, hψ, hT⟩ := h.app_nonvalue _ _ _ _ rfl rfl hn
  obtain ⟨_, hok, hT'⟩ := hf.const_arrow (by intro E o cl h; cases h)
  obtain ⟨_, _, _, _, h, la, lψ, lt, -⟩ := hT'.arrow_left
  cases h
  have ha' := ha.conv (la.eq_plain_right rfl)
  have hs := hok.substT (shiftV 1)
  rw [Row.ofCaps_substT] at hs
  obtain ⟨_, _, _, _, hb, hn, hL⟩ := (Typ.allInv .lam ha').lam_arrow
  obtain ⟨_, _, _, _, h, la', lψ', lt', -⟩ := hL.arrow_left
  cases h
  obtain rfl := (la'.eq_plain rfl).owner_v_right
  rw [scopeRun_stage] at lψ'
  refine hT.typ' (fun hc i hi => hc i (.inr hi)) fun _ hT => ?_
  exact .scope (F := Facts.none) hn (fun _ _ h => h.elim)
    ((hb.sub (J' := .ex _ _) ⟨lt', Stage.le_refl _⟩).cut (Entails.union_left _ _))
    (Stage.le_trans lψ' ⟨fun x hx => hx.elim id fun h' => .inr (.inl (hs x h')), fun _ h' => h'⟩)
    (by simpa only [Stage.use_none, Ty.asStage] using Stage.le_trans lψ hψ) (lt.trans hT)

end Flick
