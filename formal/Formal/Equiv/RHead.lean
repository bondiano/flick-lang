import Formal.Equiv.Force
import Formal.Lazy

/-!
# Contextual equivalence: a runtime head step that keeps the regions

A runtime head step of the left side that does not touch the regions is answered by the same
step of the right side, once it has caught up the values, errors and signals the step reads
(`rhead_sim`); a force of a `born` pair as `force_sim` says.
-/

namespace Flick.Equiv

open Flick.Elab (All2 ORel)

variable {W : World}

/-- The redexes of steps that touch the regions. -/
def _root_.Flick.Tm.Reg : Tm → Prop
  | .scope _ | .inside _ _ | .hdl _ _ _ _ => True
  | .app (.const .open_) _ | .app (.const .op) _ | .app (.const .leaseGet) _ => True
  | _ => False

/-- An answer by one head step that keeps the stores. -/
theorem HAns.one {μ μ₂ : List Tm} {r₂ r' W₁ μ₂a r₂a r₂'}
    (hj : RJ W μ₂ r₂ W₁ μ₂a r₂a) (hs : ∀ Λ, RHead Λ μ₂a r₂a Λ μ₂a r₂') (h : Sim W₁ .any r' r₂')
    (hst : StR W μ μ₂) : HAns W μ₂ r₂ μ μ r' :=
  ⟨W₁, μ₂a, r₂a, W₁, μ₂a, r₂', hj, HSeqP.one hs, World.le.refl _, h, hj.st _ hst, fun _ _ => rfl⟩

theorem HAns.pure {μ μ₂ : List Tm} {r₂ r' W₁ μ₂a r₂a r₂'}
    (hj : RJ W μ₂ r₂ W₁ μ₂a r₂a) (hs : PHead r₂a r₂') (h : Sim W₁ .any r' r₂')
    (hst : StR W μ μ₂) : HAns W μ₂ r₂ μ μ r' :=
  ⟨W₁, μ₂a, r₂a, W₁, μ₂a, r₂', hj, .inr (.inl ⟨_, hs, .refl⟩), World.le.refl _, h, hj.st _ hst, fun _ _ => rfl⟩

/-- **A runtime head step** that keeps the regions. Neither side takes a dead arm: what the
step gives has no lazy cell where a pattern reads (`hzl`, `hzr`). -/
theorem rhead_sim {Λ Λ' : List Rgn} {μ μ' μ₂ : List Tm} {r r' r₂ : Tm}
    (hh : RHead Λ μ r Λ' μ' r') (hreg : ¬ r.Reg) (h : Sim W .top r r₂) (hav : AppV r r₂)
    (hst : StR W μ μ₂)
    (hglob : ∀ g v, W.R.glob g = some v → v.Src) (hcl : W.B → r.Closed ∧ r₂.Closed)
    (hmvl : r.MatchVals) (hmvr : r₂.MatchVals)
    (hel : r.EtaInv) (her : ∀ μ' a, AStar W.R μ₂ r₂ μ' a → a.EtaInv)
    (hcell : ∀ (l : Nat) (c : Tm), μ[l]? = some c → c.IsCell → ∃ c', μ'[l]? = some c' ∧ c'.IsCell)
    (hzl : ¬ r'.LzTop .any) (hzr : ∀ r₂', (∀ Λ, RHead Λ μ₂ r₂ Λ μ₂ r₂') → ¬ r₂'.LzTop .any) :
    HAns W μ₂ r₂ μ μ' r' := by
  cases hh with
  | @refMake v _ _ hv =>
    obtain ⟨f', v', rfl, h₁, h₂⟩ := h.inv_app (RHead.refMake (Λ := []) (μ := []) hv).not_value
    obtain ⟨hvf', hv'⟩ := hav.vals
    obtain ⟨k, rfl, hk⟩ := h₁.inv_const (fun _ _ => hvf'.notPend)
    refine ⟨W, μ₂, _, _, _, _, RJ.unEta (g := .const .refMake) hv' hk, HSeqP.one (fun _ => .refMake hv'),
      World.le_addL _ _ _ .sym,
      .loc (k := .sym) (.inr ⟨rfl, rfl, rfl⟩), hst.alloc (h₂.mono (World.le_addL _ _ _ _)),
      fun n hn => getElem?_append_old (hst.j₁ n hn).1⟩
  | refGet hc hnc =>
    obtain ⟨f', a', rfl, h₁, h₂⟩ := h.inv_app (RHead.refGet (Λ := []) hc hnc).not_value
    obtain ⟨hvf', ha'⟩ := hav.vals
    obtain ⟨k, rfl, hk⟩ := h₁.inv_const (fun _ _ => hvf'.notPend)
    have rj := RJ.unEta (W := W) (μ := μ₂) (g := .const .refGet) ha' hk
    obtain ⟨l', rfl, hloc⟩ := h₂.inv_loc (fun _ _ => (her _ _ rj.steps).1.2) (fun _ _ => ha'.notPend)
    rcases hloc with ⟨k, hl⟩ | ⟨hB, hH⟩
    · obtain ⟨c, c', hc₁, hc', hcr⟩ := hst.cell _ _ _ hl
      rw [hc] at hc₁; cases hc₁
      cases k with
      | sym =>
        have hcr : Sim W .top _ c' := hcr
        exact HAns.one rj (fun _ => .refGet hc' (fun h => hnc (hcr.top_isCell.2 h))) hcr.lower hst
      | born v v' =>
        rcases hcr.state with ⟨hl₁ | hl₁ | hl₁, -⟩ | ⟨-, hnc', hs⟩
        all_goals first
          | (subst hl₁; exact (hnc trivial).elim)
          | exact HAns.one rj (fun _ => .refGet hc' hnc') hs.lower hst
    · obtain ⟨-, e, e', hhl, -, -⟩ := hst.hrel _ _ hH
      obtain ⟨-, -, -, -, -, -, c, hc₁, hstL⟩ := hst.hl _ _ hhl
      rw [hc] at hc₁; cases hc₁
      rcases hstL with rfl | rfl | ⟨_, rfl, -⟩ <;> exact (hnc trivial).elim
  | refGetCell hc hic =>
    obtain ⟨f', a', rfl, h₁, h₂⟩ := h.inv_app (RHead.refGetCell (Λ := []) hc hic).not_value
    obtain ⟨hvf', ha'⟩ := hav.vals
    obtain ⟨k, rfl, hk⟩ := h₁.inv_const (fun _ _ => hvf'.notPend)
    have rj := RJ.unEta (W := W) (μ := μ₂) (g := .const .refGet) ha' hk
    obtain ⟨l', rfl, hloc⟩ := h₂.inv_loc (fun _ _ => (her _ _ rj.steps).1.2) (fun _ _ => ha'.notPend)
    rcases hloc with ⟨k, hl⟩ | ⟨hB, hH⟩
    · obtain ⟨c, c', hc₁, hc', hcr⟩ := hst.cell _ _ _ hl
      rw [hc] at hc₁; cases hc₁
      cases k with
      | sym =>
        have hcr : Sim W .top _ c' := hcr
        exact HAns.one rj (fun _ => .refGetCell hc' (hcr.top_isCell.1 hic)) .todo hst
      | born v v' =>
        rcases hcr.state with ⟨-, hr₁ | hr₁⟩ | ⟨hnc, -, -⟩
        · subst hr₁; exact HAns.one rj (fun _ => .refGetCell hc' trivial) .todo hst
        · subst hr₁; exact HAns.one rj (fun _ => .refGetCell hc' trivial) .todo hst
        · exact (hnc hic).elim
    · obtain ⟨-, e, e', -, hhr, -⟩ := hst.hrel _ _ hH
      obtain ⟨-, -, -, -, -, -, c', hc', hstR⟩ := hst.hr _ _ hhr
      rcases hstR with rfl | ⟨_, rfl, -⟩
      · exact HAns.one rj (fun _ => .refGetCell hc' trivial) .todo hst
      · exact HAns.one rj (fun _ => .refGetCell hc' trivial) .todo hst
  | @refSet v l _ _ hv hl₀ =>
    obtain ⟨f', v', rfl, h₁, h₂⟩ := h.inv_app (RHead.refSet (Λ := []) hv hl₀).not_value
    obtain ⟨hvf, hv'⟩ := hav.vals
    obtain ⟨k₀, c', a', rfl, hk₀, h₃, h₄, hval⟩ := h₁.inv_appV (fun _ _ => hvf.notPend)
    have hca := app_value_parts (hval hvf)
    obtain ⟨m, rfl, -⟩ := h₃.inv_const (fun _ _ => hca.1.notPend)
    obtain rfl := etaN_const_app (hval hvf)
    have rj := RJ.unEta (W := W) (μ := μ₂) (g := .app (.const .refSet) a') hv' hk₀
    obtain ⟨l', rfl, hloc⟩ := h₄.inv_loc (fun _ _ => (her _ _ rj.steps).1.1.2) (fun _ _ => hca.2.notPend)
    rcases hloc with ⟨k, hl⟩ | ⟨hB, hH⟩
    · have hv' := hv'
      have hnj : ∀ n, W.J₁ n → n ≠ l := fun n hn e => hst.not_j₁ hl (e ▸ hn)
      have hnd : ∀ l₀ v₀ v₀', ¬ W.D l l₀ v₀ v₀' := fun l₀ v₀ v₀' hd => by
        have ⟨_, _, _, _, _, _, hdone, _, _⟩ := hst.done l l₀ v₀ v₀' hd
        obtain ⟨c', hc', hic'⟩ := hcell l (.done v₀) hdone trivial
        rw [List.getElem?_set_self hl₀] at hc'; cases hc'
        exact hv.not_cell hic'
      refine ⟨W, μ₂, _, W, _, _, rj, HSeqP.one (fun _ => .refSet hv' (hst.lt₂ hl)), World.le.refl _,
        .lit, hst.set hl ?_ hnd, fun n hn => getElem?_set_of_ne (hnj n hn)⟩
      cases k with
      | sym => exact h₂
      | born v₀ v₀' =>
        obtain ⟨c, c', -, -, hcr⟩ := hst.cell _ _ _ hl
        exact ⟨hcr.val, hcr.val', hcr.cl, hcr.cl', hcr.noIns, hcr.rel,
          .inr ⟨hv.not_cell, hv'.not_cell, h₂⟩, hcr.flag⟩
    · obtain ⟨-, e, e', hhl, -, -⟩ := hst.hrel _ _ hH
      obtain ⟨-, -, -, -, -, -, c, hc, hstL⟩ := hst.hl _ _ hhl
      have hic : c.IsCell := by rcases hstL with rfl | rfl | ⟨_, rfl, -⟩ <;> trivial
      obtain ⟨c', hc', hic'⟩ := hcell l c hc hic
      rw [List.getElem?_set_self hl₀] at hc'; cases hc'
      exact (hv.not_cell hic').elim
  | await =>
    obtain ⟨e', rfl, h₁⟩ := h.inv_await
    obtain ⟨W₁, μ₁, v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl .task μ₂ hst (F := .await) trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .await) a, closed_frame_inner (F := .await) b⟩)
    obtain ⟨e₂, rfl, he, -⟩ := (s₁.value_any .task hv' .top).inv_task
      (fun _ _ => ((her _ _ r₁.steps).1 : (Tm.await v').EtaOk)) (fun _ _ => hv'.notPend)
    exact HAns.one r₁ (fun _ => .await) he hst
  | lazy =>
    obtain ⟨e', rfl, h₁⟩ := h.inv_lazy
    refine ⟨W, μ₂, _, _, _, _, RJ.refl _ _, HSeqP.one (fun _ => .lazy), World.le_addL _ _ _ .sym,
      .loc (k := .sym) (.inr ⟨rfl, rfl, rfl⟩), hst.alloc (.lazy (h₁.mono (World.le_addL _ _ _ _))),
      fun n hn => getElem?_append_old (hst.j₁ n hn).1⟩
  | forcePending hc =>
    obtain ⟨e', rfl, h₁⟩ := h.inv_force
    exact force_sim (Λ := Λ) (.forcePending hc) h₁ hst hglob (fun hB => closed_frame_inner (F := .force) (hcl hB).2)
      (fun _ _ _ _ ha => (her _ _ ha).1)
  | forceDone hc =>
    obtain ⟨e', rfl, h₁⟩ := h.inv_force
    exact force_sim (Λ := Λ) (.forceDone hc) h₁ hst hglob (fun hB => closed_frame_inner (F := .force) (hcl hB).2)
      (fun _ _ _ _ ha => (her _ _ ha).1)
  | forceRunning hc hnl hnd =>
    obtain ⟨e', rfl, h₁⟩ := h.inv_force
    exact force_sim (Λ := Λ) (.forceRunning hc hnl hnd) h₁ hst hglob (fun hB => closed_frame_inner (F := .force) (hcl hB).2)
      (fun _ _ _ _ ha => (her _ _ ha).1)
  | @settleVal v _ _ l hv =>
    obtain ⟨l', e', rfl, hl, h₁⟩ := h.inv_settle
    obtain ⟨W₁, μ₁, v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ₂ hst (F := .settle l') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .settle _) a, closed_frame_inner (F := .settle _) b⟩)
    have hst₁ := r₁.st _ hst
    have hl₁ := r₁.le.L _ _ _ hl
    exact ⟨W₁, μ₁, _, W₁, _, _, r₁, HSeqP.one (fun _ => .settleVal hv'), World.le.refl _, s₁,
      hst₁.settleSym hl₁ s₁,
      fun n hn => settleCell_other (fun e => hst.not_j₁ hl (e ▸ hn))⟩
  | @settleRaise v _ _ l hv =>
    obtain ⟨l', e', rfl, hl, h₁⟩ := h.inv_settle
    obtain ⟨W₁, μ₁, v', r₁, hv', s₁⟩ := rcu_frame h₁ rfl rfl hv μ₂ hst (F := .settle l') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .settle _) a, closed_frame_inner (F := .settle _) b⟩)
    have hst₁ := r₁.st _ hst
    have hl₁ := r₁.le.L _ _ _ hl
    exact ⟨W₁, μ₁, _, W₁, _, _, r₁, HSeqP.one (fun _ => .settleRaise hv'), World.le.refl _, .raise s₁,
      hst₁.settleSym hl₁ (.raise s₁),
      fun n hn => settleCell_other (fun e => hst.not_j₁ hl (e ▸ hn))⟩
  | @settleUnw _ _ l p ℓ a =>
    obtain ⟨l', e', rfl, hl, h₁⟩ := h.inv_settle
    obtain ⟨W₁, μ₁, ℓ', k, a', r₁, hlk, s₁⟩ := ucu_frame h₁ rfl rfl μ₂ hst (F := .settle l') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .settle _) a, closed_frame_inner (F := .settle _) b⟩)
    have hst₁ := r₁.st _ hst
    have hl₁ := r₁.le.L _ _ _ hl
    exact ⟨W₁, μ₁, _, W₁, _, _, r₁, HSeqP.one (fun _ => .settleUnw), World.le.refl _, .unw hlk s₁,
      hst₁.resetSym hl₁, fun n hn => resetCell_other (fun e => hst.not_j₁ hl (e ▸ hn))⟩
  | @tryRaise v _ _ A hv =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_try
    obtain ⟨W₁, μ₁, v', r₁, hv', s₁⟩ := rcu_frame h₁ rfl rfl hv μ₂ hst (F := .try_ al') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .try_ _) a, closed_frame_inner (F := .try_ _) b⟩)
    exact HAns.one r₁ (fun _ => .tryRaise hv') (.handle (s₁.value_any hv hv' .top) (h₂.mono r₁.le)) hst
  | handleYes hv hm =>
    obtain ⟨v', al', rfl, h₁, h₂⟩ := h.inv_handle
    obtain ⟨b', r', rfl, hb, hr⟩ := h₂.inv_acons
    have her₀ := her _ _ .refl
    have hv' := her₀.handle_value
    obtain ⟨δ₂, hm', hδ⟩ := h₁.matchP_sub hv hv' (fun _ _ => hel.1.1) (fun _ _ => her₀.1.1)
      (fun _ _ => hel.handle hv) (fun _ _ => her₀.handle hv') hm
      (hmvl [] _ _ _ _ _ OkE.nil hv hm (.inr (.inr (.inl rfl))))
      (fun δ₂ hm₂ => hmvr [] v' _ b' r' δ₂ OkE.nil hv' hm₂ (.inr (.inr (.inl rfl))))
    rcases hb with hb | ⟨hd | hd, -⟩
    · exact HAns.one (.refl _ _) (fun _ => .handleYes hv' hm') (hb.subst _ _ hδ) hst
    · exact (hzl (hd.subst _)).elim
    · exact (hzr _ (fun _ => .handleYes hv' hm') (hd.subst _)).elim
  | handleNo hv hm =>
    obtain ⟨v', al', rfl, h₁, h₂⟩ := h.inv_handle
    obtain ⟨b', r', rfl, hb, hr⟩ := h₂.inv_acons
    have her₀ := her _ _ .refl
    have hv' := her₀.handle_value
    exact HAns.one (.refl _ _) (fun _ => .handleNo hv' ((h₁.matchP (fun _ _ => hel.1.1)
      (fun _ _ => her₀.1.1) (fun _ _ => hel.handle hv) (fun _ _ => her₀.handle hv')
        (fun _ _ => hv) (fun _ _ => hv')).none_left hm))
      (.handle h₁ hr) hst
  | hguardYes hv hm =>
    obtain ⟨v', al', rfl, h₁, h₂⟩ := h.inv_handle
    obtain ⟨g', b', r', rfl, hg, hb, hr⟩ := h₂.inv_aguard
    have her₀ := her _ _ .refl
    have hv' := her₀.handle_value
    obtain ⟨δ₂, hm', hδ⟩ := h₁.matchP_sub hv hv' (fun _ _ => hel.1.1) (fun _ _ => her₀.1.1)
      (fun _ _ => hel.hguard hv) (fun _ _ => her₀.hguard hv') hm
      (hmvl [] _ _ _ _ _ OkE.nil hv hm (.inr (.inr (.inr ⟨_, rfl⟩))))
      (fun δ₂ hm₂ => hmvr [] v' _ b' r' δ₂ OkE.nil hv' hm₂ (.inr (.inr (.inr ⟨g', rfl⟩))))
    exact HAns.one (.refl _ _) (fun _ => .hguardYes hv' hm') (.match_ (hg.subst _ _ hδ)
      (.acons (hb.subst _ _ hδ) (.acons (.handle h₁ hr) .anil))) hst
  | hguardNo hv hm =>
    obtain ⟨v', al', rfl, h₁, h₂⟩ := h.inv_handle
    obtain ⟨g', b', r', rfl, hg, hb, hr⟩ := h₂.inv_aguard
    have her₀ := her _ _ .refl
    have hv' := her₀.handle_value
    exact HAns.one (.refl _ _) (fun _ => .hguardNo hv' ((h₁.matchP (fun _ _ => hel.1.1)
      (fun _ _ => her₀.1.1) (fun _ _ => hel.hguard hv) (fun _ _ => her₀.hguard hv')
        (fun _ _ => hv) (fun _ _ => hv')).none_left hm))
      (.handle h₁ hr) hst
  | handleNil hv =>
    obtain ⟨v', al', rfl, h₁, h₂⟩ := h.inv_handle
    rw [h₂.inv_anil]
    exact HAns.one (.refl _ _) (fun _ => .handleNil (her _ _ .refl).handle_value) (.raise h₁.lower) hst
  | useLease hv hf =>
    obtain ⟨f₁, f', rfl, h₁, h₂⟩ := h.inv_app (RHead.useLease (Λ := []) (μ := []) hv hf).not_value
    obtain ⟨hvf₁, hf'⟩ := hav.vals
    obtain ⟨k₀, c', v', rfl, hk₀, h₃, h₄, hval⟩ := h₁.inv_appV (fun _ _ => hvf₁.notPend)
    have hca := app_value_parts (hval hvf₁)
    obtain ⟨m, rfl, -⟩ := h₃.inv_const (fun _ _ => hca.1.notPend)
    obtain rfl := etaN_const_app (hval hvf₁)
    exact HAns.one (RJ.unEta (W := W) (μ := μ₂) (g := .app (.const .useLease) v') hf' hk₀)
      (fun _ => .useLease hca.2 hf')
      (.scope (.app (by decide) (h₂.lower.rename _) (.app (by decide) .const
        (.rcons (by decide) (.var (by decide)) (.rcons (by decide) (h₄.lower.rename _) .rnil))))) hst
  | leaseGet => simp [Tm.Reg] at hreg
  | scopeRun hf =>
    obtain ⟨c', f', rfl, h₁, h₂⟩ := h.inv_app (RHead.scopeRun (Λ := []) (μ := []) hf).not_value
    obtain ⟨hvc, hf'⟩ := hav.vals
    obtain ⟨k, rfl, hk⟩ := h₁.inv_const (fun _ _ => hvc.notPend)
    exact HAns.one (RJ.unEta (g := .const .scopeRun) hf' hk) (fun _ => .scopeRun hf')
      (.scope (.app (by decide) (h₂.lower.rename _) (.var (by decide)))) hst
  | hctlRaise hEi hk hw =>
    obtain ⟨ℓ', kd, κ', al', r', a', k', rfl, hl, hkap, hal, hr, h₁, hc⟩ := h.inv_hctl
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁, w', r₁, hw', s₁⟩ :=
      rcu_frame h₁ rfl rfl hw μ₂ hst (F := .hctlA _ ℓ' κ' _ _ al' r' (plug Ei₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) a, closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hctlRaise hEi₂ rfl hw') (.hwith (r₁.le.L _ _ _ hl) (hal.mono r₁.le)
      (hr.mono r₁.le) ((hfr.mono r₁.le).plugs (.unw (r₁.le.L _ _ _ hl) (.raise s₁)))) hst
  | hctlUnw hEi hk =>
    obtain ⟨ℓ', kd, κ', al', r', a', k', rfl, hl, hkap, hal, hr, h₁, hc⟩ := h.inv_hctl
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁, ℓ₂, kd₂, a₂, r₁, hl₂, s₁⟩ :=
      ucu_frame h₁ rfl rfl μ₂ hst (F := .hctlA _ ℓ' κ' _ _ al' r' (plug Ei₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) a, closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hctlUnw hEi₂ rfl) (.hwith (r₁.le.L _ _ _ hl) (hal.mono r₁.le)
      (hr.mono r₁.le) ((hfr.mono r₁.le).plugs (.unw (r₁.le.L _ _ _ hl) (.unw hl₂ s₁)))) hst
  | hresRaise hA ha hw =>
    obtain ⟨ℓ', kd, a', b', rfl, hl, hc, h₁⟩ := h.inv_hres
    subst ha
    obtain ⟨A₂, rfl, hfr, hA₂⟩ := hc.plug_hole hA
    obtain ⟨W₁, μ₁, w', r₁, hw', s₁⟩ :=
      rcu_frame h₁ rfl rfl hw μ₂ hst (F := .hresB _ ℓ' (plug A₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hresB _ _ _) a, closed_frame_inner (F := .hresB _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hresRaise hA₂ rfl hw') (.hdone ((hfr.mono r₁.le).plugs (.raise s₁))) hst
  | hresUnw hA ha =>
    obtain ⟨ℓ', kd, a', b', rfl, hl, hc, h₁⟩ := h.inv_hres
    subst ha
    obtain ⟨A₂, rfl, hfr, hA₂⟩ := hc.plug_hole hA
    obtain ⟨W₁, μ₁, ℓ₂, kd₂, b₂, r₁, hl₂, s₁⟩ :=
      ucu_frame h₁ rfl rfl μ₂ hst (F := .hresB _ ℓ' (plug A₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hresB _ _ _) a, closed_frame_inner (F := .hresB _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hresUnw hA₂ rfl) (.hdone ((hfr.mono r₁.le).plugs (.unw hl₂ s₁))) hst
  | hkarmRaise hEi hk hw =>
    obtain ⟨ℓ', kd, al', a', k', rfl, hl, hal, h₁, hc⟩ := h.inv_hkarm
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁, w', r₁, hw', s₁⟩ :=
      rcu_frame h₁ rfl rfl hw μ₂ hst (F := .hkarmA _ ℓ' _ al' (plug Ei₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hkarmA _ _ _ _ _) a, closed_frame_inner (F := .hkarmA _ _ _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hkarmRaise hEi₂ rfl hw') (.hkeep (r₁.le.L _ _ _ hl) (hal.mono r₁.le)
      ((hfr.mono r₁.le).plugs (.unw (r₁.le.L _ _ _ hl) (.raise s₁)))) hst
  | hkarmUnw hEi hk =>
    obtain ⟨ℓ', kd, al', a', k', rfl, hl, hal, h₁, hc⟩ := h.inv_hkarm
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁, ℓ₂, kd₂, a₂, r₁, hl₂, s₁⟩ :=
      ucu_frame h₁ rfl rfl μ₂ hst (F := .hkarmA _ ℓ' _ al' (plug Ei₂ (.hole _))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hkarmA _ _ _ _ _) a, closed_frame_inner (F := .hkarmA _ _ _ _ _) b⟩)
    exact HAns.one r₁ (fun _ => .hkarmUnw hEi₂ rfl) (.hkeep (r₁.le.L _ _ _ hl) (hal.mono r₁.le)
      ((hfr.mono r₁.le).plugs (.unw hl₂ s₁))) hst
  | hwithCatch =>
    obtain ⟨ℓ', kd, al', r', e', rfl, hl, hal, hr, h₁⟩ := h.inv_hwith
    obtain ⟨W₁, μ₁, ℓ₂, kd₂, a₂, r₁, hl₂, s₁⟩ :=
      ucu_frame h₁ rfl rfl μ₂ hst (F := .hwith _ ℓ' _ al' r') trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hwith _ _ _ _ _) a, closed_frame_inner (F := .hwith _ _ _ _ _) b⟩)
    have he : ℓ₂ = ℓ' := ((r₁.st _ hst).bij _ _ _ _ _ _ hl₂ (r₁.le.L _ _ _ hl)).1 rfl
    subst he
    exact HAns.one r₁ (fun _ => .hwithCatch) s₁ hst
  | scope | open_ | op | finRun | close | hdl => exact (hreg trivial).elim

end Flick.Equiv
