import Formal.Equiv.InvFn

/-!
# Contextual equivalence: a pure head step

A pure head step of the left side is matched by the same step of the right side, once it has
caught up the values the step reads (`phead_sim`).
-/

namespace Flick.Equiv

open Flick.Elab (All2 ORel)

variable {W : World}

/-- The right side reaches a value in a frame. -/
theorem vcu_frame {x : Pos} {a b : Tm} (h : Sim W x a b) (hx : x = .any) (ha : Value a)
    {μ₁ : List Tm} (μ : List Tm) (hst : StR W μ₁ μ) {F : Frame} (hF : F.ok)
    (hcl : W.B → a.Closed ∧ b.Closed) :
    ∃ W' μ' b', RJ W μ (F.plug b) W' μ' (F.plug b') ∧ Value b' ∧ Sim W' .any a b' := by
  obtain ⟨W', μ', b', r, v, s⟩ := h.vcu hx ha W μ (World.le.refl _) hst hcl
  exact ⟨W', μ', b', r.frame hF, v, s⟩

/-- **A pure head step** of related terms. Neither side takes a dead arm (`Sim.aconsD`): what
the step gives has no lazy cell where a pattern reads (`hzl`, `hzr`). -/
theorem AppV.vals {f a f' a' : Tm} (h : AppV (.app f a) (.app f' a')) : Value f' ∧ Value a' := by
  obtain ⟨_, _, he, h₁, h₂⟩ := h f a rfl
  cases he; exact ⟨h₁, h₂⟩

/-- The constant at the head of an application a value is: no expansion of it. -/
theorem etaN_const_app {k : Nat} {c : Const} {a : Tm} (h : Value (.app (etaN k (.const c)) a)) :
    k = 0 := by
  cases k with
  | zero => rfl
  | succ k => cases h with | ctorApp _ h _ => simp [etaN, Tm.head] at h

/-- **A pure head step** of related terms: the right side takes the same step once it has caught
up the values the step reads, and reduced the expansions of eta it applies; when the left side
applies an expansion of eta the right side does not have, the right side waits. Neither side takes
a dead arm (`Sim.aconsD`): what the step gives has no lazy cell where a pattern reads (`hzl`,
`hzr`). -/
theorem phead_sim {r r' r₂ : Tm} (hh : PHead r r') (h : Sim W .top r r₂) (hav : AppV r r₂)
    {μ₁ : List Tm} (μ : List Tm) (hst : StR W μ₁ μ)
    (hcl : W.B → r.Closed ∧ r₂.Closed)
    (hmvl : r.MatchVals) (hmvr : ∀ μ' a, AStar W.R μ r₂ μ' a → a.MatchVals)
    (hel : r.EtaInv) (her : ∀ μ' a, AStar W.R μ r₂ μ' a → a.EtaInv)
    (hzl : ¬ r'.LzTop .any)
    (hzr : ∀ μ' a r₂', AStar W.R μ r₂ μ' a → PHead a r₂' → ¬ r₂'.LzTop .any)
    (hrun : ∀ e l w v, r = .proj e l → e.field l = some w → ¬ Value w → Gives W.R w v →
      Value r₂ → Sim W .any v r₂ → False) :
    ∃ W' μ' a₂ r₂', RJ W μ r₂ W' μ' a₂ ∧ (PHead a₂ r₂' ∨ (W.B ∧ r₂' = a₂)) ∧
      Sim W' .any r' r₂' := by
  cases hh with
  | @beta v b hv =>
    rcases h.inv_beta (PHead.beta hv).not_value with ⟨f', v', rfl, h₁, h₂⟩ | ⟨hB, -, -, hs⟩
    case inr =>
      -- a redex reduced on the left only: the right side waits
      exact ⟨W, μ, r₂, r₂, RJ.refl _ _, .inr ⟨hB, rfl⟩, hs⟩
    obtain ⟨hvf', hv'⟩ := hav.vals
    obtain ⟨k, g, rfl, hk, hcase⟩ := h₁.inv_lam (fun _ _ => hvf'.notPend)
    have rj := RJ.unEta (W := W) (μ := μ) (g := g) hv' hk
    rcases hcase with ⟨b', rfl, hb, hn⟩ | ⟨hB, hE, f₀, rfl, hf₀, hg, hs, hgn⟩ |
      ⟨hB, hE, b₀, a₀, c', rfl, ha₀, rfl, hs, hn⟩ | ⟨hB, hE, b₀, a₀, rfl, ha₀, hs, hb₀, hn₀⟩
    · exact ⟨W, μ, _, _, rj, .inl (.beta hv'),
        hb.subst _ _ (SubR.inst (.cons (h₂.sub hv hv') .nil))⟩
    · rw [eta_beta]
      exact ⟨W, μ, _, _, rj, .inr ⟨hB, rfl⟩, .app (by decide) hs h₂.lower⟩
    · -- the left expands a redex: it reduces its own redex later, the right side waits
      rw [eta_beta]
      exact ⟨W, μ, _, _, rj, .inr ⟨hB, rfl⟩,
        .app (by decide) (.betaA hB hE ha₀ .lam (.lam hs hn) .lam) h₂.lower⟩
    · -- the right expands a redex: it steps into it and reduces it, then applies its λ
      have rj₁ := rj.trans (RJ.pureE (W := W) (μ := μ) (.beta hv') hB hE closed_beta)
      rw [eta_beta] at rj₁
      have hcl₁ := rj₁.cl (hcl hB).2
      have ha₀' : Value a₀ :=
        vov_value ha₀ (fun j h => by subst h; exact hcl₁ j (.inl (.inr rfl)))
      have rj₂ := rj₁.trans ((RJ.pureE (W := W) (μ := μ) (.beta ha₀') hB hE closed_beta).frame
        (F := .appL v') trivial)
      exact ⟨W, μ, _, _, rj₂, .inl (.beta hv'),
        hs.subst _ _ (SubR.inst (.cons (h₂.sub hv hv') .nil))⟩
  | @fix v f hv =>
    obtain ⟨f', v', rfl, h₁, h₂⟩ := h.inv_app (PHead.fix hv).not_value
    obtain ⟨hvf', hv'⟩ := hav.vals
    obtain ⟨k, g, rfl, hk, hcase⟩ := h₁.inv_fix (fun _ _ => hvf'.notPend)
    have rj := RJ.unEta (W := W) (μ := μ) (g := g) hv' hk
    rcases hcase with ⟨f₂, rfl, hf, hn⟩ |
      ⟨l', e, e', b, b', hB, rfl, rfl, hhr, hce, hpe, he, hb, hnb⟩ |
      ⟨l, e, e', b, b', hB, rfl, rfl, hhl, hce', hpe', he, hb, hne', hnb⟩
    · exact ⟨W, μ, _, _, rj, .inl (.fix hv'), hf.subst _ _ (SubR.inst
        (.cons (h₂.sub hv hv') (.cons (Sim.sub (Sim.fix (x := .any) hf hn) .fix .fix) .nil)))⟩
    · have hsub := SubR.inst (.cons (h₂.sub hv hv')
        (.cons (Sim.sub (.o4Fix1 (x := .any) hB hhr rfl rfl hce hpe he hb hnb) .fix .fix) .nil))
      refine ⟨W, μ, _, _, rj, .inl (.fix hv'), ?_⟩
      simp only [Tm.subst, subst_shift2]
      exact .o4Alloc1 hB hhr (subst_loc_inst2 _ _ _ _) hce hpe he (hb.subst _ _ (hsub.lift 1))
        (Tm.NoIns.subst hnb (hsub.lift 1).noIns)
    · have hsub := SubR.inst (.cons (h₂.sub hv hv')
        (.cons (Sim.sub (.o4Fix2 (x := .any) hB hhl rfl rfl hce' hpe' he hb hne' hnb) .fix .fix) .nil))
      refine ⟨W, μ, _, _, rj, .inl (.fix hv'), ?_⟩
      simp only [Tm.subst, subst_shift2]
      exact .o4AllocR hB hhl (subst_loc_inst2 _ _ _ _) hce' hpe' he (hb.subst _ _ (hsub.lift 1))
  | @let_ v b hv =>
    obtain ⟨e', b', rfl, h₁, h₂⟩ := h.inv_let
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .let_ b') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .let_ _) a, closed_frame_inner (F := .let_ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.let_ hv'),
      (h₂.mono r₁.le).subst _ _ (SubR.inst (.cons (s₁.sub hv hv') .nil))⟩
  | @letrec f b =>
    obtain ⟨f', b', rfl, h₁, hn, h₂⟩ := h.inv_letrec
    exact ⟨W, μ, _, _, RJ.refl _ _, .inl .letrec,
      h₂.subst _ _ (SubR.inst (.cons (Sim.sub (Sim.fix (x := .any) h₁ hn) .fix .fix) .nil))⟩
  | @proj v l w hv hf =>
    rcases h.inv_proj with ⟨e', rfl, h₁⟩ | ⟨hB, -, w₀, v₀, hw₀, hg, hv₂, hs⟩
    case inr =>
      -- a method of a dictionary projected on the left only: the right side waits; a field
      -- that is no value runs in the thread (`Run`), so it is not answered here
      rw [hf] at hw₀; cases hw₀
      rcases hg with ⟨rfl, -⟩ | hg'
      · exact ⟨W, μ, r₂, r₂, RJ.refl _ _, .inr ⟨hB, rfl⟩, hs⟩
      · exact (hrun v l _ v₀ rfl hf hg'.2.2.1 (.inr hg') hv₂ hs).elim
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .proj l) trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .proj _) a, closed_frame_inner (F := .proj _) b⟩)
    obtain ⟨w', hw', hw⟩ := ((s₁.value_any hv hv' .top).field rfl (fun _ _ => hel.1)
      (fun _ _ => (her _ _ r₁.steps).1) (fun _ _ => .inl hv) (fun _ _ => .inl hv') l).some_left hf
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.proj hv' hw'), hw.lower⟩
  | @update v w l v₁ hv hw hs =>
    obtain ⟨e', a', rfl, h₁, h₂⟩ := h.inv_update
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .updL l a') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .updL _ _) a, closed_frame_inner (F := .updL _ _) b⟩)
    obtain ⟨W₂, μ₂, w', r₂, hw', s₂⟩ :=
      vcu_frame (h₂.mono r₁.le) rfl hw μ₁' (r₁.st _ hst) (F := .updR v' l) hv'
        (fun hB => let ⟨a, b⟩ := hcl (r₁.le.B.2 hB);
          ⟨closed_frame_inner (F := .updR _ _) a, closed_frame_inner (F := .updR _ _) b⟩)
    obtain ⟨v₂, hs', hvv⟩ := (Sim.setField ((s₁.mono r₂.le).value_any hv hv' .top)
      (s₂.value_any hw hw' .top) (fun _ _ => hel.1.1) (fun _ _ => (her _ _ (r₁.trans r₂).steps).1.1)
      (fun _ _ => hv) (fun _ _ => hv') l).some_left hs
    exact ⟨W₂, μ₂, _, _, r₁.trans r₂, .inl (.update hv' hw' hs'), hvv.lower⟩
  | @matchYes v p δ b rest hv hm =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_match
    obtain ⟨b', r', rfl, hb, hr⟩ := h₂.inv_acons
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .match_ (.acons p b' r')) trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .match_ _) a, closed_frame_inner (F := .match_ _) b⟩)
    have her₁ := her _ _ r₁.steps
    obtain ⟨δ₂, hm', hδ⟩ := (s₁.value_any hv hv' .top).matchP_sub hv hv' (fun _ _ => hel.1.1) (fun _ _ => her₁.1.1)
      (fun _ _ => hel.match_ hv) (fun _ _ => her₁.match_ hv') hm
      (hmvl [] v p b rest δ OkE.nil hv hm (.inl rfl))
      (fun δ₂ hm₂ => hmvr _ _ r₁.steps [] v' p b' r' δ₂ OkE.nil hv' hm₂ (.inl rfl))
    rcases hb with hb | ⟨hd | hd, -⟩
    · exact ⟨W₁, μ₁', _, _, r₁, .inl (.matchYes hv' hm'), (hb.mono r₁.le).subst _ _ hδ⟩
    · exact (hzl (hd.subst _)).elim
    · exact (hzr _ _ _ r₁.steps (.matchYes hv' hm') (hd.subst _)).elim
  | @matchNo v p b rest hv hm =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_match
    obtain ⟨b', r', rfl, hb, hr⟩ := h₂.inv_acons
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .match_ (.acons p b' r')) trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .match_ _) a, closed_frame_inner (F := .match_ _) b⟩)
    have her₁ := her _ _ r₁.steps
    have hm' := ((s₁.value_any hv hv' .top).matchP (p := p) (fun _ _ => hel.1.1) (fun _ _ => her₁.1.1)
      (fun _ _ => hel.match_ hv) (fun _ _ => her₁.match_ hv')
      (fun _ _ => hv) (fun _ _ => hv')).none_left hm
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.matchNo hv' hm'), .match_ s₁ (hr.mono r₁.le)⟩
  | @guardYes v p δ g b rest hv hm =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_match
    obtain ⟨g', b', r', rfl, hg, hb, hr⟩ := h₂.inv_aguard
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ :=
      vcu_frame h₁ rfl hv μ hst (F := .match_ (.aguard p g' b' r')) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .match_ _) a, closed_frame_inner (F := .match_ _) b⟩)
    have her₁ := her _ _ r₁.steps
    obtain ⟨δ₂, hm', hδ⟩ := (s₁.value_any hv hv' .top).matchP_sub hv hv' (fun _ _ => hel.1.1) (fun _ _ => her₁.1.1)
      (fun _ _ => hel.guard hv) (fun _ _ => her₁.guard hv') hm
      (hmvl [] v p b rest δ OkE.nil hv hm (.inr (.inl ⟨g, rfl⟩)))
      (fun δ₂ hm₂ => hmvr _ _ r₁.steps [] v' p b' r' δ₂ OkE.nil hv' hm₂ (.inr (.inl ⟨g', rfl⟩)))
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.guardYes hv' hm'), .match_ ((hg.mono r₁.le).subst _ _ hδ)
      (.acons ((hb.mono r₁.le).subst _ _ hδ) (.acons (.match_ s₁ (hr.mono r₁.le)) .anil))⟩
  | @guardNo v p g b rest hv hm =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_match
    obtain ⟨g', b', r', rfl, hg, hb, hr⟩ := h₂.inv_aguard
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ :=
      vcu_frame h₁ rfl hv μ hst (F := .match_ (.aguard p g' b' r')) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .match_ _) a, closed_frame_inner (F := .match_ _) b⟩)
    have her₁ := her _ _ r₁.steps
    have hm' := ((s₁.value_any hv hv' .top).matchP (p := p) (fun _ _ => hel.1.1) (fun _ _ => her₁.1.1)
      (fun _ _ => hel.guard hv) (fun _ _ => her₁.guard hv')
      (fun _ _ => hv) (fun _ _ => hv')).none_left hm
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.guardNo hv' hm'), .match_ s₁ (hr.mono r₁.le)⟩
  | @tryVal v A hv =>
    obtain ⟨e', al', rfl, h₁, h₂⟩ := h.inv_try
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .try_ al') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .try_ _) a, closed_frame_inner (F := .try_ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.tryVal hv'), s₁⟩
  | @intEq a b =>
    obtain ⟨f', b', rfl, h₁, h₂⟩ := h.inv_app PHead.intEq.not_value
    obtain ⟨hvf, hvb⟩ := hav.vals
    obtain ⟨k, c', a', rfl, hk, h₃, h₄, hval⟩ := h₁.inv_appV (fun _ _ => hvf.notPend)
    have hca := app_value_parts (hval hvf)
    obtain ⟨m, rfl, -⟩ := h₃.inv_const (fun _ _ => hca.1.notPend)
    obtain rfl := etaN_const_app (hval hvf)
    have rj := RJ.unEta (W := W) (μ := μ) (g := .app (.const .intEq) a') hvb hk
    have hok := (her _ _ rj.steps).1
    obtain rfl := h₂.inv_lit (fun _ _ => hok.2) (fun _ _ => hvb.notPend)
    obtain rfl := h₄.inv_lit (fun _ _ => hok.1.2) (fun _ _ => hca.2.notPend)
    exact ⟨W, μ, _, _, rj, .inl .intEq, .lit⟩
  | @funcRef v hv =>
    obtain ⟨f', v', rfl, h₁, h₂⟩ := h.inv_app (PHead.funcRef hv).not_value
    obtain ⟨hvf', hv'⟩ := hav.vals
    obtain ⟨k, rfl, hk⟩ := h₁.inv_const (fun _ _ => hvf'.notPend)
    exact ⟨W, μ, _, _, RJ.unEta (g := .const .funcRefFun) hv' hk, .inl (.funcRef hv'), h₂.lower⟩
  | @hwithVal v p ℓ E rf al hv =>
    obtain ⟨ℓ', k, al', r', e', rfl, hl, hal, hr, h₁⟩ := h.inv_hwith
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .hwith p ℓ' E al' r') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hwith _ _ _ _ _) a, closed_frame_inner (F := .hwith _ _ _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hwithVal hv'), .app (by decide) (hr.mono r₁.le) s₁⟩
  | @hctlTail k p w ℓ κ E rf al Ei hEi hk hw =>
    obtain ⟨ℓ', kd, κ', al', r', a', k', rfl, hl, hkap, hal, hr, h₁, hc⟩ := h.inv_hctl
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁', w', r₁, hw', s₁⟩ :=
      vcu_frame h₁ rfl hw μ hst (F := .hctlA p ℓ' κ' true E al' r' (plug Ei₂ (.hole p))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) a, closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hctlTail hEi₂ rfl hw'),
      .hwith (r₁.le.L _ _ _ hl) (hal.mono r₁.le) (hr.mono r₁.le) ((hfr.mono r₁.le).plugs s₁)⟩
  | @hctlDisc k p w ℓ κ E rf al Ei hEi hk hw =>
    obtain ⟨ℓ', kd, κ', al', r', a', k', rfl, hl, hkap, hal, hr, h₁, hc⟩ := h.inv_hctl
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁', w', r₁, hw', s₁⟩ :=
      vcu_frame h₁ rfl hw μ hst (F := .hctlA p ℓ' κ' false E al' r' (plug Ei₂ (.hole p))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) a, closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hctlDisc hEi₂ rfl hw'),
      .hwith (r₁.le.L _ _ _ hl) (hal.mono r₁.le) (hr.mono r₁.le)
        ((hfr.mono r₁.le).plugs (.unw (r₁.le.L _ _ _ hl) s₁))⟩
  | @hresVal a p w ℓ A hA ha hw =>
    obtain ⟨ℓ', kd, a', b', rfl, hl, hc, h₁⟩ := h.inv_hres
    subst ha
    obtain ⟨A₂, rfl, hfr, hA₂⟩ := hc.plug_hole hA
    obtain ⟨W₁, μ₁', w', r₁, hw', s₁⟩ :=
      vcu_frame h₁ rfl hw μ hst (F := .hresB p ℓ' (plug A₂ (.hole p))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hresB _ _ _) a, closed_frame_inner (F := .hresB _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hresVal hA₂ rfl hw'), .hdone ((hfr.mono r₁.le).plugs s₁)⟩
  | @hdoneVal v p hv =>
    obtain ⟨a', rfl, h₁⟩ := h.inv_hdone
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .hdone p) trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hdone _) a, closed_frame_inner (F := .hdone _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hdoneVal hv'), s₁⟩
  | @hkeepVal v q ℓ E al hv =>
    obtain ⟨ℓ', k, al', e', rfl, hl, hal, h₁⟩ := h.inv_hkeep
    obtain ⟨W₁, μ₁', v', r₁, hv', s₁⟩ := vcu_frame h₁ rfl hv μ hst (F := .hkeep q ℓ' E al') trivial
      (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hkeep _ _ _ _) a, closed_frame_inner (F := .hkeep _ _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hkeepVal hv'), s₁⟩
  | @hkarmVal k q w ℓ E al Ei hEi hk hw =>
    obtain ⟨ℓ', kd, al', a', k', rfl, hl, hal, h₁, hc⟩ := h.inv_hkarm
    subst hk
    obtain ⟨Ei₂, rfl, hfr, hEi₂⟩ := hc.plug_hole hEi
    obtain ⟨W₁, μ₁', w', r₁, hw', s₁⟩ :=
      vcu_frame h₁ rfl hw μ hst (F := .hkarmA q ℓ' E al' (plug Ei₂ (.hole q))) trivial
        (fun hB => let ⟨a, b⟩ := hcl hB; ⟨closed_frame_inner (F := .hkarmA _ _ _ _ _) a, closed_frame_inner (F := .hkarmA _ _ _ _ _) b⟩)
    exact ⟨W₁, μ₁', _, _, r₁, .inl (.hkarmVal hEi₂ rfl hw'),
      .hkeep (r₁.le.L _ _ _ hl) (hal.mono r₁.le) ((hfr.mono r₁.le).plugs s₁)⟩

end Flick.Equiv
