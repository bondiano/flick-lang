import Formal.Equiv.DecBase

/-!
# Contextual equivalence: frame decomposition around the focus
-/

namespace Flick.Equiv

open Flick.Elab (All2 IsAlts)

variable {W : World}

/-- **A frame around the focus**: after the right side catches up, a related frame, the frame of
a left cell, a coupled `settle` + `let` pair of O2a, or a special pair holding the focus. -/
theorem Sim.dec_frame_sz {F : Frame} {x : Tm} (hF : F.ok) {E₀ : List Frame} {r : Tm}
    (hxr : x = plug E₀ r) (hrv : ¬ Value r) (hset : ∀ l a, r = .settle l a → Final a)
    (ih : ∀ (W' : World) {μ₁ : List Tm} (μ : List Tm) (y : Tm), Sim W' .any x y → StR W' μ₁ μ →
      (W'.B → x.Closed ∧ y.Closed) → Dec W' μ y E₀ r)
    (ih₂ : ∀ l E₀₀, E₀ = E₀₀ ++ [.settle l] →
      ∀ (W' : World) {μ₁ : List Tm} (μ : List Tm) (y : Tm),
        Sim W' .any (plug E₀₀ r) y → StR W' μ₁ μ →
        (W'.B → (plug E₀₀ r).Closed ∧ y.Closed) → Dec W' μ y E₀₀ r) :
    ∀ (n : Nat) {W : World} {x' : Pos} {s t : Tm}, t.sz ≤ n →
      Sim W x' s t → x' = .any → s = F.plug x →
      ∀ (W' : World) {μ₁ : List Tm} (μ : List Tm), W.le W' → StR W' μ₁ μ →
        (W'.B → s.Closed ∧ t.Closed) → Dec W' μ t (E₀ ++ [F]) r := by
  have act : ∀ {W' : World} {μ : List Tm} {s b : Tm}, s = F.plug x → Act W' s b →
      Dec W' μ b (E₀ ++ [F]) r := fun hs h => Dec.act (by rw [plug_snoc, ← hxr, hs]) h
  intro n
  induction n with
  | zero =>
    intro W x' s t hsz
    cases t <;> simp [Tm.sz] at hsz
  | succ n ih' =>
    intro W x' s t hsz h hx hs W' μ₁ μ hW hst hcl
    have hnB : ¬ W.B → ¬ W'.B := fun h h' => h (hW.B.2 h')
    cases h with
    | @app _ f f' a a' _ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      · have hcl₁ : W'.B → x.Closed ∧ f'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨closed_frame_inner (F := .appL _) hca, closed_frame_inner (F := .appL _) hcb⟩
        exact Dec.frame (F' := .appL a') (fun _ hW' => FrS.appL (h₂.mono (hW.trans hW'))) trivial
          (ih W' μ f' (h₁.mono hW) hst hcl₁)
      · have hcl₁ : W'.B → f.Closed ∧ f'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨fun i hi => hca i (.inl hi), fun i hi => hcb i (.inl hi)⟩
        obtain ⟨W₁, μ₁', f₁, r₁, v₁, s₁⟩ := h₁.vcu rfl hF W' μ hW hst hcl₁
        have hcl₂ : W₁.B → x.Closed ∧ a'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl (r₁.le.B.2 hB)
          ⟨fun i hi => hca i (.inr hi), fun i hi => hcb i (.inr hi)⟩
        exact Dec.pre (r₁.frame (F := .appL a') trivial)
          (Dec.frame (F' := .appR f₁) (fun _ hW' => FrS.appR (s₁.mono hW')) v₁
            (ih W₁ μ₁' a' (h₂.mono (hW.trans r₁.le)) (r₁.st _ hst) hcl₂))
    | @rcons _ l e e' a a' _ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      · have hcl₁ : W'.B → x.Closed ∧ e'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨closed_frame_inner (F := .rconsL _ _) hca, closed_frame_inner (F := .rconsL _ _) hcb⟩
        exact Dec.frame (F' := .rconsL l a') (fun _ hW' => FrS.rconsL (h₂.mono (hW.trans hW')))
          trivial (ih W' μ e' (h₁.mono hW) hst hcl₁)
      · have hcl₁ : W'.B → e.Closed ∧ e'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨fun i hi => hca i (.inl hi), fun i hi => hcb i (.inl hi)⟩
        obtain ⟨W₁, μ₁', e₁, r₁, v₁, s₁⟩ := h₁.vcu rfl hF W' μ hW hst hcl₁
        have hcl₂ : W₁.B → x.Closed ∧ a'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl (r₁.le.B.2 hB)
          ⟨fun i hi => hca i (.inr hi), fun i hi => hcb i (.inr hi)⟩
        exact Dec.pre (r₁.frame (F := .rconsL l a') trivial)
          (Dec.frame (F' := .rconsR l e₁) (fun _ hW' => FrS.rconsR (s₁.mono hW')) v₁
            (ih W₁ μ₁' a' (h₂.mono (hW.trans r₁.le)) (r₁.st _ hst) hcl₂))
    | @update _ e e' l a a' _ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      · have hcl₁ : W'.B → x.Closed ∧ e'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨closed_frame_inner (F := .updL _ _) hca, closed_frame_inner (F := .updL _ _) hcb⟩
        exact Dec.frame (F' := .updL l a') (fun _ hW' => FrS.updL (h₂.mono (hW.trans hW'))) trivial
          (ih W' μ e' (h₁.mono hW) hst hcl₁)
      · have hcl₁ : W'.B → e.Closed ∧ e'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl hB
          ⟨fun i hi => hca i (.inl hi), fun i hi => hcb i (.inl hi)⟩
        obtain ⟨W₁, μ₁', e₁, r₁, v₁, s₁⟩ := h₁.vcu rfl hF W' μ hW hst hcl₁
        have hcl₂ : W₁.B → x.Closed ∧ a'.Closed := fun hB =>
          let ⟨hca, hcb⟩ := hcl (r₁.le.B.2 hB)
          ⟨fun i hi => hca i (.inr hi), fun i hi => hcb i (.inr hi)⟩
        exact Dec.pre (r₁.frame (F := .updL l a') trivial)
          (Dec.frame (F' := .updR e₁ l) (fun _ hW' => FrS.updR (s₁.mono hW')) v₁
            (ih W₁ μ₁' a' (h₂.mono (hW.trans r₁.le)) (r₁.st _ hst) hcl₂))
    | @dropC e c c' b' hb hn h' =>
      subst hb
      simp only [Tm.sz, sz_rename] at hsz
      have rj := RJ.drop (W := W') μ e c'
      have hcl₁ : (W'.addJ₂ μ.length).B → s.Closed ∧ c'.Closed := fun hB =>
        let ⟨hca, hcb⟩ := hcl hB; ⟨hca, rj.cl hcb⟩
      exact Dec.pre rj (ih' (by omega) h' rfl hs _ _
        (hW.trans (World.le_addJ₂ _ _)) (rj.st _ hst) hcl₁)
    | @forceC e e' hn h' =>
      simp only [Tm.sz] at hsz
      have rj := RJ.start (W := W') μ e'
      exact Dec.pre rj
        (Dec.settle (.inr rfl) (ih' (by omega) h' rfl hs _ _
          (hW.trans (World.le_addJ₂ _ _)) (rj.st _ hst) hcl))
    | @jR _ n a a' _ hn h' =>
      subst hx
      simp only [Tm.sz] at hsz
      exact Dec.settle (hW.J₂ _ hn) (ih' (by omega) h' rfl hs W' μ hW hst hcl)
    | @o4AllocR l e e' s c c' hB hl hs hcl' hpe' he hc =>
      subst hs
      simp only [Tm.sz] at hsz
      have hB' : W'.B := hW.B.1 hB
      have rj := RJ.o4AllocR (W := W') μ (c' := c') hB' (hW.HL _ _ hl) hcl' (hW.R ▸ hpe') (he.mono hW)
      have hW₁ := hW.trans rj.le
      have hsub : SubR ((W'.addHR μ.length e').addH l μ.length) (inst [.loc l]) (inst [.loc μ.length]) := by
        intro i; cases i with
        | zero =>
          exact ⟨fun y _ => .hloc hB' (.inr ⟨rfl, rfl⟩), by simp [inst, Tm.NoIns, Tm.Has],
            .inr .loc, .inr .loc⟩
        | succ k =>
          exact ⟨fun _ hy => .var hy, by simp [inst, Tm.NoIns, Tm.Has],
            .inl ⟨k, rfl⟩, .inl ⟨k, rfl⟩⟩
      have hcl₁ : ((W'.addHR μ.length e').addH l μ.length).B →
          (c.subst (inst [.loc l])).Closed ∧ (c'.subst (inst [.loc μ.length])).Closed := fun hB'' =>
        let ⟨hca, hcb⟩ := hcl hB''; ⟨hca, rj.cl hcb⟩
      have hsz' : (c'.subst (inst [.loc μ.length])).sz ≤ n := by rw [sz_subst_loc]; omega
      exact Dec.pre rj
        (ih' hsz' ((hc.mono hW₁).subst _ _ hsub) rfl hs _ _
          (World.le.refl _) (rj.st _ hst) hcl₁)
    | jL _ hn h' =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.junkL (hW.J₁ _ hn) (ih W' μ _ (h'.mono hW) hst hcl)
    | dropA hb h' => exact act hs (.dropA hb (h'.mono hW))
    | dropB hn hb h' => exact act hs (.dropB (hW.J₁ _ hn) hb (h'.mono hW))
    | forceA h' => exact act hs (.forceA (h'.mono hW))
    | bornA hB hv hv' h' => exact act hs (.bornA (hW.B.1 hB) hv hv' (h'.mono hW))
    | bornB hB hv hv' h' => exact act hs (.bornB (hW.B.1 hB) hv hv' (h'.mono hW))
    | bornS hB hl hc hst' => exact act hs (.bornS (hW.B.1 hB) (hW.L _ _ _ hl) hc hst')
    | bornV hB hl hc hc' hn => exact act hs (.bornV (hW.B.1 hB) (hW.L _ _ _ hl) hc hc' hn)
    | dead hB hn => exact act hs (.dead (hW.B.1 hB) hn)
    | o4B hB hbr hf' hpe hpe' he hb hne hnb hE =>
      exact act hs (.o4B (hW.B.1 hB) hbr hf' (hW.R ▸ hpe) (hW.R ▸ hpe') (he.mono hW) (hb.mono hW) hne hnb
        (fun h => hE (hW.E.2 h)))
    | o4Alloc1 hB hr hs' hce hpe he hc hnc =>
      exact act hs (.o4Alloc1 (hW.B.1 hB) (hW.HR _ _ hr) hs' hce (hW.R ▸ hpe) (he.mono hW) (hc.mono hW) hnc)
    | o4Bind hB hc => exact act hs (.o4Bind (hW.B.1 hB) (hc.mono hW))
    | o4Settle hB hH hhl hce hct hpt =>
      exact act hs (.o4Settle (hW.B.1 hB) (hW.H _ _ hH) (hW.HL _ _ hhl) hce hct (hW.R ▸ hpt))
    | doneF hB hd hv' hc' hn => exact act hs (.doneF (hnB hB) (hW.D _ _ _ _ hd) hv' hc' hn)
    | doneR _ _ hv =>
      exact (not_value_plugs hrv (E₀ ++ [F]) (by rw [plug_snoc, ← hxr, ← hs]; exact hv)).elim
    | againF1 hB hc he hev hev' hσ hσn hσv hσv' =>
      exact act hs (.againF1 (hnB hB) hc (fun y hy => (he y hy).mono hW) hev hev'
        (fun i y hy => (hσ i y hy).mono hW) hσn hσv hσv')
    | againR1 hB hc he hev hev' hσ hσn hσv hσv' =>
      exact act hs (.againR1 (hnB hB) hc (fun y hy => (he y hy).mono hW) hev hev'
        (fun i y hy => (hσ i y hy).mono hW) hσn hσv hσv')
    | againF3 _ _ hv =>
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact (not_value_plugs hrv E₀ (hxr ▸ hv)).elim
    | againR3 _ _ hv =>
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact (not_value_plugs hrv E₀ (hxr ▸ hv)).elim
    | letRaise hB hv hv' hvv => exact act hs (.letRaise (hnB hB) hv hv' (hvv.mono hW))
    | letUnw hB hl ha => exact act hs (.letUnw (hnB hB) (hW.L _ _ _ hl) (ha.mono hW))
    | letTodo hB => exact act hs (.letTodo (hnB hB))
    | againF2 _ hB hl ht hc hσ hσn hσv hσv' =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      rcases snoc_or E₀ with rfl | ⟨E₀₀, G₀, rfl⟩
      · exact act rfl (.againF2 (hnB hB) (hW.L _ _ _ hl) (hset _ _ hxr.symm) (ht.mono hW) hc
          (fun i y hy => (hσ i y hy).mono hW) hσn hσv hσv')
      · rw [plug_snoc] at hxr
        cases G₀ <;> simp only [Frame.plug, reduceCtorEq, Tm.settle.injEq] at hxr
        obtain ⟨rfl, rfl⟩ := hxr
        simpa [List.append_assoc, Frame.plug] using Dec.pair (F := .let_ _) (F' := .let_ _)
          (fun W'' hW'' => FrL.againF (fun h' => hnB hB (hW''.B.2 h'))
            (hW''.L _ _ _ (hW.L _ _ _ hl)) hc
            (fun i y hy => (hσ i y hy).mono (hW.trans hW'')) hσn hσv hσv' .nil)
          trivial
          (ih₂ _ E₀₀ rfl W' μ _ (ht.mono hW) hst (fun hB' => (hnB hB hB').elim))
    | againR2 _ hB hl ht hc hσ hσn hσv hσv' =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      rcases snoc_or E₀ with rfl | ⟨E₀₀, G₀, rfl⟩
      · exact act rfl (.againR2 (hnB hB) (hW.L _ _ _ hl) (hset _ _ hxr.symm) (ht.mono hW) hc
          (fun i y hy => (hσ i y hy).mono hW) hσn hσv hσv')
      · rw [plug_snoc] at hxr
        cases G₀ <;> simp only [Frame.plug, reduceCtorEq, Tm.settle.injEq] at hxr
        obtain ⟨rfl, rfl⟩ := hxr
        simpa [List.append_assoc, Frame.plug] using Dec.pair (F := .let_ _) (F' := .let_ _)
          (fun W'' hW'' => FrL.againR (fun h' => hnB hB (hW''.B.2 h'))
            (hW''.L _ _ _ (hW.L _ _ _ hl)) hc
            (fun i y hy => (hσ i y hy).mono (hW.trans hW'')) hσn hσv hσv' .nil)
          trivial
          (ih₂ _ E₀₀ rfl W' μ _ (ht.mono hW) hst (fun hB' => (hnB hB hB').elim))
    | appK | appV | rconsK | rconsV | updK | updV => cases hx
    | let_ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .let_ _) (fun _ hW' => (FrS.let_ h₂).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .let_ _) a, closed_frame_inner (F := .let_ _) b⟩)
    | proj h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .proj _) (fun _ hW' => (FrS.proj).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .proj _) a, closed_frame_inner (F := .proj _) b⟩)
    | match_ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .match_ _) (fun _ hW' => (FrS.match_ h₂).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .match_ _) a, closed_frame_inner (F := .match_ _) b⟩)
    | await h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .await) (fun _ hW' => (FrS.await).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .await) a, closed_frame_inner (F := .await) b⟩)
    | force h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .force) (fun _ hW' => (FrS.force).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .force) a, closed_frame_inner (F := .force) b⟩)
    | raise h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .raise) (fun _ hW' => (FrS.raise).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .raise) a, closed_frame_inner (F := .raise) b⟩)
    | try_ h₁ h₂ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .try_ _) (fun _ hW' => (FrS.try_ h₂).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .try_ _) a, closed_frame_inner (F := .try_ _) b⟩)
    | inside h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .inside _) (fun _ hW' => (FrS.inside).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .inside _) a, closed_frame_inner (F := .inside _) b⟩)
    | hwith hl ha hr h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hwith _ _ _ _ _) (fun _ hW' => (FrS.hwith hl ha hr).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hwith _ _ _ _ _) a, closed_frame_inner (F := .hwith _ _ _ _ _) b⟩)
    | hkeep hl ha h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hkeep _ _ _ _) (fun _ hW' => (FrS.hkeep hl ha).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hkeep _ _ _ _) a, closed_frame_inner (F := .hkeep _ _ _ _) b⟩)
    | hkarm hl ha h₁ hc =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hkarmA _ _ _ _ _) (fun _ hW' => (FrS.hkarmA hl ha hc).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hkarmA _ _ _ _ _) a, closed_frame_inner (F := .hkarmA _ _ _ _ _) b⟩)
    | hctl hl hk ha hr h₁ hc =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hctlA _ _ _ _ _ _ _ _) (fun _ hW' => (FrS.hctlA hl hk ha hr hc).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) a, closed_frame_inner (F := .hctlA _ _ _ _ _ _ _ _) b⟩)
    | hres hl ha h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hresB _ _ _) (fun _ hW' => (FrS.hresB hl ha).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hresB _ _ _) a, closed_frame_inner (F := .hresB _ _ _) b⟩)
    | hdone h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .hdone _) (fun _ hW' => (FrS.hdone).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .hdone _) a, closed_frame_inner (F := .hdone _) b⟩)
    | settle hl h₁ =>
      subst hx
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact Dec.frame (F' := .settle _) (fun _ hW' => (FrS.settle hl).mono (hW.trans hW')) trivial
        (ih W' μ _ (h₁.mono hW) hst fun hB => let ⟨a, b⟩ := hcl hB;
          ⟨closed_frame_inner (F := .settle _) a, closed_frame_inner (F := .settle _) b⟩)
    | etaC _ _ _ hf =>
      subst hs
      exact (vov_false (fun hv => not_value_plugs hrv (E₀ ++ [F]) (by rw [plug_snoc, ← hxr]; exact hv))
        (fun j h => by cases F <;> simp [Frame.plug] at h) hf).elim
    | globC _ _ _ _ hv =>
      subst hs
      exact (not_value_plugs hrv (E₀ ++ [F]) (by rw [plug_snoc, ← hxr]; exact hv)).elim
    | betaC _ _ _ hv | projC _ _ _ _ hv =>
      subst hs
      exact (not_value_plugs hrv (E₀ ++ [F]) (by rw [plug_snoc, ← hxr]; exact hv)).elim
    | projA =>
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      exact (not_value_plugs hrv E₀ (hxr ▸ .drec)).elim
    | betaA hB _ ha' _ _ =>
      cases F <;> simp only [Frame.plug] at hs <;> cases hs
      · exact (not_value_plugs hrv E₀ (hxr ▸ .lam)).elim
      · rcases ha' with ⟨j, rfl⟩ | hv
        · exact ((hcl (hW.B.1 hB)).1 j (.inr rfl)).elim
        · exact (not_value_plugs hrv E₀ (hxr ▸ hv)).elim
    | _ =>
      cases F <;> simp only [Frame.plug] at hs <;> cases hs

theorem Sim.dec_frame {F : Frame} {x : Tm} (hF : F.ok) {E₀ : List Frame} {r : Tm}
    (hxr : x = plug E₀ r) (hrv : ¬ Value r) (hset : ∀ l a, r = .settle l a → Final a)
    (ih : ∀ (W' : World) {μ₁ : List Tm} (μ : List Tm) (y : Tm), Sim W' .any x y → StR W' μ₁ μ →
      (W'.B → x.Closed ∧ y.Closed) → Dec W' μ y E₀ r)
    (ih₂ : ∀ l E₀₀, E₀ = E₀₀ ++ [.settle l] →
      ∀ (W' : World) {μ₁ : List Tm} (μ : List Tm) (y : Tm),
        Sim W' .any (plug E₀₀ r) y → StR W' μ₁ μ →
        (W'.B → (plug E₀₀ r).Closed ∧ y.Closed) → Dec W' μ y E₀₀ r)
    {x' : Pos} {s t : Tm} (h : Sim W x' s t) (hx : x' = .any) (hs : s = F.plug x)
    (W' : World) {μ₁ : List Tm} (μ : List Tm) (hW : W.le W') (hst : StR W' μ₁ μ)
    (hcl : W'.B → s.Closed ∧ t.Closed) :
    Dec W' μ t (E₀ ++ [F]) r :=
  Sim.dec_frame_sz hF hxr hrv hset ih ih₂ t.sz (Nat.le_refl _) h hx hs W' μ hW hst hcl


end Flick.Equiv
