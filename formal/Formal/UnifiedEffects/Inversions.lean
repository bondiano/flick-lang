import Formal.UnifiedEffects.Lemmas

/-!
# Typing inversions, store helpers, context decomposition, and label soundness
-/

namespace Flick.UnifiedEffects

variable {G : USig}

/-! ## Term typing inversions -/

theorem inv_refMake {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.refMake e) t φ) :
    ∃ a, ULe (.ref a) t ∧ UTyp G Ψ Γ e a φ ∧ Row.Sub Row.alloc φ.svc := by
  generalize hx : UTm.refMake e = x at h
  induction h with
  | refMake he hs => cases hx; exact ⟨_, .refl, he, hs⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, hle', he, hs⟩ := ih hx
    exact ⟨a, .trans hle' hle, .sub he .refl hφ, Row.sub_trans hs hφ.1⟩
  | _ => cases hx

theorem inv_refGet {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.refGet e) t φ) :
    ∃ a, ULe a t ∧ UTyp G Ψ Γ e (.ref a) φ ∧ Row.Sub Row.state φ.svc := by
  generalize hx : UTm.refGet e = x at h
  induction h with
  | refGet he hs => cases hx; exact ⟨_, .refl, he, hs⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, hle', he, hs⟩ := ih hx
    exact ⟨a, .trans hle' hle, .sub he .refl hφ, Row.sub_trans hs hφ.1⟩
  | _ => cases hx

theorem inv_refSet {Ψ Γ r v t φ} (h : UTyp G Ψ Γ (.refSet r v) t φ) :
    ∃ a, ULe (.base .unit) t ∧ UTyp G Ψ Γ r (.ref a) φ ∧ UTyp G Ψ Γ v a φ ∧
      Row.Sub Row.state φ.svc := by
  generalize hx : UTm.refSet r v = x at h
  induction h with
  | refSet hr hv hs => cases hx; exact ⟨_, .refl, hr, hv, hs⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, hle', hr, hv, hs⟩ := ih hx
    exact ⟨a, .trans hle' hle, .sub hr .refl hφ, .sub hv .refl hφ, Row.sub_trans hs hφ.1⟩
  | _ => cases hx

theorem inv_lazy {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.lazy e) t φ) :
    ∃ r er a, ULe (.lazy r er a) t ∧ UTyp G Ψ Γ e a ⟨r, er⟩ ∧ Row.Sub Row.alloc φ.svc := by
  generalize hx : UTm.lazy e = x at h
  induction h with
  | lazy he hs => cases hx; exact ⟨_, _, _, .refl, he, hs⟩
  | sub _ hle hφ ih =>
    obtain ⟨r, er, a, hle', he, hs⟩ := ih hx
    exact ⟨r, er, a, .trans hle' hle, he, Row.sub_trans hs hφ.1⟩
  | _ => cases hx

theorem inv_force {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.force e) t φ) :
    ∃ r er a, ULe a t ∧ UTyp G Ψ Γ e (.lazy r er a) φ ∧
      Row.Sub Row.state φ.svc ∧ (Stage.rt r er).le φ := by
  generalize hx : UTm.force e = x at h
  induction h with
  | force he hs hle => cases hx; exact ⟨_, _, _, .refl, he, hs, hle⟩
  | sub _ hle hφ ih =>
    obtain ⟨r, er, a, hle', he, hs, hst⟩ := ih hx
    exact ⟨r, er, a, .trans hle' hle, .sub he .refl hφ,
      Row.sub_trans hs hφ.1, Stage.le_trans hst hφ⟩
  | _ => cases hx

theorem inv_settle {Ψ Γ n e t φ} (h : UTyp G Ψ Γ (.settle n e) t φ) :
    ∃ r er a, Ψ[n]? = some (.lazy r er a) ∧ ULe a t ∧ UTyp G Ψ Γ e a ⟨φ.svc, er⟩ ∧
      Row.Sub Row.state φ.svc ∧ Row.Sub er φ.err := by
  generalize hx : UTm.settle n e = x at h
  induction h with
  | settle hn he hs her => cases hx; exact ⟨_, _, _, hn, .refl, he, hs, her⟩
  | sub _ hle hφ ih =>
    obtain ⟨r, er, a, hn, hle', he, hs, her⟩ := ih hx
    exact ⟨r, er, a, hn, .trans hle' hle, .sub he .refl ⟨hφ.1, Row.sub_refl _⟩,
      Row.sub_trans hs hφ.1, Row.sub_trans her hφ.2⟩
  | _ => cases hx

theorem inv_hostOp {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.hostOp e) t φ) :
    ULe (.base .int) t ∧ UTyp G Ψ Γ e (.base .int) φ ∧ Row.Sub Row.io φ.svc := by
  generalize hx : UTm.hostOp e = x at h
  induction h with
  | hostOp he hio => cases hx; exact ⟨.refl, he, hio⟩
  | sub _ hle hφ ih =>
    obtain ⟨hle', he, hio⟩ := ih hx
    exact ⟨.trans hle' hle, .sub he .refl hφ, Row.sub_trans hio hφ.1⟩
  | _ => cases hx

theorem inv_raise {Ψ Γ E e t φ} (h : UTyp G Ψ Γ (.raise E e) t φ) :
    ∃ a, G.errPayload E = some a ∧ UTyp G Ψ Γ e a φ ∧ Row.Sub (Row.svc E) φ.err := by
  generalize hx : UTm.raise E e = x at h
  induction h with
  | raise hE he her => cases hx; exact ⟨_, hE, he, her⟩
  | sub _ _ hφ ih =>
    obtain ⟨a, hE, he, her⟩ := ih hx
    exact ⟨a, hE, .sub he .refl hφ, Row.sub_trans her hφ.2⟩
  | _ => cases hx

theorem inv_perform {Ψ Γ S e t φ} (h : UTyp G Ψ Γ (.perform S e) t φ) :
    ∃ a b, G.svcOp S = some (a, b) ∧ ULe b t ∧ UTyp G Ψ Γ e a φ ∧
      Row.Sub (Row.svc S) φ.svc := by
  generalize hx : UTm.perform S e = x at h
  induction h with
  | perform hS he hs => cases hx; exact ⟨_, _, hS, .refl, he, hs⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, b, hS, hle', he, hs⟩ := ih hx
    exact ⟨a, b, hS, .trans hle' hle, .sub he .refl hφ, Row.sub_trans hs hφ.1⟩
  | _ => cases hx

theorem inv_app {Ψ Γ f e t φ} (h : UTyp G Ψ Γ (.app f e) t φ) :
    ∃ a φf b, ULe b t ∧ UTyp G Ψ Γ f (.arrow a φf b) φ ∧ UTyp G Ψ Γ e a φ ∧ φf.le φ := by
  generalize hx : UTm.app f e = x at h
  induction h with
  | app hf he hle => cases hx; exact ⟨_, _, _, .refl, hf, he, hle⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, φf, b, hle', hf, he, hst⟩ := ih hx
    exact ⟨a, φf, b, .trans hle' hle, .sub hf .refl hφ, .sub he .refl hφ, Stage.le_trans hst hφ⟩
  | _ => cases hx

theorem inv_let {Ψ Γ e b t φ} (h : UTyp G Ψ Γ (.let_ e b) t φ) :
    ∃ a, UTyp G Ψ Γ e a φ ∧ UTyp G Ψ (.mono a :: Γ) b t φ := by
  generalize hx : UTm.let_ e b = x at h
  induction h with
  | let_ he hb => cases hx; exact ⟨_, he, hb⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, he, hb⟩ := ih hx
    exact ⟨a, .sub he .refl hφ, .sub hb hle hφ⟩
  | _ => cases hx

theorem inv_letGen {Ψ Γ e b t φ} (h : UTyp G Ψ Γ (.letGen e b) t φ) :
    ∃ s, (∀ σt σr, UTyp G Ψ Γ e (s.inst σt σr) Stage.pure) ∧ UTyp G Ψ (s :: Γ) b t φ := by
  generalize hx : UTm.letGen e b = x at h
  induction h with
  | letGen he hb => cases hx; exact ⟨_, he, hb⟩
  | sub _ hle hφ ih =>
    obtain ⟨s, he, hb⟩ := ih hx
    exact ⟨s, he, .sub hb hle hφ⟩
  | _ => cases hx

theorem inv_await {Ψ Γ e t φ} (h : UTyp G Ψ Γ (.await e) t φ) :
    ∃ r er a, ULe a t ∧ UTyp G Ψ Γ e (.eff r er a) φ ∧ (Stage.rt r er).le φ := by
  generalize hx : UTm.await e = x at h
  induction h with
  | await he hle => cases hx; exact ⟨_, _, _, .refl, he, hle⟩
  | sub _ hle hφ ih =>
    obtain ⟨r, er, a, hle', he, hst⟩ := ih hx
    exact ⟨r, er, a, .trans hle' hle, .sub he .refl hφ, Stage.le_trans hst hφ⟩
  | _ => cases hx

theorem inv_try {Ψ Γ E body handler t φ} (h : UTyp G Ψ Γ (.try_ E body handler) t φ) :
    ∃ a, G.errPayload E = some a ∧
      UTyp G Ψ Γ body t ⟨φ.svc, Row.union (Row.svc E) φ.err⟩ ∧
      UTyp G Ψ Γ handler (.arrow a φ t) φ := by
  generalize hx : UTm.try_ E body handler = x at h
  induction h with
  | try_ hE hb hh => cases hx; exact ⟨_, hE, hb, hh⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, hE, hb, hh⟩ := ih hx
    refine ⟨a, hE, .sub hb hle ⟨hφ.1, Row.union_mono (Row.sub_refl _) hφ.2⟩,
      .sub hh (.arrow .refl hφ hle) hφ⟩
  | _ => cases hx

theorem inv_provide {Ψ Γ S impl body t φ} (h : UTyp G Ψ Γ (.provide S impl body) t φ) :
    ∃ a b ri, G.svcOp S = some (a, b) ∧
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) φ ∧
      Row.Sub ri φ.svc ∧
      UTyp G Ψ Γ body t ⟨Row.union (Row.svc S) φ.svc, φ.err⟩ := by
  generalize hx : UTm.provide S impl body = x at h
  induction h with
  | provide hS hi hri hb => cases hx; exact ⟨_, _, _, hS, hi, hri, hb⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, b, ri, hS, hi, hri, hb⟩ := ih hx
    exact ⟨a, b, ri, hS, .sub hi .refl hφ, Row.sub_trans hri hφ.1,
      .sub hb hle ⟨Row.union_mono (Row.sub_refl _) hφ.1, hφ.2⟩⟩
  | _ => cases hx

theorem inv_layerSucceed {Ψ Γ S impl t φ} (h : UTyp G Ψ Γ (.layerSucceed S impl) t φ) :
    ∃ a b ri, G.svcOp S = some (a, b) ∧
      ULe (.layer ri Row.none (Row.svc S)) t ∧
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) φ ∧
      Row.Sub ri Row.io := by
  generalize hx : UTm.layerSucceed S impl = x at h
  induction h with
  | layerSucceed hS hi hio => cases hx; exact ⟨_, _, _, hS, .refl, hi, hio⟩
  | sub _ hle hφ ih =>
    obtain ⟨a, b, ri, hS, hle', hi, hio⟩ := ih hx
    exact ⟨a, b, ri, hS, .trans hle' hle, .sub hi .refl hφ, hio⟩
  | _ => cases hx

theorem inv_provideLayer {Ψ Γ layer body t φ} (h : UTyp G Ψ Γ (.provideLayer layer body) t φ) :
    ∃ S a b ri, G.svcOp S = some (a, b) ∧
      UTyp G Ψ Γ layer (.layer ri Row.none (Row.svc S)) φ ∧
      Row.Sub ri φ.svc ∧
      UTyp G Ψ Γ body t ⟨Row.union (Row.svc S) φ.svc, φ.err⟩ := by
  generalize hx : UTm.provideLayer layer body = x at h
  induction h with
  | provideLayer hS hl hri hb => cases hx; exact ⟨_, _, _, _, hS, hl, hri, hb⟩
  | sub _ hle hφ ih =>
    obtain ⟨S, a, b, ri, hS, hl, hri, hb⟩ := ih hx
    exact ⟨S, a, b, ri, hS, .sub hl .refl hφ, Row.sub_trans hri hφ.1,
      .sub hb hle ⟨Row.union_mono (Row.sub_refl _) hφ.1, hφ.2⟩⟩
  | _ => cases hx

/-! ## Store preservation helpers -/

theorem StoreOk.weaken_append {Ψ μ ct c} (hμ : StoreOk G Ψ μ)
    (hnew : CellOk G (Ψ ++ [ct]) ct c) :
    StoreOk G (Ψ ++ [ct]) (μ ++ [c]) := by
  refine ⟨by simp [hμ.1], fun n ct' c' h1 h2 => ?_⟩
  by_cases hlt : n < Ψ.length
  · have hlt' : n < μ.length := hμ.1 ▸ hlt
    rw [List.getElem?_append_left hlt] at h1
    rw [List.getElem?_append_left hlt'] at h2
    have old := hμ.2 n ct' c' h1 h2
    cases ct' <;> cases c'
    · exact ⟨old.1, old.2.weaken_store [ct]⟩
    · exact old.elim
    · exact old.elim
    · exact old.elim
    · exact old.elim
    · exact old.weaken_store [ct]
    · exact old.weaken_store [ct]
    · exact ⟨old.1, old.2.weaken_store [ct]⟩
  · have hge : Ψ.length ≤ n := Nat.le_of_not_lt hlt
    have hge' : μ.length ≤ n := hμ.1 ▸ hge
    rw [List.getElem?_append_right hge] at h1
    rw [List.getElem?_append_right hge'] at h2
    cases hsub : n - Ψ.length with
    | zero =>
      rw [hsub] at h1
      have hsub' : n - μ.length = 0 := by rw [← hμ.1]; exact hsub
      rw [hsub'] at h2
      cases h1; cases h2; exact hnew
    | succ k => rw [hsub] at h1; cases h1

theorem StoreOk.update_cell {Ψ μ n ct c'} (hμ : StoreOk G Ψ μ)
    (hn : Ψ[n]? = some ct) (hc : CellOk G Ψ ct c') :
    StoreOk G Ψ (μ.set n c') := by
  refine ⟨by simp [hμ.1], fun i ct' c h1 h2 => ?_⟩
  by_cases heq : i = n
  · subst heq
    have hct : ct' = ct := Option.some.inj (h1.symm.trans hn)
    subst hct
    have hlt : i < μ.length := hμ.1 ▸ (List.getElem?_eq_some_iff.mp hn).1
    rw [List.getElem?_set_self hlt] at h2
    have hcc : c = c' := Option.some.inj h2.symm
    subst hcc
    exact hc
  · rw [List.getElem?_set_ne (Ne.symm heq)] at h2
    exact hμ.2 i ct' c h1 h2

/-! ## Context decomposition and effect-label soundness -/

theorem frame_decompose {Ψ} {F : UFrame} {x t φ} (h : UTyp G Ψ [] (F.plug x) t φ) :
    ∃ t' φ',
      UTyp G Ψ [] x t' φ' ∧
      (∀ tg, tg.sealed = true → φ'.svc (.tag tg) → φ.svc (.tag tg)) ∧
      (∀ S, F.handles S = false → φ'.svc (.tag (.svc S)) → φ.svc (.tag (.svc S))) := by
  cases F with
  | appL e => obtain ⟨a, φf, b, _, hf, _, _⟩ := inv_app h; exact ⟨_, φ, hf, fun _ _ h => h, fun _ _ h => h⟩
  | appR f => obtain ⟨a, _, _, _, _, he, _⟩ := inv_app h; exact ⟨a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | let_ b => obtain ⟨a, he, _⟩ := inv_let h; exact ⟨a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | letGen b =>
    obtain ⟨s, he, _⟩ := inv_letGen h
    exact ⟨s.inst UTy.tvar Row.var, Stage.pure, he UTy.tvar Row.var,
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  | refMake => obtain ⟨a, _, he, _⟩ := inv_refMake h; exact ⟨a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | refGet => obtain ⟨a, _, he, _⟩ := inv_refGet h; exact ⟨.ref a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | refSetL v => obtain ⟨a, _, hr, _, _⟩ := inv_refSet h; exact ⟨.ref a, φ, hr, fun _ _ h => h, fun _ _ h => h⟩
  | refSetR r => obtain ⟨a, _, _, hv, _⟩ := inv_refSet h; exact ⟨a, φ, hv, fun _ _ h => h, fun _ _ h => h⟩
  | await => obtain ⟨r, er, a, _, he, _⟩ := inv_await h; exact ⟨.eff r er a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | force => obtain ⟨r, er, a, _, he, _, _⟩ := inv_force h; exact ⟨.lazy r er a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | settle n =>
    obtain ⟨_, er, a, _, _, he, _, _⟩ := inv_settle h
    exact ⟨a, ⟨φ.svc, er⟩, he, fun _ _ hx => hx, fun _ _ hx => hx⟩
  | raise E => obtain ⟨a, _, he, _⟩ := inv_raise h; exact ⟨a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | try_ E hnd =>
    obtain ⟨_, _, hb, _⟩ := inv_try h
    exact ⟨t, ⟨φ.svc, Row.union (Row.svc E) φ.err⟩, hb, fun _ _ h => h, fun _ _ h => h⟩
  | perform S => obtain ⟨a, _, _, _, he, _⟩ := inv_perform h; exact ⟨a, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | provideImpl S body =>
    obtain ⟨a, b, ri, _, hi, _, _⟩ := inv_provide h
    exact ⟨.arrow a ⟨ri, Row.none⟩ b, φ, hi, fun _ _ h => h, fun _ _ h => h⟩
  | provideBody S impl =>
    obtain ⟨_, _, _, _, _, _, hb⟩ := inv_provide h
    refine ⟨t, ⟨Row.union (Row.svc S) φ.svc, φ.err⟩, hb, ?_, ?_⟩
    · intro tg hseal hx
      rcases hx with hx | hx
      · cases hx; cases hseal
      · exact hx
    · intro S' hnh hx
      rcases hx with hx | hx
      · cases hx; simp [UFrame.handles] at hnh
      · exact hx
  | hostOp => obtain ⟨_, he, _⟩ := inv_hostOp h; exact ⟨.base .int, φ, he, fun _ _ h => h, fun _ _ h => h⟩
  | layerSucceed S =>
    obtain ⟨a, b, ri, _, _, hi, _⟩ := inv_layerSucceed h
    exact ⟨.arrow a ⟨ri, Row.none⟩ b, φ, hi, fun _ _ h => h, fun _ _ h => h⟩
  | provideLayer body =>
    obtain ⟨S, _, _, ri, _, hl, _, _⟩ := inv_provideLayer h
    exact ⟨.layer ri Row.none (Row.svc S), φ, hl, fun _ _ h => h, fun _ _ h => h⟩

theorem ctx_decompose {Ψ E x t φ} (h : UTyp G Ψ [] (plugE E x) t φ) :
    ∃ t' φ',
      UTyp G Ψ [] x t' φ' ∧
      (∀ tg, tg.sealed = true → φ'.svc (.tag tg) → φ.svc (.tag tg)) ∧
      (∀ S, (∀ F ∈ E, F.handles S = false) → φ'.svc (.tag (.svc S)) → φ.svc (.tag (.svc S))) := by
  induction E generalizing x with
  | nil => exact ⟨t, φ, h, fun _ _ hx => hx, fun _ _ hx => hx⟩
  | cons F E ih =>
    obtain ⟨t₁, φ₁, h₁, hs₁, hv₁⟩ := ih h
    obtain ⟨t₂, φ₂, h₂, hs₂, hv₂⟩ := frame_decompose h₁
    refine ⟨t₂, φ₂, h₂, fun tg hseal hx => hs₁ tg hseal (hs₂ tg hseal hx), ?_⟩
    intro S hnh hx
    exact hv₁ S (fun G' hG => hnh G' (List.mem_cons_of_mem F hG))
      (hv₂ S (hnh F List.mem_cons_self) hx)

/-- **Head effect-label soundness:** every non-pure step requires its explicit
effect tag in the stage's service row, and pure steps never modify the store. -/
theorem head_label_sound {roots Ψ l μ e μ' e' t φ}
    (h : UTyp G Ψ [] e t φ) (hs : UHead roots l μ e μ' e') :
    (l = .pure → μ' = μ) ∧
    (l = .alloc → φ.svc (.tag .alloc)) ∧
    (l = .state → φ.svc (.tag .state)) ∧
    (l = .io → φ.svc (.tag .io)) ∧
    (∀ S, l = .root S → φ.svc (.tag (.svc S))) := by
  cases hs with
  | refMakeV =>
    obtain ⟨_, _, _, ha⟩ := inv_refMake h
    exact ⟨fun hc => (nomatch hc), fun _ => ha _ rfl, fun hc => (nomatch hc),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | refGetV =>
    obtain ⟨_, _, _, hs⟩ := inv_refGet h
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun _ => hs _ (.inr rfl),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | refSetV =>
    obtain ⟨_, _, _, _, hs⟩ := inv_refSet h
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun _ => hs _ (.inr rfl),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | lazyV =>
    obtain ⟨_, _, _, _, _, ha⟩ := inv_lazy h
    exact ⟨fun hc => (nomatch hc), fun _ => ha _ rfl, fun hc => (nomatch hc),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | forcePending | forceDone =>
    obtain ⟨_, _, _, _, _, hs, _⟩ := inv_force h
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun _ => hs _ (.inr rfl),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | settleV | settleRaise =>
    obtain ⟨_, _, _, _, _, _, hs, _⟩ := inv_settle h
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun _ => hs _ (.inr rfl),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩
  | hostOpV =>
    obtain ⟨_, _, hio⟩ := inv_hostOp h
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun hc => (nomatch hc),
      fun _ => hio _ (.inr (.inr rfl)), fun _ hc => (nomatch hc)⟩
  | beta | letVal | letGenVal | awaitV | tryVal | tryCatch | tryPass | raiseFrame
  | provideVal | provideHandle | layerSucceedV | provideLayerV =>
    exact ⟨fun _ => rfl, fun hc => (nomatch hc), fun hc => (nomatch hc),
      fun hc => (nomatch hc), fun _ hc => (nomatch hc)⟩

/-- **Contextual step effect-label soundness:** extends `head_label_sound` across
arbitrary evaluation contexts `E` (including `try`, `provide`, `letGen`, `settle`). -/
theorem step_label_sound {roots Ψ l μ e μ' e' t φ}
    (h : UTyp G Ψ [] e t φ) (hs : UStep roots l μ e μ' e') :
    (l = .pure → μ' = μ) ∧
    (l = .alloc → φ.svc (.tag .alloc)) ∧
    (l = .state → φ.svc (.tag .state)) ∧
    (l = .io → φ.svc (.tag .io)) ∧
    (∀ S, l = .root S → φ.svc (.tag (.svc S))) := by
  cases hs with
  | head _ hh =>
    obtain ⟨_, _, hr, hseal, _⟩ := ctx_decompose h
    obtain ⟨hp, ha, hst, hio, _⟩ := head_label_sound hr hh
    refine ⟨hp, fun hl => hseal .alloc rfl (ha hl), fun hl => hseal .state rfl (hst hl),
      fun hl => hseal .io rfl (hio hl), fun _ hl => ?_⟩
    cases hh <;> cases hl
  | performRoot _ hnh _ _ =>
    obtain ⟨_, _, hr, _, hsvc⟩ := ctx_decompose h
    obtain ⟨_, _, _, _, _, hS⟩ := inv_perform hr
    exact ⟨fun hc => (nomatch hc), fun hc => (nomatch hc), fun hc => (nomatch hc),
      fun hc => (nomatch hc), fun _ hl => by cases hl; exact hsvc _ hnh (hS _ rfl)⟩

end Flick.UnifiedEffects
