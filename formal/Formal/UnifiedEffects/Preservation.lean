import Formal.UnifiedEffects.Context

/-!
# Head and contextual preservation (`UnifiedEffects`, T1 preservation)
-/

namespace Flick.UnifiedEffects

variable {G : USig}

private theorem frame_raise_preservation {Ψ} {F : UFrame} {E v t φ}
    (hnt : F.isTry = false) (hns : F.isSettle = false) (hv : UVal v)
    (h : UTyp G Ψ [] (F.plug (.raise E v)) t φ) :
    UTyp G Ψ [] (.raise E v) t φ := by
  have lift {a} (hE : G.errPayload E = some a) (hvp : UTyp G Ψ [] v a φ)
      (her : Row.Sub (Row.svc E) φ.err) : UTyp G Ψ [] (.raise E v) t φ :=
    .raise hE hvp her
  cases F with
  | try_ _ _ => simp [UFrame.isTry] at hnt
  | settle _ => simp [UFrame.isSettle] at hns
  | letGen _ =>
    obtain ⟨s, he, _⟩ := inv_letGen h
    obtain ⟨_, _, _, her⟩ := inv_raise (he UTy.tvar Row.var)
    exact False.elim (her _ rfl)
  | provideBody _ _ =>
    obtain ⟨_, _, _, _, _, _, hb⟩ := inv_provide h
    obtain ⟨a, hE, hvv, her⟩ := inv_raise hb
    exact lift hE (.sub (hvv.value_pure hv) .refl (Stage.pure_le _)) her
  | appL _ => obtain ⟨_, _, _, _, hf, _, _⟩ := inv_app h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hf; exact lift hE hvv her
  | appR _ => obtain ⟨_, _, _, _, _, he, _⟩ := inv_app h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | let_ _ => obtain ⟨_, he, _⟩ := inv_let h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | refMake => obtain ⟨_, _, he, _⟩ := inv_refMake h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | refGet => obtain ⟨_, _, he, _⟩ := inv_refGet h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | refSetL _ => obtain ⟨_, _, hr, _, _⟩ := inv_refSet h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hr; exact lift hE hvv her
  | refSetR _ => obtain ⟨_, _, _, hv', _⟩ := inv_refSet h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hv'; exact lift hE hvv her
  | await => obtain ⟨_, _, _, _, he, _⟩ := inv_await h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | force => obtain ⟨_, _, _, _, he, _, _⟩ := inv_force h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | raise _ => obtain ⟨_, _, he, _⟩ := inv_raise h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | perform _ => obtain ⟨_, _, _, _, he, _⟩ := inv_perform h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | provideImpl _ _ => obtain ⟨_, _, _, _, hi, _, _⟩ := inv_provide h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hi; exact lift hE hvv her
  | hostOp => obtain ⟨_, he, _⟩ := inv_hostOp h; obtain ⟨_, hE, hvv, her⟩ := inv_raise he; exact lift hE hvv her
  | layerSucceed _ => obtain ⟨_, _, _, _, _, hi, _⟩ := inv_layerSucceed h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hi; exact lift hE hvv her
  | provideLayer _ => obtain ⟨_, _, _, _, _, hl, _, _⟩ := inv_provideLayer h; obtain ⟨_, hE, hvv, her⟩ := inv_raise hl; exact lift hE hvv her

theorem head_preservation_pure {roots Ψ μ e μ' e'}
    (hh : UHead roots .pure μ e μ' e') :
    μ' = μ ∧ ∀ t φ, UTyp G Ψ [] e t φ → UTyp G Ψ [] e' t φ := by
  generalize hl : ULbl.pure = l at hh
  cases hh with
  | beta hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨a, φf, b, hle, hf, he, hst⟩ := inv_app h
    obtain ⟨_, heq, hb⟩ := canon_arrow .lam hf
    cases heq
    exact .sub ((he.value_pure hv).subst0_mono hb) hle hst
  | letVal hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, he, hb⟩ := inv_let h
    exact (he.value_pure hv).subst0_mono hb
  | letGenVal _ =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, he, hb⟩ := inv_letGen h
    exact UTyp.subst0_poly he hb
  | awaitV =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, _, _, hle, he, hst⟩ := inv_await h
    obtain ⟨_, heq, he₀⟩ := canon_eff .task he
    cases heq
    exact .sub he₀ hle hst
  | tryVal hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, _, hb, _⟩ := inv_try h
    exact .sub (hb.value_pure hv) .refl (Stage.pure_le _)
  | tryCatch hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨a, hE, hb, hh⟩ := inv_try h
    obtain ⟨a', hE', hvv, _⟩ := inv_raise hb
    rw [hE] at hE'; cases hE'
    exact .app hh (.sub (hvv.value_pure hv) .refl (Stage.pure_le _)) (Stage.le_refl _)
  | @tryPass _ E E' _ _ hne hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, _, hb, _⟩ := inv_try h
    obtain ⟨_, hE', hvv, her⟩ := inv_raise hb
    have her' : Row.Sub (Row.svc E') φ.err := by
      intro el hel; cases hel
      rcases her _ rfl with heq | hx
      · cases heq; exact False.elim (hne rfl)
      · exact hx
    exact .raise hE' (.sub (hvv.value_pure hv) .refl (Stage.pure_le _)) her'
  | raiseFrame _ hnt hns hv =>
    exact ⟨rfl, fun _ _ h => frame_raise_preservation hnt hns hv h⟩
  | provideVal _ hv =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, _, _, _, _, _, hb⟩ := inv_provide h
    exact .sub (hb.value_pure hv) .refl (Stage.pure_le _)
  | provideHandle hvi _ hnh _ =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨a, b, ri, hS, hi, hri, hb⟩ := inv_provide h
    have hb' := ctx_replace_perform hS hnh (hi.value_pure hvi)
      (Row.sub_trans hri (Row.sub_union_right _ _)) hb
    exact .provide hS hi hri hb'
  | layerSucceedV hvi =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨_, _, _, hS, hle, hi, hio⟩ := inv_layerSucceed h
    exact .sub (.layerVal hS hvi (hi.value_pure hvi) hio) hle (Stage.le_refl _)
  | provideLayerV hvi =>
    refine ⟨rfl, fun t φ h => ?_⟩
    obtain ⟨S, a, b, ri, hS, hl, hri, hb⟩ := inv_provideLayer h
    obtain ⟨impl', heq, _, hi⟩ := canon_layer (.layerVal hvi) hS hl
    cases heq
    exact .provide hS (.sub hi .refl (Stage.pure_le _)) hri hb
  | refMakeV | refGetV | refSetV | lazyV | forcePending | forceDone
  | settleV | settleRaise | hostOpV => cases hl

theorem head_preservation_impure {roots rRoot Ψ l μ e μ' e' t φ}
    (hrOk : RootsOk G rRoot roots) (hμ : StoreOk G Ψ μ)
    (h : UTyp G Ψ [] e t φ) (hh : UHead roots l μ e μ' e') (hl : l ≠ .pure) :
    ∃ X, StoreOk G (Ψ ++ X) μ' ∧ UTyp G (Ψ ++ X) [] e' t φ := by
  cases hh with
  | refMakeV hv =>
    obtain ⟨a, hle, he, _⟩ := inv_refMake h
    have hvp := he.value_pure hv
    refine ⟨[.ref a], hμ.weaken_append (c := .refVal _) ⟨hv, hvp.weaken_store _⟩, ?_⟩
    have hn : (Ψ ++ [.ref a])[μ.length]? = some (.ref a) := by
      rw [← hμ.1, List.getElem?_append_right (Nat.le_refl _)]; simp
    exact .sub (.locRef hn) hle (Stage.le_refl _)
  | refGetV hget =>
    obtain ⟨a, hle, hr, _⟩ := inv_refGet h
    obtain ⟨_, heq, hn⟩ := canon_ref .loc hr
    cases heq
    have hcell := hμ.2 _ (.ref a) _ hn hget
    exact ⟨[], by simpa using hμ, by simpa using UTyp.sub hcell.2 hle (Stage.pure_le _)⟩
  | refSetV hv _ _ =>
    obtain ⟨a, hle, hr, hvv, _⟩ := inv_refSet h
    obtain ⟨_, heq, hn⟩ := canon_ref .loc hr
    cases heq
    exact ⟨[], by simpa using hμ.update_cell (c' := .refVal _) hn ⟨hv, hvv.value_pure hv⟩,
      by simpa using UTyp.sub (.lit (l := .unit)) hle (Stage.le_refl _)⟩
  | lazyV =>
    obtain ⟨r, er, a, hle, he, _⟩ := inv_lazy h
    refine ⟨[.lazy r er a], hμ.weaken_append (c := .lazyPending _) (he.weaken_store _), ?_⟩
    have hn : (Ψ ++ [.lazy r er a])[μ.length]? = some (.lazy r er a) := by
      rw [← hμ.1, List.getElem?_append_right (Nat.le_refl _)]; simp
    exact .sub (.locLazy hn) hle (Stage.le_refl _)
  | forcePending hget =>
    obtain ⟨r, er, a, hle, hlz, hs, hst⟩ := inv_force h
    obtain ⟨_, heq, hn⟩ := canon_lazy .loc hlz
    cases heq
    have hcell : UTyp G Ψ [] _ a ⟨r, er⟩ := hμ.2 _ (.lazy r er a) _ hn hget
    refine ⟨[], by simpa using hμ.update_cell (c' := .lazyRunning _) hn hcell, ?_⟩
    simpa using UTyp.sub (.settle hn (.sub hcell .refl ⟨hst.1, Row.sub_refl _⟩) hs hst.2)
      hle (Stage.le_refl _)
  | forceDone hget =>
    obtain ⟨r, er, a, hle, hlz, _, _⟩ := inv_force h
    obtain ⟨_, heq, hn⟩ := canon_lazy .loc hlz
    cases heq
    have hcell := hμ.2 _ (.lazy r er a) _ hn hget
    exact ⟨[], by simpa using hμ, by simpa using UTyp.sub hcell.2 hle (Stage.pure_le _)⟩
  | settleV hv _ =>
    obtain ⟨r, er, a, hn, hle, he, _, _⟩ := inv_settle h
    have hvp := he.value_pure hv
    exact ⟨[], by simpa using hμ.update_cell (c' := .lazyDone _) hn ⟨hv, hvp⟩,
      by simpa using UTyp.sub hvp hle (Stage.pure_le _)⟩
  | settleRaise hv _ =>
    obtain ⟨r, er, a, hn, hle, he, _, her⟩ := inv_settle h
    obtain ⟨a', hE, hvv, her'⟩ := inv_raise he
    have hvp := hvv.value_pure hv
    have hpend : UTyp G Ψ [] (.raise _ _) a ⟨r, er⟩ :=
      .raise hE (.sub hvp .refl (Stage.pure_le _)) her'
    exact ⟨[], by simpa using hμ.update_cell (c' := .lazyPending _) hn hpend,
      by simpa using UTyp.raise hE (.sub hvp .refl (Stage.pure_le _)) (Row.sub_trans her' her)⟩
  | hostOpV hv _ =>
    obtain ⟨hle, he, _⟩ := inv_hostOp h
    have hres := hrOk.2 _ hv Ψ (he.value_pure hv)
    exact ⟨[], by simpa using hμ, by simpa using UTyp.sub hres.2 hle (Stage.pure_le _)⟩
  | beta | letVal | letGenVal | awaitV | tryVal | tryCatch | tryPass | raiseFrame
  | provideVal | provideHandle | layerSucceedV | provideLayerV => exact False.elim (hl rfl)

/-- **T1 (Preservation):** every small-step transition preserves store
well-typedness (extending `Ψ` monotonically) and the expression's type and
unified stage `φ`. -/
theorem T1_preservation {roots rRoot Ψ l μ e μ' e' t φ}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (hμ : StoreOk G Ψ μ) (h : UTyp G Ψ [] e t φ) (hs : UStep roots l μ e μ' e') :
    ∃ X, StoreOk G (Ψ ++ X) μ' ∧ UTyp G (Ψ ++ X) [] e' t φ := by
  cases hs with
  | head hE hh =>
    cases hlbl : l with
    | pure =>
      subst hlbl
      obtain ⟨rfl, hrep⟩ := head_preservation_pure (Ψ := Ψ) hh
      exact ⟨[], by simpa using hμ, by simpa using ctx_refill_pure hrep h⟩
    | alloc =>
      subst hlbl
      exact ctx_refill_impure (tg := .alloc) rfl
        (fun _ _ hr => (head_label_sound hr hh).2.1 rfl)
        (fun _ _ hr => head_preservation_impure hrOk hμ hr hh (by decide)) h
    | state =>
      subst hlbl
      exact ctx_refill_impure (tg := .state) rfl
        (fun _ _ hr => (head_label_sound hr hh).2.2.1 rfl)
        (fun _ _ hr => head_preservation_impure hrOk hμ hr hh (by decide)) h
    | io =>
      subst hlbl
      exact ctx_refill_impure (tg := .io) rfl
        (fun _ _ hr => (head_label_sound hr hh).2.2.2.1 rfl)
        (fun _ _ hr => head_preservation_impure hrOk hμ hr hh (by decide)) h
    | root S =>
      subst hlbl
      cases hh
  | performRoot _ hnh _ hroot =>
    obtain ⟨_, _, hr, _, hsvc⟩ := ctx_decompose h
    obtain ⟨_, _, _, _, _, hSmem⟩ := inv_perform hr
    have hSφ : φ.svc (.tag (.svc _)) := hsvc _ hnh (hSmem _ rfl)
    obtain ⟨_, hri⟩ := hcov _ hSφ
    obtain ⟨a, b, hS, _, hf⟩ := hrOk.1 _ _ hroot
    exact ⟨[], by simpa using hμ,
      by simpa using ctx_replace_perform hS hnh (hf Ψ) hri h⟩

end Flick.UnifiedEffects
