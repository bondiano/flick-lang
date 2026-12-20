import Formal.UnifiedEffects.Inversions

/-!
# Progress (`UnifiedEffects`, T1 progress)
-/

namespace Flick.UnifiedEffects

variable {G : USig}

theorem plugE_snoc (E : List UFrame) (F : UFrame) (e : UTm) :
    plugE (E ++ [F]) e = F.plug (plugE E e) := by
  induction E generalizing e with
  | nil => rfl
  | cons G' E ih => exact ih (G'.plug e)

theorem okE_snoc {E : List UFrame} {F : UFrame} (hE : OkE E) (hF : F.ok) :
    OkE (E ++ [F]) := by
  intro G' hG
  rcases List.mem_append.mp hG with h1 | h2
  · exact hE G' h1
  · cases List.mem_singleton.mp h2; exact hF

/-- Open progress outcome before closing top-level `perform` with `roots`. -/
inductive ProgressRes (roots : URoots) (μ : List Cell) : UTm → Prop where
  | val {e} : UVal e → ProgressRes roots μ e
  | raise {E v} : UVal v → ProgressRes roots μ (.raise E v)
  | headStep {Ei : List UFrame} {l μ' e₀ e₀'} :
      OkE Ei → UHead roots l μ e₀ μ' e₀' → ProgressRes roots μ (plugE Ei e₀)
  | perform {Ei : List UFrame} {S v} :
      OkE Ei → (∀ F ∈ Ei, F.handles S = false) → UVal v →
      ProgressRes roots μ (plugE Ei (.perform S v))
  | lazyCycle {Ei : List UFrame} {n e₀} :
      OkE Ei → μ[n]? = some (.lazyRunning e₀) →
      ProgressRes roots μ (plugE Ei (.force (.loc n)))

private theorem step0 {roots l μ e μ' e'} (hh : UHead roots l μ e μ' e') :
    ProgressRes roots μ e :=
  .headStep (Ei := []) (fun _ h => nomatch h) hh

/-- Lift a subexpression's progress result through an ordinary frame `F`
(`isTry = false`, `isSettle = false`, handles no service). -/
private theorem ProgressRes.lift {roots μ} (F : UFrame) {e}
    (hF : F.ok) (hnt : F.isTry = false) (hns : F.isSettle = false)
    (hnh : ∀ S, F.handles S = false)
    (hr : ProgressRes roots μ e) (k : UVal e → ProgressRes roots μ (F.plug e)) :
    ProgressRes roots μ (F.plug e) := by
  cases hr with
  | val hv => exact k hv
  | raise hv => exact step0 (.raiseFrame hF hnt hns hv)
  | headStep hEi hh =>
    rw [← plugE_snoc]; exact .headStep (okE_snoc hEi hF) hh
  | perform hEi hnh' hv =>
    rw [← plugE_snoc]
    refine .perform (okE_snoc hEi hF) (fun G' hG => ?_) hv
    rcases List.mem_append.mp hG with h1 | h2
    · exact hnh' G' h1
    · cases List.mem_singleton.mp h2; exact hnh _
  | lazyCycle hEi hrun =>
    rw [← plugE_snoc]; exact .lazyCycle (okE_snoc hEi hF) hrun

private theorem inv_var_nil {Ψ i t φ} (h : UTyp G Ψ [] (.var i) t φ) : False := by
  generalize hx : UTm.var i = x at h
  generalize hΓ : ([] : List UScheme) = Γ at h
  induction h with
  | var hi => cases hx; subst hΓ; cases hi
  | sub _ _ _ ih => exact ih hx hΓ
  | _ => cases hx

private theorem inv_layerVal_val {Ψ Γ S impl t φ} (h : UTyp G Ψ Γ (.layerVal S impl) t φ) :
    UVal impl := by
  generalize hx : UTm.layerVal S impl = x at h
  induction h with
  | layerVal _ hvi _ _ => cases hx; exact hvi
  | sub _ _ _ ih => exact ih hx
  | _ => cases hx

/-- Open progress for every closed well-typed term (works inside `provide`
bodies without assuming `roots` handles locally provided services). -/
theorem progress_open {roots rRoot Ψ μ e t φ}
    (hrOk : RootsOk G rRoot roots) (hμ : StoreOk G Ψ μ)
    (h : UTyp G Ψ [] e t φ) :
    ProgressRes roots μ e := by
  induction e generalizing t φ with
  | var => exact False.elim (inv_var_nil h)
  | lit => exact .val .lit
  | lam => exact .val .lam
  | loc => exact .val .loc
  | task => exact .val .task
  | layerVal => exact .val (.layerVal (inv_layerVal_val h))
  | app f e ihf ihe =>
    obtain ⟨_, _, _, _, hf, he, _⟩ := inv_app h
    refine (ihf hf).lift (.appL e) trivial rfl rfl (fun _ => rfl) fun hvf => ?_
    refine (ihe he).lift (.appR f) hvf rfl rfl (fun _ => rfl) fun hve => ?_
    obtain ⟨_, rfl, _⟩ := canon_arrow hvf hf
    exact step0 (.beta hve)
  | let_ e b ihe _ =>
    obtain ⟨_, he, _⟩ := inv_let h
    exact (ihe he).lift (.let_ b) trivial rfl rfl (fun _ => rfl) fun hv => step0 (.letVal hv)
  | letGen e b ihe _ =>
    obtain ⟨s, he, _⟩ := inv_letGen h
    have hp := he UTy.tvar Row.var
    cases ihe hp with
    | val hv => exact step0 (.letGenVal hv)
    | raise _ =>
      obtain ⟨_, _, _, her⟩ := inv_raise hp
      exact False.elim (her _ rfl)
    | headStep hEi hh =>
      change ProgressRes roots μ ((UFrame.letGen b).plug _)
      rw [← plugE_snoc]; exact .headStep (okE_snoc hEi trivial) hh
    | perform _ hnh _ =>
      obtain ⟨_, _, hr, _, hsvc⟩ := ctx_decompose hp
      obtain ⟨_, _, _, _, _, hs⟩ := inv_perform hr
      exact False.elim (hsvc _ hnh (hs _ rfl))
    | lazyCycle _ _ =>
      obtain ⟨_, _, hr, hseal, _⟩ := ctx_decompose hp
      obtain ⟨_, _, _, _, _, hs, _⟩ := inv_force hr
      exact False.elim (hseal .state rfl (hs _ (.inr rfl)))
  | refMake e ihe =>
    obtain ⟨_, _, he, _⟩ := inv_refMake h
    exact (ihe he).lift .refMake trivial rfl rfl (fun _ => rfl) fun hv => step0 (.refMakeV hv)
  | refGet e ihe =>
    obtain ⟨a, _, he, _⟩ := inv_refGet h
    refine (ihe he).lift .refGet trivial rfl rfl (fun _ => rfl) fun hv => ?_
    obtain ⟨n, rfl, hn⟩ := canon_ref hv he
    have hlt : n < μ.length := hμ.1 ▸ (List.getElem?_eq_some_iff.mp hn).1
    have hc : μ[n]? = some μ[n] := List.getElem?_eq_getElem hlt
    have hcell := hμ.2 n (.ref a) μ[n] hn hc
    cases hc' : μ[n] with
    | refVal => exact step0 (.refGetV (hc' ▸ hc))
    | lazyPending | lazyRunning | lazyDone => rw [hc'] at hcell; exact hcell.elim
  | refSet r v ihr ihv =>
    obtain ⟨a, _, hr, hv, _⟩ := inv_refSet h
    refine (ihr hr).lift (.refSetL v) trivial rfl rfl (fun _ => rfl) fun hvr => ?_
    refine (ihv hv).lift (.refSetR r) hvr rfl rfl (fun _ => rfl) fun hvv => ?_
    obtain ⟨n, rfl, hn⟩ := canon_ref hvr hr
    have hlt : n < μ.length := hμ.1 ▸ (List.getElem?_eq_some_iff.mp hn).1
    have hc : μ[n]? = some μ[n] := List.getElem?_eq_getElem hlt
    have hcell := hμ.2 n (.ref a) μ[n] hn hc
    cases hc' : μ[n] with
    | refVal w => exact step0 (.refSetV hvv hlt ⟨w, hc' ▸ hc⟩)
    | lazyPending | lazyRunning | lazyDone => rw [hc'] at hcell; exact hcell.elim
  | await e ihe =>
    obtain ⟨_, _, _, _, he, _⟩ := inv_await h
    refine (ihe he).lift .await trivial rfl rfl (fun _ => rfl) fun hv => ?_
    obtain ⟨_, rfl, _⟩ := canon_eff hv he
    exact step0 .awaitV
  | lazy => exact step0 .lazyV
  | force e ihe =>
    obtain ⟨r, er, a, _, he, _, _⟩ := inv_force h
    refine (ihe he).lift .force trivial rfl rfl (fun _ => rfl) fun hv => ?_
    obtain ⟨n, rfl, hn⟩ := canon_lazy hv he
    have hlt : n < μ.length := hμ.1 ▸ (List.getElem?_eq_some_iff.mp hn).1
    have hc : μ[n]? = some μ[n] := List.getElem?_eq_getElem hlt
    have hcell := hμ.2 n (.lazy r er a) μ[n] hn hc
    cases hc' : μ[n] with
    | refVal => rw [hc'] at hcell; exact hcell.elim
    | lazyPending => exact step0 (.forcePending (hc' ▸ hc))
    | lazyRunning => exact .lazyCycle (Ei := []) (fun _ h => nomatch h) (hc' ▸ hc)
    | lazyDone => exact step0 (.forceDone (hc' ▸ hc))
  | settle n e ihe =>
    obtain ⟨_, _, _, hn, _, he, _, _⟩ := inv_settle h
    have hlt : n < μ.length := hμ.1 ▸ (List.getElem?_eq_some_iff.mp hn).1
    cases ihe he with
    | val hv => exact step0 (.settleV hv hlt)
    | raise hv => exact step0 (.settleRaise hv hlt)
    | headStep hEi hh =>
      change ProgressRes roots μ ((UFrame.settle n).plug _)
      rw [← plugE_snoc]; exact .headStep (okE_snoc hEi trivial) hh
    | perform hEi hnh hv =>
      change ProgressRes roots μ ((UFrame.settle n).plug _)
      rw [← plugE_snoc]
      refine .perform (okE_snoc hEi trivial) (fun G' hG => ?_) hv
      rcases List.mem_append.mp hG with h1 | h2
      · exact hnh G' h1
      · cases List.mem_singleton.mp h2; rfl
    | lazyCycle hEi hrun =>
      change ProgressRes roots μ ((UFrame.settle n).plug _)
      rw [← plugE_snoc]; exact .lazyCycle (okE_snoc hEi trivial) hrun
  | raise E e ihe =>
    obtain ⟨_, _, he, _⟩ := inv_raise h
    exact (ihe he).lift (.raise E) trivial rfl rfl (fun _ => rfl) fun hv => .raise hv
  | try_ E body hnd ihb _ =>
    obtain ⟨_, _, hb, _⟩ := inv_try h
    cases ihb hb with
    | val hv => exact step0 (.tryVal hv)
    | @raise E' _ hv =>
      by_cases heq : E = E'
      · subst heq; exact step0 (.tryCatch hv)
      · exact step0 (.tryPass heq hv)
    | headStep hEi hh =>
      change ProgressRes roots μ ((UFrame.try_ E hnd).plug _)
      rw [← plugE_snoc]; exact .headStep (okE_snoc hEi trivial) hh
    | perform hEi hnh hv =>
      change ProgressRes roots μ ((UFrame.try_ E hnd).plug _)
      rw [← plugE_snoc]
      refine .perform (okE_snoc hEi trivial) (fun G' hG => ?_) hv
      rcases List.mem_append.mp hG with h1 | h2
      · exact hnh G' h1
      · cases List.mem_singleton.mp h2; rfl
    | lazyCycle hEi hrun =>
      change ProgressRes roots μ ((UFrame.try_ E hnd).plug _)
      rw [← plugE_snoc]; exact .lazyCycle (okE_snoc hEi trivial) hrun
  | perform S e ihe =>
    obtain ⟨_, _, _, _, he, _⟩ := inv_perform h
    exact (ihe he).lift (.perform S) trivial rfl rfl (fun _ => rfl) fun hv =>
      .perform (Ei := []) (fun _ h => nomatch h) (fun _ h => nomatch h) hv
  | provide S impl body ihi ihb =>
    obtain ⟨_, _, _, _, hi, _, hb⟩ := inv_provide h
    refine (ihi hi).lift (.provideImpl S body) trivial rfl rfl (fun _ => rfl) fun hvi => ?_
    cases ihb hb with
    | val hvb => exact step0 (.provideVal hvi hvb)
    | raise hve => exact step0 (.raiseFrame (F := .provideBody S impl) hvi rfl rfl hve)
    | headStep hEi hh =>
      change ProgressRes roots μ ((UFrame.provideBody S impl).plug _)
      rw [← plugE_snoc]; exact .headStep (okE_snoc hEi hvi) hh
    | @perform Ei S' _ hEi hnh hve =>
      by_cases heq : S = S'
      · subst heq; exact step0 (.provideHandle hvi hEi hnh hve)
      · change ProgressRes roots μ ((UFrame.provideBody S impl).plug _)
        rw [← plugE_snoc]
        refine .perform (okE_snoc hEi hvi) (fun G' hG => ?_) hve
        rcases List.mem_append.mp hG with h1 | h2
        · exact hnh G' h1
        · cases List.mem_singleton.mp h2
          simp [UFrame.handles, Ne.symm heq]
    | lazyCycle hEi hrun =>
      change ProgressRes roots μ ((UFrame.provideBody S impl).plug _)
      rw [← plugE_snoc]; exact .lazyCycle (okE_snoc hEi hvi) hrun
  | hostOp e ihe =>
    obtain ⟨_, he, _⟩ := inv_hostOp h
    refine (ihe he).lift .hostOp trivial rfl rfl (fun _ => rfl) fun hv => ?_
    have hres := hrOk.2 _ hv Ψ (he.value_pure hv)
    exact step0 (.hostOpV hv hres.1)
  | layerSucceed S impl ihi =>
    obtain ⟨_, _, _, _, _, hi, _⟩ := inv_layerSucceed h
    exact (ihi hi).lift (.layerSucceed S) trivial rfl rfl (fun _ => rfl) fun hv =>
      step0 (.layerSucceedV hv)
  | provideLayer layer body ihl _ =>
    obtain ⟨S, _, _, _, hS, hl, _, _⟩ := inv_provideLayer h
    refine (ihl hl).lift (.provideLayer body) trivial rfl rfl (fun _ => rfl) fun hv => ?_
    obtain ⟨impl, rfl, hvi, _⟩ := canon_layer hv hS hl
    exact step0 (.provideLayerV hvi)

/-- **T1 (Progress):** every closed well-typed expression under covered root
providers is a value, a declared top-level error, a re-entrant lazy cycle, or
can take a small step. -/
theorem T1_progress {roots rRoot Ψ μ e t φ}
    (hrOk : RootsOk G rRoot roots) (hcov : RootsCovered roots rRoot φ.svc)
    (hμ : StoreOk G Ψ μ) (h : UTyp G Ψ [] e t φ) :
    UVal e ∨
    (∃ E v, UVal v ∧ e = .raise E v ∧ φ.err (.tag (.svc E))) ∨
    (∃ l μ' e', UStep roots l μ e μ' e') ∨
    (∃ Ei n e₀, OkE Ei ∧ e = plugE Ei (.force (.loc n)) ∧ μ[n]? = some (.lazyRunning e₀)) := by
  cases progress_open hrOk hμ h with
  | val hv => exact .inl hv
  | raise hv =>
    obtain ⟨_, _, _, her⟩ := inv_raise h
    exact .inr (.inl ⟨_, _, hv, rfl, her _ rfl⟩)
  | headStep hEi hh =>
    exact .inr (.inr (.inl ⟨_, _, _, .head hEi hh⟩))
  | perform hEi hnh hv =>
    obtain ⟨_, _, hr, _, hsvc⟩ := ctx_decompose h
    obtain ⟨_, _, _, _, _, hs⟩ := inv_perform hr
    obtain ⟨⟨f, hf⟩, _⟩ := hcov _ (hsvc _ hnh (hs _ rfl))
    exact .inr (.inr (.inl ⟨_, _, _, .performRoot hEi hnh hv hf⟩))
  | lazyCycle hEi hrun =>
    exact .inr (.inr (.inr ⟨_, _, _, hEi, rfl, hrun⟩))

end Flick.UnifiedEffects
