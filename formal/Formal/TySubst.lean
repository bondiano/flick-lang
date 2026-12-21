import Formal.AnswerSubst

/-!
# Type substitution preserves typing: the lemma

The fitting substitutions and the cases with binders are in `TySubstBase`.
-/

namespace Flick

variable {S : Sig}

theorem Typ.substT {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ σ, Fits σ e →
      Typ S (Ψ.map (Ty.substT σ)) (Θ.substT σ) (Γ.map (Scheme.substT σ)) e (J.substT σ) := by
  induction h with
  | conv _ he ih => intro σ hσ; exact .conv (ih σ hσ) (he.substT σ)
  | var hi hts hH hT => intro σ _; exact Typ.var_substT hi hts hH hT σ
  | allVar hi hk hc =>
    intro σ _
    exact .allVar (σ := Scheme.substT σ _) (by simp [hi]) hk fun _ _ ⟨_, _, h, _⟩ => hc _ _ h
  | allI hv _ ih =>
    intro σ hσ
    refine .allI hv ?_
    rw [← shift_comm, ← shift_comm', ← Facts.up_comm]
    exact ih _ (hσ.lift _)
  | lam _ hn hT ih =>
    intro σ hσ; have := ih σ hσ
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.use_substT, Stage.substT_asStage] at this
    exact .lam this hn (hT.substT σ)
  | app _ _ hψ hT ih₁ ih₂ =>
    intro σ hσ
    exact .app (ih₁ σ (hσ.sub fun _ h => .inl h)) (ih₂ σ (hσ.sub fun _ h => .inr h))
      (by simpa_substT Stage.le_substT σ hψ) (hT.substT σ)
  | let_ _ _ ih₁ ih₂ =>
    intro σ hσ; have := ih₂ σ (hσ.sub fun _ h => .inr h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT] at this
    exact .let_ (ih₁ σ (hσ.sub fun _ h => .inl h)) this
  | letGen _ _ ih₁ ih₂ => exact Typ.letGen_substT ih₁ ih₂
  | letrec _ hn _ ih₁ ih₂ =>
    intro σ hσ
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inl h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.use_substT, Stage.substT_asStage] at h₁
    have h₂ := ih₂ σ (hσ.sub fun _ h => .inr h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT] at h₂
    exact .letrec h₁ hn h₂
  | fix _ hn hT ih =>
    intro σ hσ; have := ih σ hσ
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.use_substT, Stage.substT_asStage] at this
    exact .fix this hn (hT.substT σ)
  | lit => intro _ _; exact .lit
  | loc hl => intro σ _; exact .loc (by simp [hl])
  | const hc hT =>
    intro σ _; exact .const (Const.ok_substT σ hc) (by have := hT.substT σ; rwa [Const.ty_substT] at this)
  | ctor hK hk hH hT => intro σ _; exact Typ.ctor_substT hK hk hH hT σ
  | rnil => intro _ _; exact .rnil
  | rcons hR hl _ _ ih₁ ih₂ =>
    intro σ hσ
    exact .rcons (hR.substT σ) (by rw [Ty.labels_substT σ hR]; exact hl)
      (ih₁ σ (hσ.sub fun _ h => .inl h)) (ih₂ σ (hσ.sub fun _ h => .inr h))
  | proj _ hf hT ih => intro σ hσ; exact .proj (ih σ hσ) (Ty.field_substT σ hf) (hT.substT σ)
  | update _ hf _ ih₁ ih₂ =>
    intro σ hσ
    exact .update (ih₁ σ (hσ.sub fun _ h => .inl h)) (Ty.field_substT σ hf)
      (ih₂ σ (hσ.sub fun _ h => .inr h))
  | match_ _ _ hc ih₁ ih₂ =>
    intro σ hσ
    exact .match_ (ih₁ σ (hσ.sub fun _ h => .inl h)) (ih₂ σ (hσ.sub fun _ h => .inr h))
      (hc.substT σ)
  | anil => intro _ _; exact .anil
  | acons hp _ _ ih₁ ih₂ =>
    intro σ hσ
    have := ih₁ σ (hσ.sub fun _ h => .inl h); rw [ctx_substT] at this
    exact .acons (hp.substT σ) this (ih₂ σ (hσ.sub fun _ h => .inr h))
  | aguard hp _ _ _ ih₁ ih₂ ih₃ =>
    intro σ hσ
    have g := ih₁ σ (hσ.sub fun _ h => .inl h); rw [ctx_substT] at g
    have b := ih₂ σ (hσ.sub fun _ h => .inr (.inl h)); rw [ctx_substT] at b
    exact .aguard (hp.substT σ) g b (ih₃ σ (hσ.sub fun _ h => .inr (.inr h)))
  | aref hK hU hn hfr hlc hpA hbA _ _ ihr =>
    intro σ hσ
    exact Typ.aref_substT hK hU hn hfr hlc hpA hbA σ (hσ.sub fun _ h => .inl h)
      (ihr σ (hσ.sub fun _ h => .inr h))
  | todo => intro _ _; exact .todo
  | task _ hψ hn hT ih =>
    intro σ hσ
    exact .task (ih σ hσ) (by simpa_substT Stage.le_substT σ hψ) hn
      (hT.substT σ)
  | await _ hφ hT ih =>
    intro σ hσ; exact .await (ih σ hσ) (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | lazy _ hψ hn hφ ih =>
    intro σ hσ
    exact .lazy (ih σ hσ) (by simpa_substT Stage.le_substT σ hψ) hn
      (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ)
  | force _ hφ hT ih =>
    intro σ hσ; exact .force (ih σ hσ) (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | lazyLoc hl => intro σ _; exact .lazyLoc (by rw [List.getElem?_map, hl]; rfl)
  | settle hl _ hψ hφ hT ih =>
    intro σ hσ
    exact .settle (by rw [List.getElem?_map, hl]; rfl) (ih σ hσ)
      (by simpa_substT Stage.le_substT σ hψ)
      (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | raise _ hφ ih =>
    intro σ hσ; exact .raise (ih σ hσ) (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ)
  | raiseAdt _ hU hφ ih =>
    intro σ hσ
    refine .raiseAdt (ih σ hσ) (Ty.hd_substT σ hU) ?_
    simpa [Stage.substT, Row.err_substT] using Stage.le_substT σ hφ
  | errVal _ hU hE ih =>
    intro σ hσ
    refine .errVal (ih σ hσ) (Ty.hd_substT σ hU) ?_
    rw [← Row.err_substT, ← Row.substT_asRow]; exact hE.substT σ
  | funcRef _ hc ih => intro σ hσ; exact .funcRef (ih σ hσ) hc
  | tryR _ _ hφ hs ih₁ ih₂ =>
    intro σ hσ
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inl h)
    simp only [Flick.J.substT, Stage.substT_rt, Row.substT_asRow] at h₁
    have hs' := hs.back_substT σ
    rw [Row.substT_asRow] at hs'
    exact .tryR h₁ (ih₂ σ (hσ.sub fun _ h => .inr h)) (Stage.le_substT σ hφ) hs'
  | tryP _ _ ih₁ ih₂ =>
    intro σ hσ
    have := ih₂ σ (hσ.sub fun _ h => .inr h)
    simp only [Flick.J.substT] at this
    exact .tryP (ih₁ σ (hσ.sub fun _ h => .inl h)) this
  | handle hv _ hU hE _ hc ha hφ ih₁ ih₂ =>
    intro σ hσ
    refine .handle hv (ih₁ σ (hσ.sub fun _ h => .inl h)) (Ty.hd_substT σ hU) ?_
      (ih₂ σ (hσ.sub fun _ h => .inr h)) ?_ ?_
      (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ)
    · rw [← Row.err_substT, ← Row.substT_asRow]; exact hE.substT σ
    · rcases hc with h | h
      · exact .inl (Row.nameClose_substT σ _ _ (.inl ⟨_, h, rfl⟩))
      · exact .inr (.inl ⟨_, h, rfl⟩)
    · intro x hx
      rw [← Row.substT_asRow] at hx
      rcases Row.passes_substT σ ha x hx with h | h
      · exact .inl h
      · rw [Row.union_substT] at h
        exact h.elim (fun h => .inr (.inl h)) fun h =>
          (Row.modNames_substT σ _ x h).imp_right .inr
  | hnil hH =>
    intro σ _
    obtain rfl : _ = Row.none := funext fun n => propext ⟨fun h => hH n h, False.elim⟩
    rw [Flick.J.substT, Row.none_substT]; exact .hnil fun _ h => h
  | hcons hp _ _ hH ih₁ ih₂ =>
    intro σ hσ
    have := ih₁ σ (hσ.sub fun _ h => .inl h); rw [ctx_substT] at this
    exact .hcons (hp.substT σ) this (ih₂ σ (hσ.sub fun _ h => .inr h)) (Catches.substT σ hH)
  | hguard hp _ _ _ hH ih₁ ih₂ ih₃ =>
    intro σ hσ
    have g := ih₁ σ (hσ.sub fun _ h => .inl h); rw [ctx_substT] at g
    have b := ih₂ σ (hσ.sub fun _ h => .inr (.inl h)); rw [ctx_substT] at b
    exact .hguard (hp.substT σ) g b (ih₃ σ (hσ.sub fun _ h => .inr (.inr h))) (hH.substT σ)
  | @scope F _ _ r ε _ _ _ _ _ _ hn hF _ hφ' hφ hT ih =>
    intro σ hσ
    have h₁ := ih (liftT 1 σ) (hσ.lift 1)
    simp only [Flick.J.substT, List.map_cons, Scheme.mono_substT, Ty.substT, liftT] at h₁
    simp only [ite_true, Nat.zero_lt_one] at h₁
    rw [shift_comm, shift_comm', Facts.union_substT, Facts.up_comm, Ty.up_comm] at h₁
    refine .scope hn ?_ h₁ ?_ (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
    · rintro C s ⟨C₀, s₀, h₀, rfl, rfl⟩
      obtain ⟨rfl, hC⟩ := hF C₀ s₀ h₀
      refine ⟨by simp [Ty.substT, liftT], fun ⟨b, hb, hv⟩ => ?_⟩
      cases b with
      | v i =>
        cases i with
        | zero => exact hC hb
        | succ i =>
          simp only [Atom.substTy, liftT, show ¬ i + 1 < 1 by omega, ite_false] at hv
          exact Ty.up_avoid_v0 _ hv
      | r q => simp only [Atom.substTy, liftT] at hv; exact Ty.up_avoid_v0 _ hv
      | o => simp [Atom.substTy] at hv
    · have := Stage.le_substT (liftT 1 σ) hφ'
      have hd := Row.disch_substT (a := .v 0) (a' := .v 0) (r := r.substT (shiftV 1))
        (σ := liftT 1 σ) (fun x hx => by simpa [Atom.substTy, liftT, Ty.reach] using hx)
      rw [Row.up_comm] at hd
      simp only [Stage.substT, Row.union_substT, Row.scope_substT, Row.up_comm] at this
      refine Stage.le_rt_sub (r := Row.union (Row.scope (.tvar 0)) (Row.union
        ((r.substT σ).substT (shiftV 1)) ((Row.disch (.v 0) (r.substT (shiftV 1))).substT (liftT 1 σ))))
        (by simpa [Ty.substT, liftT, Stage.substT] using this) ?_
      rintro x (hx | hx | hx)
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (hd x hx))
  | inside hF _ hφ' ht hε hφ hT ih =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ ((.inl rfl))
    have hav := hσ.2.1 (.inr (.inl rfl))
    have h₁ := ih σ (hσ.sub fun _ h => .inr (.inr (.inr h)))
    rw [Facts.union_substT] at h₁
    refine .inside ?_ h₁ ?_ (fun h => ht ?_) ?_ (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
    · rintro C s ⟨C₀, s₀, h₀, rfl, rfl⟩
      obtain ⟨rfl, hC⟩ := hF C₀ s₀ h₀
      exact ⟨by simp [Ty.substT, hp], fun q ⟨b, hb, h'⟩ => by rw [hav b q h'] at hb; exact hC q hb⟩
    · have := Stage.le_substT σ hφ'
      simp only [Stage.substT, Row.union_substT, Row.scope_substT, Ty.substT, hp] at this
      refine Stage.le_rt_sub this ?_
      rintro x (hx | hx | hx)
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (Row.disch_substT (fun y hy => by
          simp only [Atom.substTy] at hy; rw [hp] at hy; exact hy) x hx))
    · obtain ⟨b, hb, h'⟩ := (Ty.reach_substT σ _ _).mp h
      rwa [hav b _ h'] at hb
    · intro h
      obtain ⟨b, hb, h', -⟩ := (Row.substT_reach σ _ (.r _)).mp h
      rw [hav b _ h'] at hb; exact hε hb
  | cap =>
    intro σ hσ
    have hp := hσ.1 _ rfl
    simp only [Flick.J.substT, Ty.substT, hp]; exact .cap
  | own =>
    intro σ hσ
    have hp := hσ.1 _ rfl
    simp only [Flick.J.substT, Ty.substT, hp]; exact .own
  | drec hc hk _ hn hT ih => exact Typ.drec_substT hc hk ih hn hT
  | dnil => intro _ _; exact .dnil
  | dcons _ _ ih₁ ih₂ => exact Typ.dcons_substT ih₁ ih₂
  | dproj _ hc hk hl hts hH hT ih => exact Typ.dproj_substT ih hc hk hl hts hH hT
  | glob hg hts hH hT => intro σ _; exact Typ.glob_substT hg hts hH hT σ
  | @perform E o c a b t T _ _ _ _ us hus hop hT =>
    intro σ _
    obtain ⟨ha, hb⟩ := S.op_inst_substT hop hus σ
    refine .perform (t := t.substT σ) (us := us.map (Ty.substT σ)) (by simpa using hus) hop ?_
    have := hT.substT σ
    split at this <;> split <;> simp_all [Ty.substT, Ty.isStage, Ty.tcon_substT]
  | hanil => intro _ _; exact .hanil
  | hatail hus hop _ _ ih₁ ih₂ =>
    intro σ hσ
    obtain ⟨ha, hb⟩ := S.op_inst_substT hop hus σ
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inl h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.substT_asStage, ha, hb] at h₁
    exact .hatail (by simpa using hus) hop h₁ (ih₂ σ (hσ.sub fun _ h => .inr h))
  | haabort hus hop _ _ ih₁ ih₂ =>
    intro σ hσ
    obtain ⟨ha, -⟩ := S.op_inst_substT hop hus σ
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inl h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.substT_asStage, ha] at h₁
    exact .haabort (by simpa using hus) hop h₁ (ih₂ σ (hσ.sub fun _ h => .inr h))
  | hactl hus hop _ _ ih₁ ih₂ =>
    intro σ hσ
    obtain ⟨ha, hb⟩ := S.op_inst_substT hop hus σ
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inl h)
    simp only [List.map_cons, Scheme.mono_substT, Flick.J.substT, Stage.use_substT,
      Stage.substT_asStage, Ty.substT, ha, hb] at h₁
    rw [Caps.substT_reach] at h₁
    exact .hactl (by simpa using hus) hop h₁ (ih₂ σ (hσ.sub fun _ h => .inr h))
  | hdl hus _ hn _ hψ _ hφ₀ hOb hc hφ hT ih₁ ih₂ ih₃ =>
    intro σ hσ
    have h₁ := ih₁ (liftT 1 σ) ((hσ.sub fun _ h => .inl h).lift 1)
    simp only [Flick.J.substT] at h₁
    rw [shift_comm, shift_comm', Facts.up_comm, Ty.up_comm] at h₁
    simp only [Ty.substS, Ty.substT, Ty.isStage, ite_true, Ty.substT_shift_comm, liftT,
      Nat.zero_lt_one, List.map_map, Function.comp_def, Ty.up_comm] at h₁
    have h₂ := ih₂ σ (hσ.sub fun _ h => .inr (.inl h))
    have h₃ := ih₃ σ (hσ.sub fun _ h => .inr (.inr h))
    simp only [Flick.J.substT, Stage.substT_rt, Row.substT_asRow] at h₂ h₃
    have h₀ := Stage.le_hBody_substT σ hφ₀
    rw [Row.substT_asRow, Row.substT_asRow] at h₀
    refine .hdl (by simpa using hus) (by simpa [List.map_map, Function.comp_def, Ty.substT] using h₁) hn h₂
      (by simpa only [Stage.use_substT, Stage.substT_asStage, Stage.substT_rt, Row.substT_asRow]
        using Stage.le_substT σ hψ) h₃ h₀ (by simpa [Row.single_substT] using hOb.substT σ)
      (hc.substT σ)
      (by simpa only [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ) (hT.substT σ)
  | hwith hus hℓ _ _ hψ _ hφ₀ hc hφ hT hat ih₁ ih₂ ih₃ =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inr (.inr (.inl h)))
    have h₂ := ih₂ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inl h))))
    have h₃ := ih₃ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inr h))))
    simp only [Flick.J.substT, Ty.substT, Stage.substT_rt, Row.substT_asRow, hp] at h₁ h₂ h₃
    exact .hwith (by simpa using hus) (by simp [hℓ, Ty.substT, Ty.isStage, Ty.tcon_substT]) h₁ h₂
      (by simpa_substT Stage.le_substT σ hψ) h₃
      (Stage.le_rt_sub (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ₀)
        (Row.hP_substT_asRow hp (hσ.2.2.1 (.inl rfl)) (hσ.2.2.2 (.inl rfl))))
      (hc.substT σ)
      (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
      (Stage.substT_svc_atm hp hat)
  | hctl hus hℓ _ _ hψ hop hc htl hE hk hno _ hφ₀ _ hl hcm hφ hT hat ih₁ ih₂ ih₃ ih₄ =>
    intro σ hσ
    subst hk
    obtain ⟨-, hb⟩ := S.op_inst_substT hop hus σ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inr (.inr (.inl h)))
    have h₂ := ih₂ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inl h))))
    have h₃ := ih₃ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inr (.inr
      (plug_has_of_nosite (by simp [Tm.Has]) h))))))
    have h₄ := ih₄ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inr (.inl h)))))
    simp only [Flick.J.substT, Ty.substT, Stage.substT_rt, Row.substT_asRow, hp] at h₁ h₂ h₃ h₄
    refine .hctl (by simpa using hus) (by simp [hℓ, Ty.substT, Ty.isStage, Ty.tcon_substT]) h₁ h₂ (by simpa_substT Stage.le_substT σ hψ) hop hc htl hE rfl hno h₃ ?_ ?_ (fun h => ?_) (hcm.substT σ)
      (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
      (Stage.substT_svc_atm hp hat)
    · exact Stage.le_rt_sub (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ₀)
        (Row.hP_substT_asRow hp (hσ.2.2.1 (.inl rfl)) (hσ.2.2.2 (.inl rfl)))
    · split at h₄ <;> rename_i htl' <;>
        simpa [htl', Stage.use, Stage.substT, Row.union_substT, Row.ofCaps_substT,
          Ty.reach_caps, Ty.substT, hp, hb, Row.substT_asRow] using h₄
    · obtain ⟨C', hl₁, hl₂⟩ := hl h
      exact ⟨C'.substT σ, by simp [hl₁, Ty.substT, Ty.isStage, hb], ⟨_, hl₂, by simp [Atom.substTy, hp]⟩⟩
  | hkeep hus hℓ _ _ hφ₀ hc hle hφ hT ih₁ ih₂ =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inr (.inr (.inl h)))
    have h₂ := ih₂ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inl h))))
    simp only [Flick.J.substT, Ty.substT, hp] at h₁ h₂
    exact .hkeep (by simpa using hus) (by simp [hℓ, Ty.substT, Ty.isStage, Ty.tcon_substT]) h₁ h₂
      (Stage.le_rt_sub (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ₀)
        (Row.hP_substT hp (hσ.2.2.1 (.inl rfl)) (hσ.2.2.2 (.inl rfl))
          (fun _ => Sig.answers_substT σ) (Sig.answers_all_substT σ)))
      (hc.substR σ)
      (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hle) (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | hkarm hus hℓ _ hop hE hk hno _ hφ₀ hc _ hle hφ hT ih₁ ih₂ ih₃ =>
    intro σ hσ
    subst hk
    obtain ⟨-, hb⟩ := S.op_inst_substT hop hus σ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inr (.inr (.inl h)))
    have h₃ := ih₂ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inr (.inl
      (plug_has_of_nosite (by simp [Tm.Has]) h))))))
    have h₄ := ih₃ σ (hσ.sub fun _ h => .inr (.inr (.inr (.inl h))))
    simp only [Flick.J.substT, Ty.substT, Stage.substT_rt, Row.substT_asRow, hp, hb] at h₁ h₃ h₄
    exact .hkarm (by simpa using hus) (by simp [hℓ, Ty.substT, Ty.isStage, Ty.tcon_substT]) h₁ hop hE rfl hno h₃
      (Stage.le_rt_sub (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ₀)
        (Row.hP_substT hp (hσ.2.2.1 (.inl rfl)) (hσ.2.2.2 (.inl rfl))
          (fun _ => Sig.answers_substT σ) (Sig.answers_all_substT σ)))
      (hc.substR σ) h₄
      (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hle) (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | hres hℓ _ hA ha _ hl hcp hφ hT ih₁ ih₂ =>
    intro σ hσ
    subst ha
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih₁ σ (hσ.sub fun _ h => .inr (.inr (.inr h)))
    have h₂ := ih₂ σ (hσ.sub fun s h => by
      rcases plug_has_iff.mp h with h | h
      · exact .inr (.inr (.inl (plug_has_iff.mpr (.inl h))))
      · simp only [Tm.Has] at h; rcases h with h | h
        · subst h; exact .inr (.inl rfl)
        · exact h.elim)
    simp only [Flick.J.substT, Stage.use_substT] at h₁ h₂
    simp only [Stage.substT_rt, Row.substT_asRow, Ty.reach_caps, Ty.substT, hp] at h₁ h₂
    exact .hres (by simp [hℓ, Ty.substT, Ty.isStage] <;> rfl) h₁ hA rfl h₂ (by rw [List.getElem?_map, hl]; rfl)
      (by exact ⟨.r _, hcp, by simp only [Atom.substTy]; rw [hp]; rfl⟩) (by simpa_substT Stage.le_substT σ hφ) (hT.substT σ)
  | hdone _ ih =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih σ (hσ.sub fun _ h => .inr (.inr h))
    simp only [Flick.J.substT, Stage.use_substT, Ty.reach_caps, Ty.substT, hp] at h₁
    exact .hdone h₁
  | unw hℓ _ hφ ih =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ (.inr (.inl rfl))
    have h₁ := ih σ (hσ.sub fun _ h => .inr (.inr h))
    simp only [Flick.J.substT, Stage.use_substT] at h₁
    simp only [Stage.substT_rt, Row.substT_asRow, Ty.reach_caps, Ty.substT, hp] at h₁
    exact .unw (by simp [hℓ, Ty.substT, Ty.isStage] <;> rfl) h₁ (by simpa [Stage.substT_rt, Row.substT_asRow] using Stage.le_substT σ hφ)
  | kont hl hC hT =>
    intro σ hσ
    have hp : σ (.r _) = .rg _ := hσ.1 _ rfl
    exact .kont (by simp [hl, Ty.substT]) ⟨_, hC, by simp [Atom.substTy, hp]⟩ (hT.substT σ)

end Flick
