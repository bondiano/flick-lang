import Formal.Equiv.SubstRename

/-!
# Contextual equivalence: renaming related terms

Renaming the free variables of two related terms keeps them related (`Sim.rename`).
-/

namespace Flick.Equiv

open Flick.Elab (All2)

variable {W : World}

theorem Sim.rename {x : Pos} {a b : Tm} (h : Sim W x a b) :
    ∀ ξ : Nat → Nat, Sim W x (a.rename ξ) (b.rename ξ) := by
  induction h with
  | dropA hb _ ih =>
    intro ξ; subst hb; simp only [Tm.rename]; exact .dropA (rename_up _ _) (ih ξ)
  | dropB hn hb _ ih =>
    intro ξ; subst hb; simp only [Tm.rename]; exact .dropB hn (rename_up _ _) (ih ξ)
  | dropC hb hn _ ih =>
    intro ξ; subst hb; simp only [Tm.rename]; exact .dropC (rename_up _ _) (Tm.NoIns.rename ξ hn) (ih ξ)
  | forceC hn _ ih => intro ξ; exact .forceC (Tm.NoIns.rename ξ hn) (ih ξ)
  | bornA hB hv hv' _ ih =>
    intro ξ; simp only [Tm.rename, liftR]; exact .bornA hB hv.rename hv'.rename (ih ξ)
  | bornB hB hv hv' _ ih =>
    intro ξ; simp only [Tm.rename, liftR]; exact .bornB hB hv.rename hv'.rename (ih ξ)
  | bornS hB hl hc hs =>
    intro ξ; rw [hs.rename hc]; exact .bornS hB hl hc hs
  | bornV hB hl hc hc' hn =>
    intro ξ; simp only [Tm.rename]; rw [hc.rename, hc'.rename]; exact .bornV hB hl hc hc' hn
  | dead hB hn => intro ξ; exact .dead hB (Tm.NoIns.rename ξ hn)
  | hloc hB hH => intro _; exact .hloc hB hH
  | o4A hB hf hbr hpe hpe' _ _ hne hnb hE ihe ihb =>
    subst hf hbr; intro ξ; simp only [Tm.rename]
    exact .o4A hB (by simp only [rename_up2]) (rot_rename _ _)
      (hpe.rename ξ) (hpe'.rename ξ) (ihe ξ) (ihb _) (Tm.NoIns.rename ξ hne) (Tm.NoIns.rename _ hnb) hE
  | o4B hB hbr hf' hpe hpe' _ _ hne hnb hE ihe ihb =>
    subst hbr hf'; intro ξ; simp only [Tm.rename]
    exact .o4B hB (rot_rename _ _) (by simp only [rename_up2])
      (hpe.rename ξ) (hpe'.rename ξ) (ihe ξ) (ihb _) (Tm.NoIns.rename ξ hne) (Tm.NoIns.rename _ hnb) hE
  | o4Fix1 hB hr hf hf' hcl hpe he _ hnb _ ihb =>
    subst hf hf'; intro ξ; simp only [Tm.rename]
    exact .o4Fix1 hB hr (by rw [rename_up2, hcl.rename]) (subst_loc_rename2 _ _ _)
      hcl hpe he (ihb _) (Tm.NoIns.rename _ hnb)
  | o4Fix2 hB hl hf hf' hcl hpe he _ hne hnb _ ihb =>
    subst hf hf'; intro ξ; simp only [Tm.rename]
    exact .o4Fix2 hB hl (subst_loc_rename2 _ _ _) (by rw [rename_up2, hcl.rename])
      hcl hpe he (ihb _) hne (Tm.NoIns.rename _ hnb)
  | o4Alloc1 hB hr hs' hcl hpe he _ hnc _ ihc =>
    subst hs'; intro ξ; simp only [Tm.rename, hcl.rename]
    exact .o4Alloc1 hB hr (subst_loc_rename _ _ _) hcl hpe he (ihc _) (Tm.NoIns.rename _ hnc)
  | o4AllocR hB hl hs hcl hpe he _ _ ihc =>
    subst hs; intro ξ; simp only [Tm.rename, hcl.rename]
    exact .o4AllocR hB hl (subst_loc_rename _ _ _) hcl hpe he (ihc _)
  | o4Bind hB _ ih =>
    intro ξ; simp only [Tm.rename]
    refine .o4Bind hB ?_
    rw [← subst_loc_rename]; exact ih ξ
  | o4Settle hB hH hhl hce hct hpt =>
    intro ξ; simp only [Tm.rename]; rw [hct.rename]
    exact .o4Settle hB hH hhl hce hct hpt
  | doneF hB hd hv' hc' hn =>
    intro ξ; simp only [Tm.rename]; rw [hc'.rename]; exact .doneF hB hd hv' hc' hn
  | doneR hB hd hv hc =>
    intro ξ; simp only [Tm.rename]; rw [hc.rename]; exact .doneR hB hd hv hc
  | againF1 hB hc _ hev hev' _ hσn hσv hσv' ihe ihσ =>
    intro ξ; simp only [Tm.rename, subForce_rename, subVar_rename]
    exact .againF1 hB hc (fun y hy => ihe y hy ξ) (varVal_rename hev ξ) (varVal_rename hev' ξ)
      (fun i y hy => ihσ i y hy ξ) (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | againF2 hx hB hl _ hc _ hσn hσv hσv' iht ihσ =>
    intro ξ; simp only [Tm.rename, subForce_rename, subVar_rename]
    exact .againF2 hx hB hl (iht ξ) hc (fun i y hy => ihσ i y hy ξ)
      (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | againF3 hB hd hv hv' hcv hcv' hnv' _ hc _ hσn hσv hσv' ihv ihσ =>
    intro ξ; simp only [Tm.rename, hcv.rename, hcv'.rename, subForce_rename, subVar_rename]
    exact .againF3 hB hd hv hv' hcv hcv' hnv' (by simpa [hcv.rename, hcv'.rename] using ihv ξ) hc
      (fun i y hy => ihσ i y hy ξ) (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | againR1 hB hc _ hev hev' _ hσn hσv hσv' ihe ihσ =>
    intro ξ; simp only [Tm.rename, subForce_rename, subVar_rename]
    exact .againR1 hB hc (fun y hy => ihe y hy ξ) (varVal_rename hev ξ) (varVal_rename hev' ξ)
      (fun i y hy => ihσ i y hy ξ) (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | againR2 hx hB hl _ hc _ hσn hσv hσv' iht ihσ =>
    intro ξ; simp only [Tm.rename, subForce_rename, subVar_rename]
    exact .againR2 hx hB hl (iht ξ) hc (fun i y hy => ihσ i y hy ξ)
      (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | againR3 hB hd hv hv' hcv hcv' hnv' _ hc _ hσn hσv hσv' ihv ihσ =>
    intro ξ; simp only [Tm.rename, hcv.rename, hcv'.rename, subForce_rename, subVar_rename]
    exact .againR3 hB hd hv hv' hcv hcv' hnv' (by simpa [hcv.rename, hcv'.rename] using ihv ξ) hc
      (fun i y hy => ihσ i y hy ξ) (fun i => Tm.NoIns.rename ξ (hσn i))
      (fun i => varVal_rename (hσv i) ξ) (fun i => varVal_rename (hσv' i) ξ)
  | letRaise hB hv hv' _ ih =>
    intro ξ; simp only [Tm.rename]; exact .letRaise hB hv.rename hv'.rename (ih ξ)
  | letUnw hB hl _ ih =>
    intro ξ; simp only [Tm.rename]; exact .letUnw hB hl (ih ξ)
  | letTodo hB =>
    intro ξ; simp only [Tm.rename]; exact .letTodo hB
  | appK hs _ _ ih₁ ih₂ => intro ξ; exact .appK (hs.rename ξ) (ih₁ ξ) (ih₂ ξ)
  | appV hv hv' _ _ ih₁ ih₂ => intro ξ; exact .appV hv.rename hv'.rename (ih₁ ξ) (ih₂ ξ)
  | rconsK hs _ _ ih₁ ih₂ => intro ξ; exact .rconsK (hs.rename ξ) (ih₁ ξ) (ih₂ ξ)
  | rconsV hv hv' _ _ ih₁ ih₂ => intro ξ; exact .rconsV hv.rename hv'.rename (ih₁ ξ) (ih₂ ξ)
  | updK hs _ _ ih₁ ih₂ => intro ξ; exact .updK (hs.rename ξ) (ih₁ ξ) (ih₂ ξ)
  | updV hv hv' _ _ ih₁ ih₂ => intro ξ; exact .updV hv.rename hv'.rename (ih₁ ξ) (ih₂ ξ)
  | etaA hB hE hb hf hf' _ hn ih =>
    subst hb; intro ξ; simp only [Tm.rename]
    exact .etaA hB hE (by rw [rename_up]; rfl) (varVal_rename hf ξ) (varVal_rename hf' ξ) (ih ξ)
      (Tm.NoIns.rename ξ hn)
  | etaC hB hE hb hf hf' _ hn ih =>
    subst hb; intro ξ; simp only [Tm.rename]
    exact .etaC hB hE (by rw [rename_up]; rfl) (varVal_rename hf ξ) (varVal_rename hf' ξ) (ih ξ)
      (Tm.NoIns.rename ξ hn)
  | aconsD hd hn _ ih =>
    intro ξ; simp only [Tm.rename]
    exact .aconsD (hd.imp (·.rename _) (·.rename _)) (Tm.NoIns.rename _ hn) (ih ξ)
  | globA hB hE hg hc hv hv' hn _ ih =>
    intro ξ; simp only [Tm.rename]
    exact .globA hB hE hg hc hv hv'.rename (Tm.NoIns.rename ξ hn)
      (by simpa [(hv.closed hc).rename] using ih ξ)
  | globC hB hE hg hc hv hv' hn _ ih =>
    intro ξ; simp only [Tm.rename]
    exact .globC hB hE hg hc hv.rename hv' hn (by simpa [(hv'.closed hc).rename] using ih ξ)
  | betaA hB hE ha hv _ hr ih =>
    intro ξ; simp only [Tm.rename]
    have h := ih ξ; rw [subst_inst_rename] at h
    exact .betaA hB hE (varVal_rename ha ξ) hv.rename h
      (by rw [← subst_inst_rename]; exact hr.rename)
  | betaC hB hE ha hv hb hn _ hr ih =>
    intro ξ; simp only [Tm.rename]
    have h := ih ξ; rw [subst_inst_rename] at h
    exact .betaC hB hE (varVal_rename ha ξ) hv.rename (Tm.NoIns.rename _ hb) (Tm.NoIns.rename ξ hn) h
      (by rw [← subst_inst_rename]; exact hr.rename)
  | @etaRA _ _ _ f _ _ hB hE ha hf hl _ hn ih =>
    subst hl; intro ξ; simp only [Tm.rename]
    have h := ih (liftR 1 ξ); rw [body_inst_rename] at h
    exact .etaRA (f := f.rename ξ) hB hE (varVal_rename ha ξ) (by subst hf; rfl) (by rw [rename_up]; rfl) h
      (Tm.NoIns.rename _ hn)
  | @etaRC _ _ _ f _ _ hB hE ha hf hr _ hb hn ih =>
    subst hr; intro ξ; simp only [Tm.rename]
    have h := ih (liftR 1 ξ); rw [body_inst_rename] at h
    exact .etaRC (f := f.rename ξ) hB hE (varVal_rename ha ξ) (by subst hf; rfl) (by rw [rename_up]; rfl) h
      (Tm.NoIns.rename _ hb) (Tm.NoIns.rename ξ hn)
  | projA hB hE hw hv hv' _ ih =>
    intro ξ; simp only [Tm.rename]
    exact .projA hB hE (Tm.field_rename ξ hw) (hv.rename ξ) hv'.rename (ih ξ)
  | projC hB hE hw hv hv' hn _ ih =>
    intro ξ; simp only [Tm.rename]
    exact .projC hB hE (Tm.field_rename ξ hw) (hv.rename ξ) hv'.rename (Tm.NoIns.rename ξ hn) (ih ξ)
  | _ =>
    intro ξ; simp only [Tm.rename]
    constructor! <;> first | assumption | exact Tm.NoIns.rename _ ‹_› | apply_assumption

end Flick.Equiv
