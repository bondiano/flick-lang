import Formal.Elab.Quant.Subst

/-!
# Dictionary substitution, plainness, normalization soundness, and plain embeddings
-/

namespace Flick.Elab

/-! ### Capture-avoiding dictionary renaming and substitution -/

theorem QDict.ren_ren (d : QDict) (ξ ζ : Nat → Nat) :
    (d.ren ξ).ren ζ = d.ren (fun k => ζ (ξ k)) := by
  induction d generalizing ξ ζ with
  | var k => rfl
  | slot d i ih => simp only [QDict.ren, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [QDict.ren, ih₁, ih₂]
  | lam n b ih =>
    simp only [QDict.ren, ih]
    congr 2
    funext k
    exact liftN_comp n ξ ζ k

theorem liftD_liftN (n : Nat) (ξ : Nat → Nat) (ρ : Nat → QDict) (k : Nat) :
    liftD n ρ (liftN n ξ k) = liftD n (fun m => ρ (ξ m)) k := by
  simp only [liftN, liftD]
  split
  · simp [*]
  · rw [ite_eq_right (by omega)]; congr 2; omega

theorem QDict.subst_ren (d : QDict) (ξ : Nat → Nat) (ρ : Nat → QDict) :
    (d.ren ξ).subst ρ = d.subst (fun k => ρ (ξ k)) := by
  induction d generalizing ξ ρ with
  | var k => rfl
  | slot d i ih => simp only [QDict.ren, QDict.subst, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [QDict.ren, QDict.subst, ih₁, ih₂]
  | lam n b ih =>
    simp only [QDict.ren, QDict.subst, ih]
    congr 2
    funext k
    exact liftD_liftN n ξ ρ k

theorem QDict.ren_subst (d : QDict) (ρ : Nat → QDict) (ξ : Nat → Nat) :
    (d.subst ρ).ren ξ = d.subst (fun k => (ρ k).ren ξ) := by
  induction d generalizing ρ ξ with
  | var k => rfl
  | slot d i ih => simp only [QDict.ren, QDict.subst, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [QDict.ren, QDict.subst, ih₁, ih₂]
  | lam n b ih =>
    simp only [QDict.ren, QDict.subst, ih]
    congr 2
    funext k
    simp only [liftD]
    split
    · simp [QDict.ren, liftN, *]
    · rw [QDict.ren_ren, QDict.ren_ren]
      congr 1
      funext m
      simp [liftN, show ¬ (m + n < n) by omega]

theorem liftD_var (n : Nat) : liftD n .var = .var := by
  funext k
  simp only [liftD, QDict.ren]
  split
  · rfl
  · congr 1; omega

theorem QDict.subst_id (d : QDict) : d.subst .var = d := by
  induction d with
  | var k => rfl
  | slot d i ih => simp only [QDict.subst, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [QDict.subst, ih₁, ih₂]
  | lam n b ih => simp only [QDict.subst, liftD_var, ih]

theorem liftD_comp (n : Nat) (ρ₁ ρ₂ : Nat → QDict) (k : Nat) :
    (liftD n ρ₁ k).subst (liftD n ρ₂) = liftD n (fun m => (ρ₁ m).subst ρ₂) k := by
  simp only [liftD]
  split
  · simp [QDict.subst, liftD, *]
  · rw [QDict.subst_ren, QDict.ren_subst]
    congr 1
    funext m
    simp [liftD, show ¬ (m + n < n) by omega]

theorem QDict.subst_comp (d : QDict) (ρ₁ ρ₂ : Nat → QDict) :
    (d.subst ρ₁).subst ρ₂ = d.subst (fun k => (ρ₁ k).subst ρ₂) := by
  induction d generalizing ρ₁ ρ₂ with
  | var k => rfl
  | slot d i ih => simp only [QDict.subst, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [QDict.subst, ih₁, ih₂]
  | lam n b ih =>
    simp only [QDict.subst, ih]
    congr 2
    funext k
    exact liftD_comp n ρ₁ ρ₂ k

theorem QDict.subst_agree {d : QDict} {ρ₁ ρ₂ : Nat → QDict}
    (h : ∀ k, d.Occ k → ρ₁ k = ρ₂ k) : d.subst ρ₁ = d.subst ρ₂ := by
  induction d generalizing ρ₁ ρ₂ with
  | var k => exact h k rfl
  | slot d i ih => simp only [QDict.subst]; exact congrArg (·.slot i) (ih h)
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ =>
    simp only [QDict.subst]
    rw [ih₁ fun k hk => h k (.inl hk), ih₂ fun k hk => h k (.inr hk)]
  | lam n b ih =>
    simp only [QDict.subst]
    congr 1
    refine ih fun k hk => ?_
    simp only [liftD]
    split
    · rfl
    · rw [h (k - n) (by rwa [QDict.Occ, Nat.sub_add_cancel (by omega)])]

/-- **Capture-avoiding dictionary β-substitution lemma**:
substituting `ρ` under `es.length` lambda binders (`liftD`) and then instantiating those
binders with `es` (`dinst`) equals `appendD es ρ`. -/
theorem QDict.subst_liftD_dinst (b : QDict) (es : List QDict) (ρ : Nat → QDict) :
    (b.subst (liftD es.length ρ)).subst (dinst es) = b.subst (appendD es ρ) := by
  rw [QDict.subst_comp]
  congr 1
  funext k
  simp only [liftD, appendD]
  split
  · rename_i hk
    simp [QDict.subst, dinst, hk]
  · rename_i hk
    rw [QDict.subst_ren]
    have hfun : (fun m => dinst es (m + es.length)) = .var := by
      funext m
      simp only [dinst, show ¬ (m + es.length < es.length) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hfun, QDict.subst_id]

theorem qapps_subst (ρ : Nat → QDict) (f : QDict) (ds : List QDict) :
    (qapps f ds).subst ρ = qapps (f.subst ρ) (ds.map (·.subst ρ)) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => exact ih (.ap f d)

theorem QPath.eval_subst (ρ : Nat → QDict) (p : QPath) (es : List QDict) :
    (p.eval es).subst ρ = (p.subst ρ).eval (es.map (·.subst ρ)) := by
  induction p generalizing es with
  | base d i n => simp only [QPath.eval, QPath.subst, qapps_subst, QDict.subst]
  | super p i ih => simp only [QPath.eval, QPath.subst, QDict.subst, ih]
  | quant p i n₁ n₂ ih =>
    simp only [QPath.eval, QPath.subst, qapps_subst, QDict.subst, List.map_take, List.map_drop, ih]

theorem bvars_subst_dinst (es : List QDict) :
    ∀ (off count : Nat), off + count ≤ es.length →
      (bvars off count).map (QDict.subst (dinst es)) = (es.drop off).take count := by
  intro off count
  induction count generalizing off with
  | zero => intro _; simp [bvars]
  | succ count ih =>
    intro hle
    have hrange : List.range (count + 1) = 0 :: (List.range count).map (· + 1) := by
      simpa using List.range_succ_eq_map (n := count)
    simp only [bvars, hrange, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    have hhead : (QDict.var off).subst (dinst es) = es[off]'(by omega) := by
      simp [QDict.subst, dinst, show off < es.length by omega]
    have htail : (List.range count).map (fun x => (QDict.var (off + (x + 1))).subst (dinst es)) =
        (bvars (off + 1) count).map (QDict.subst (dinst es)) := by
      simp only [bvars, List.map_map, Function.comp_def]
      refine List.map_congr_left fun x _ => ?_
      congr 2; omega
    rw [hhead, htail, ih (off + 1) (by omega)]
    conv => rhs; rw [List.drop_eq_getElem_cons (by omega)]
    rfl

theorem QPath.subst_shift_dinst (p : QPath) (es : List QDict) (h : es.length = p.arity) :
    (p.subst (fun k => .var (k + p.arity))).subst (dinst es) = p := by
  induction p with
  | base d i n =>
    simp only [QPath.subst, QPath.arity] at h ⊢
    congr 1
    rw [QDict.subst_comp]
    have hfun : (fun k => (QDict.var (k + n)).subst (dinst es)) = .var := by
      funext k
      simp [QDict.subst, dinst, h, show ¬ (k + n < n) by omega]
    rw [hfun, QDict.subst_id]
  | super p i ih =>
    simp only [QPath.subst, QPath.arity] at h ⊢
    rw [ih h]
  | quant p i n₁ n₂ ih =>
    simp only [QPath.subst, QPath.arity] at h ⊢
    -- Directly prove inner `p` helper for arbitrary shift `s`
    suffices ∀ (q : QPath) (s : Nat), es.length = s →
        (q.subst (fun k => .var (k + s))).subst (dinst es) = q from
      congrArg (fun r => QPath.quant r i n₁ n₂) (this p (n₁ + n₂) h)
    intro q s hs
    induction q with
    | base d' i' n' =>
      simp only [QPath.subst]
      congr 1
      rw [QDict.subst_comp]
      have hfun : (fun k => (QDict.var (k + s)).subst (dinst es)) = .var := by
        funext k
        simp [QDict.subst, dinst, hs, show ¬ (k + s < s) by omega]
      rw [hfun, QDict.subst_id]
    | super q' i' ih' => simp only [QPath.subst, ih']
    | quant q' i' a b ih' => simp only [QPath.subst, ih']

theorem QDict.Plain.qapps {f : QDict} {ds : List QDict}
    (hf : f.Plain) (hds : ∀ d ∈ ds, d.Plain) : (qapps f ds).Plain := by
  induction ds generalizing f with
  | nil => exact hf
  | cons d ds ih =>
    exact ih ⟨hf, hds d List.mem_cons_self⟩ fun x hx => hds x (List.mem_cons_of_mem _ hx)

theorem QDict.Plain.subst {d : QDict} {ρ : Nat → QDict}
    (hd : d.Plain) (hρ : ∀ k, (ρ k).Plain) : (d.subst ρ).Plain := by
  induction d with
  | var k => exact hρ k
  | slot d i ih => exact ih hd
  | inst _ | strct _ _ | prim _ _ => trivial
  | ap d e ih₁ ih₂ => exact ⟨ih₁ hd.1, ih₂ hd.2⟩
  | lam _ _ => exact hd.elim

theorem QPath.Plain.subst {p : QPath} {ρ : Nat → QDict}
    (hp : p.Plain) (hρ : ∀ k, (ρ k).Plain) : (p.subst ρ).Plain := by
  induction p with
  | base d _ _ => exact QDict.Plain.subst hp hρ
  | super _ _ ih => exact ih hp
  | quant _ _ _ _ ih => exact ih hp

theorem QPath.Plain.eval {p : QPath} {es : List QDict}
    (hp : p.Plain) (hes : ∀ e ∈ es, e.Plain) : (p.eval es).Plain := by
  induction p generalizing es with
  | base d _ _ => exact QDict.Plain.qapps hp hes
  | super _ _ ih => exact ih hp hes
  | quant _ _ n₁ _ ih =>
    exact QDict.Plain.qapps (ih hp fun e he => hes e (List.mem_of_mem_take he))
      fun e he => hes e (List.mem_of_mem_drop he)

theorem bvars_plain (off count : Nat) : ∀ d ∈ bvars off count, d.Plain := by
  intro d hd
  simp only [bvars, List.mem_map] at hd
  obtain ⟨_, _, rfl⟩ := hd
  trivial

theorem Dict.toQDict_plain (d : Dict) : d.toQDict.Plain := by
  induction d with
  | var _ | inst _ | strct _ _ | prim _ _ => trivial
  | slot _ _ ih => exact ih
  | ap _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

theorem QClo.plain {P : QProg} {Δ : List Cn} {d : QDict} {Q : Cn}
    (h : QClo P Δ d Q) : d.Plain := by
  induction h with
  | given _ => trivial
  | super _ _ ih => exact ih

theorem QCloQ.plain {P : QProg} {Δ : List Cn} {p : QPath} {qs : QSpec}
    (h : QCloQ P Δ p qs) : p.Plain := by
  induction h with
  | ofPlain hc _ => exact hc.plain
  | plainSuper _ _ ih => exact ih
  | quantSuper _ _ ih => exact ih

theorem QEnt.plain {P : QProg} {Δ qs : List Cn} {ds : List QDict}
    (h : QEnt P Δ qs ds) : ∀ d ∈ ds, d.Plain := by
  induction h with
  | nil => intro _ hd; cases hd
  | cons _ _ ih₁ ih₂ =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ih₁ d List.mem_cons_self
    · exact ih₂ d hd
  | given hc _ =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · exact hc.plain
    · cases hd
  | qgiven hcq _ _ ih =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · exact hcq.plain.eval ih
    · cases hd
  | prim _ _ =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · trivial
    · cases hd
  | strct _ _ _ ih =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · exact QDict.Plain.qapps trivial ih
    · cases hd
  | inst _ _ _ ih =>
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · exact QDict.Plain.qapps trivial ih
    · cases hd

/-- Applying the explicit `QDict.lam` representation `p.toLam` to closed premise derivations `es`
is `QEqv`-equivalent to direct evaluation `p.eval es`. -/
theorem QPath.toLam_eqv {P : QProg} {p : QPath} (hp : p.Plain) {qs : List Cn} {es : List QDict}
    (hlen : es.length = p.arity) (hes : QEnt P [] qs es) :
    QEqv P (qapps p.toLam es) (p.eval es) := by
  have hbodyPlain : ((p.subst fun k => .var (k + p.arity)).eval (bvars 0 p.arity)).Plain :=
    (QPath.Plain.subst (ρ := fun k => .var (k + p.arity)) hp fun _ => trivial).eval
      (bvars_plain 0 p.arity)
  have hbeta := QEqv.beta (P := P) (n := p.arity) hbodyPlain hlen hes
  rw [QPath.eval_subst, QPath.subst_shift_dinst p es hlen] at hbeta
  have hbvars : (bvars 0 p.arity).map (QDict.subst (dinst es)) = es := by
    have := bvars_subst_dinst es 0 p.arity (by omega)
    simpa [← hlen] using this
  rwa [hbvars] at hbeta

/-! ### `QEqv` derived rules and `QRed` soundness -/

theorem QEqv.apps {P : QProg} {f g : QDict} {ds es : List QDict}
    (hf : QEqv P f g) (h : All2 (QEqv P) ds es) : QEqv P (qapps f ds) (qapps g es) := by
  induction h generalizing f g with
  | nil => exact hf
  | cons hd _ ih => exact ih (.ap hf hd)

theorem QEqv.apps_left {P : QProg} {f g : QDict} (hf : QEqv P f g) (es : List QDict) :
    QEqv P (qapps f es) (qapps g es) := by
  induction es generalizing f g with
  | nil => exact hf
  | cons e es ih => exact ih (.ap hf .refl)

/-- Single-step normalization is sound with respect to semantic dictionary equivalence `QEqv`. -/
theorem QRed.toQEqv {P : QProg} {d e : QDict} (h : QRed P d e) : QEqv P d e := by
  induction h with
  | beta hpl hlen hes => exact .beta hpl hlen hes
  | instSlot hI hsl hpl hds => exact .instSlot hI hsl hpl hds
  | quantInstSlot hI hsl hpl hds hlen hes => exact .quantInstSlot hI hsl hpl hds hlen hes
  | strctSlot hC hS hf hds => exact .strctSlot hC hS hf hds
  | slot _ ih => exact .slot ih
  | apL _ ih => exact .ap ih .refl
  | apR _ ih => exact .ap .refl ih

/-- Multi-step normalization is sound with respect to `QEqv`. -/
theorem QRedStar.toQEqv {P : QProg} {d e : QDict} (h : QRedStar P d e) : QEqv P d e := by
  induction h with
  | refl => exact .refl
  | step r _ ih => exact .trans r.toQEqv ih

theorem QRedStar.trans {P : QProg} {a b c : QDict}
    (h₁ : QRedStar P a b) (h₂ : QRedStar P b c) : QRedStar P a c := by
  induction h₁ with
  | refl => exact h₂
  | step r _ ih => exact .step r (ih h₂)

/-! ### Embedding plain `Dict`/`Clo`/`Ent`/`Eqv` into `QDict`/`QClo`/`QEnt`/`QEqv` -/

theorem Dict.toQDict_apps (f : Dict) (ds : List Dict) :
    (apps f ds).toQDict = qapps f.toQDict (ds.map Dict.toQDict) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => exact ih (.ap f d)

theorem Dict.toQDict_subst (d : Dict) (ρ : Nat → Dict) :
    (d.subst ρ).toQDict = d.toQDict.subst (fun k => (ρ k).toQDict) := by
  induction d with
  | var k => rfl
  | slot d i ih => simp only [Dict.subst, Dict.toQDict, QDict.subst, ih]
  | inst I => rfl
  | strct C τ => rfl
  | prim p q => rfl
  | ap d e ih₁ ih₂ => simp only [Dict.subst, Dict.toQDict, QDict.subst, ih₁, ih₂]

theorem Prog.toQProg_plainSuper (P : Prog) (Q : Cn) (i : Nat) :
    P.toQProg.plainSuper Q i = P.super Q i := by
  simp only [QProg.plainSuper, Prog.super, Prog.toQProg, List.getElem?_map]
  cases (P.supers Q.cls)[i]? <;> rfl

theorem Prog.toQProg_quantSuper (P : Prog) (Q : Cn) (i : Nat) :
    P.toQProg.quantSuper Q i = none := by
  simp only [QProg.quantSuper, Prog.toQProg, List.getElem?_map]
  cases (P.supers Q.cls)[i]? <;> rfl

theorem Prog.toQProg_serves (P : Prog) (Q H : Cn) :
    QServes P.toQProg Q H ↔ Cn.Serves P Q H := Iff.rfl

theorem Clo.toQClo {P : Prog} {Δ : List Cn} {d : Dict} {Q : Cn} (h : Clo P Δ d Q) :
    QClo P.toQProg Δ d.toQDict Q := by
  induction h with
  | given hk => exact .given hk
  | super _ hs ih => exact .super ih (by rw [Prog.toQProg_plainSuper]; exact hs)

theorem Ent.toQEnt {P : Prog} {Δ qs : List Cn} {ds : List Dict} (h : Ent P Δ qs ds) :
    QEnt P.toQProg Δ qs (ds.map Dict.toQDict) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂
  | given hc => exact .given hc.toQClo (.refl _)
  | prim h₁ h₂ => exact .prim h₁ h₂
  | strct h₁ h₂ _ ih =>
    simpa [Dict.toQDict_apps, Dict.toQDict] using QEnt.strct (P := P.toQProg) h₁ h₂ ih
  | @inst Q I ins σ ds h₁ h₂ _ ih =>
    have hI : P.toQProg.insts I = some ins.toQInst := by simp [Prog.toQProg, h₁]
    simpa [Dict.toQDict_apps, Dict.toQDict, Inst.toQInst] using QEnt.inst hI h₂ ih

theorem Eqv.toQEqv {P : Prog} {d e : Dict} (h : Eqv P d e) :
    QEqv P.toQProg d.toQDict e.toQDict := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | slot _ ih => exact .slot ih
  | ap _ _ ih₁ ih₂ => exact .ap ih₁ ih₂
  | @instSlot I ins i s σ ds hI hsl hds =>
    have hI' : P.toQProg.insts I = some ins.toQInst := by simp [Prog.toQProg, hI]
    have hsl' : ins.toQInst.slots[i]? = some s.toQDict := by simp [Inst.toQInst, hsl]
    have hq := QEqv.instSlot hI' hsl' s.toQDict_plain hds.toQEnt
    simp only [Dict.toQDict, Dict.toQDict_apps, Dict.toQDict_subst] at hq ⊢
    have hfun : (fun k => (args ds k).toQDict) = argsQ (ds.map Dict.toQDict) := by
      funext k
      simp only [args, argsQ]
      cases hk : ds[k]? with
      | none =>
        have : (ds.map Dict.toQDict)[k]? = none := by simp [hk]
        simp [List.getD_eq_getElem?_getD, hk, this, Dict.toQDict]
      | some d =>
        have : (ds.map Dict.toQDict)[k]? = some d.toQDict := by simp [hk]
        simp [List.getD_eq_getElem?_getD, hk, this]
    rwa [hfun]
  | @strctSlot C τ ts i S ds hC hS hf hds =>
    have hS' : (P.toQProg.supers C)[i]? = some (.plain S) := by simp [Prog.toQProg, hS]
    have hq := QEqv.strctSlot (P := P.toQProg) hC hS' hf hds.toQEnt
    simpa [Dict.toQDict, Dict.toQDict_apps, List.map_map, Function.comp_def] using hq
  | strctSub hC hf => exact .strctSub (P := P.toQProg) hC hf
  | strctLe hC h1 h2 hs => exact .strctLe (P := P.toQProg) hC h1 h2 hs
  | primSub hp hpr => exact .primSub (P := P.toQProg) hp hpr

end Flick.Elab
