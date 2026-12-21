import Formal.Elab.Witness.Prog
import Formal.Elab.Witness.Closed
import Formal.Elab.LazyEff

/-!
# Witness: the names and the signature of the core, `Real`

`N` names the core's types, records, labels and globals; `Sg` declares the constructors
(`MkEff : eff ∅ ∅ b {q} → Eff q b`, the lists `Seq q a` and `ListQ q a` and the option
`OptQ q a` with a phantom `q`, `Result e a` with `Ok` and `Err`, …), one record type `D_C` per class and number of parameters
(`N.cls C n = 8n + C`, classes from `5` on share the empty record `7`), and a global per
instance, constant and structural dictionary. `real` proves `Real P Sg N`.
-/

namespace Flick.Elab.Witness

open Flick.Elab

def conName : Nat → Name
  | 1 => "Unit" | 3 => "Option" | 4 => "Int" | 5 => "Eff" | 6 => "OptQ" | 7 => "ListQ"
  | 8 => "List" | 9 => "Seq" | 10 => "Tup" | 11 => "Result" | 12 => "Errors" | 13 => "Rec"
  | _ => "Other"

def methName : Nat → Label
  | 0 => "eq" | 1 => "pure" | 2 => "map2" | 3 => "flat_map" | 4 => "nothing" | 5 => "iter"
  | _ => "meth"

def N : Names where
  con := conName
  cls C n := n * 8 + (if C < 5 then C else 7)
  meth := methName
  slot _ := "slot"
  inst I := 4 * I
  const c := 4 * c + 1
  strct _ _ := 2
  prim _ _ := 3
  some := "Some"
  ctor _ := "Ctor"
  errors := "Errors"

def listT (t : Flick.Ty) : Flick.Ty := .tapp (.adt "List") t

/-- `Seq q a` and `ListQ q a` of the core: lists with a phantom `CRow` parameter `q`. -/
def seqT (q a : Flick.Ty) : Flick.Ty := .tapp (.tapp (.adt "Seq") q) a
def lqT (q a : Flick.Ty) : Flick.Ty := .tapp (.tapp (.adt "ListQ") q) a

def ctorF : Name → Option (Nat × List Flick.Ty × Name)
  | "Some" => some (1, [.tvar 0], "Option")
  | "None" => some (1, [], "Option")
  | "MkEff" => some (2, [effField], "Eff")
  | "SomeQ" => some (2, [.tvar 1], "OptQ")
  | "NoneQ" => some (2, [], "OptQ")
  | "NilQ" => some (2, [], "ListQ")
  | "ConsQ" => some (2, [.tvar 1, lqT (.tvar 0) (.tvar 1)], "ListQ")
  | "Nil" => some (1, [], "List")
  | "Cons" => some (1, [.tvar 0, listT (.tvar 0)], "List")
  | "SNil" => some (2, [], "Seq")
  | "SCons" => some (2, [.tvar 1, seqT (.tvar 0) (.tvar 1)], "Seq")
  | "Tup" => some (2, [.tvar 0, .tvar 1], "Tup")
  | "MkUnit" => some (0, [], "Unit")
  | "MkRec" => some (0, [.base .int], "Rec")
  | "Ok" => some (2, [.tvar 1], "Result")
  | "Err" => some (2, [.tvar 0], "Result")
  | _ => none

/-- The field of the method with scheme `s` in the record of its class. -/
def mfield (s : Scheme) : Flick.Scheme :=
  ⟨s.k - 1, (trBd N s.bd).substT (rot 1 (s.k - 1)), (trTT N (methTy [] s.ty)).substT (rot 1 (s.k - 1))⟩

def methsOf : Nat → List Nat
  | 0 => [0] | 1 => [1, 2] | 2 => [3] | 3 => [4] | 4 => [5] | _ => []

def methFs (C : Nat) : List (Label × Flick.Scheme) :=
  (methsOf C).filterMap fun m => (methSch m).map fun p => (methName m, mfield p.2)

/-- The fields of `D_C` with `n` parameters: the superclass slots, and the methods if `n = 1`. -/
def dfields (C n : Nat) : List (Label × Flick.Scheme) :=
  (supers C).map (fun Sup => ("slot", ⟨0, Facts.none, trD N (Sup.subst (params (vars n)))⟩)) ++
    (if n = 1 then methFs C else [])

def globF (g : Nat) : Option Flick.Scheme :=
  if g % 4 = 0 then (insts (g / 4)).map fun ins => ⟨0, Facts.none, trTT N (instTy ins)⟩
  else if g % 4 = 1 then
    (constSch (g / 4)).map fun s => ⟨s.k, trBd N s.bd, trTT N (dicts .cnil s.ctx (.mono s.ty))⟩
  else if g = 2 then some ⟨0, Facts.none, trTT N (strctTy cEq tyRec [tyInt])⟩
  else none

theorem caps_v0 {σ : Atom → Flick.Ty} (h : σ (.v 0) = .tvar 0) :
    Caps.substT σ (fun a => a = .v 0) = fun a => a = .v 0 := by
  funext a; apply propext; simp [Caps.substT, Atom.substTy, h]

theorem ctorF_closed : ∀ K k ts T σ, ctorF K = some (k, ts, T) →
    (∀ i, i < k → σ (.v i) = .tvar i) → ts.map (Flick.Ty.substT σ) = ts := by
  intro K k ts T σ hK hσ
  unfold ctorF at hK
  split at hK <;> cases hK <;>
    simp [Flick.Ty.substT, effField, listT, seqT, lqT, hσ, caps_v0]

/-- The fields of these constructors reach only their parameters, no cell. -/
theorem ctorF_reach_v : ∀ K k ts T, ctorF K = some (k, ts, T) →
    ∀ t ∈ ts, ∀ a, t.reach a → ∃ i, i < k ∧ a = .v i := by
  intro K k ts T hK t ht a ha
  unfold ctorF at hK
  split at hK <;> cases hK <;> simp at ht <;>
    (try rcases ht with rfl | rfl) <;> (try subst ht) <;>
    simp [Flick.Ty.reach, effField, listT, seqT, lqT, Caps.none] at ha <;>
    (try rcases ha with ha | ha) <;> (try subst ha) <;> refine ⟨_, ?_, rfl⟩ <;> decide

theorem ctorF_lease_free : ∀ K k ts T, ctorF K = some (k, ts, T) → T ≠ Flick.Ty.leaseName := by
  intro K k ts T hK
  unfold ctorF at hK
  split at hK <;> cases hK <;> simp [Flick.Ty.leaseName]

theorem ctorF_reach : ∀ K k ts T, ctorF K = some (k, ts, T) →
    ∀ t ∈ ts, ∀ a, t.reach a → a = .o ∨ ∃ i, i < k ∧ a = .v i :=
  fun K k ts T hK t ht a ha => .inr (ctorF_reach_v K k ts T hK t ht a ha)

theorem ctorF_noOwner {K k ts T} (hK : ctorF K = some (k, ts, T)) : Sig.NoOwner ts :=
  fun f hf h => by obtain ⟨_, -, h⟩ := ctorF_reach_v K k ts T hK f hf .o h; cases h

theorem ty_lt {t : Ty} {k : Nat} (h : ∀ n, t.Occurs n → n < k) : ∀ n, t.Occurs n → n < k := h

theorem methSch_lt {m C s} (h : methSch m = some (C, s)) : ∀ n, s.ty.Occurs n → n < s.k := by
  unfold methSch at h
  split at h <;> cases h <;> intro n hn <;>
    simp [Ty.Occurs, Stage.Occurs, bindTy, map2Ty, appQ, arrP, boolTy] at hn ⊢ <;> omega

theorem dict_closed : ∀ c k fs, some (c / 8, dfields (c % 8) (c / 8)) = some (k, fs) →
    ∀ l s, (l, s) ∈ fs → s.Closed (s.k + k) := by
  intro c k fs h l s hs
  cases h
  simp only [dfields, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨Sup, hS, he⟩ | hs
  · cases he
    unfold supers at hS
    split at hS <;> simp at hS <;> subst hS <;> apply trD_closed <;>
      simp [params, vars, Ty.subst] <;> intro n hn <;>
      (by_cases h0 : 0 < c / 8
       · simp [List.getElem?_range h0, Ty.Occurs] at hn; omega
       · simp [show c / 8 = 0 by omega, Ty.Occurs] at hn)
  · split at hs
    · rename_i h1
      simp only [methFs, List.mem_filterMap] at hs
      obtain ⟨m, -, hm⟩ := hs
      cases e : methSch m with
      | none => simp [e] at hm
      | some p =>
        simp [e] at hm; obtain ⟨-, rfl⟩ := hm
        rw [h1]
        have hk : 1 ≤ p.2.k := by
          unfold methSch at e; split at e <;> cases e <;> decide
        show Flick.Scheme.Closed (p.2.k - 1 + 1) _
        rw [Nat.add_comm]
        refine mfield_closed N (fun n hn => by have := methSch_lt e n hn; omega) ?_
        unfold methSch at e
        split at e <;> cases e <;> simp [Ty.Occurs] <;> omega
    · simp at hs

theorem vars_occ {n m : Nat} {t : Ty} (ht : t ∈ vars n) (h : t.Occurs m) : m < n := by
  simp only [vars, List.mem_map, List.mem_range] at ht
  obtain ⟨j, hj, rfl⟩ := ht; simp [Ty.Occurs] at h; omega

theorem curry_occ {q r : Ty} {m : Nat} : ∀ {as : List Ty}, (curry q as r).Occurs m →
    q.Occurs m ∨ (∃ a ∈ as, a.Occurs m) ∨ r.Occurs m
  | [], h => .inr (.inr h)
  | a :: as, h => by
    rcases h with h | h | h | h
    · exact .inr (.inl ⟨a, by simp, h⟩)
    · rcases curry_occ h with h | ⟨b, hb, h⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨b, by simp [hb], h⟩)
      · exact .inr (.inr h)
    · exact .inl h
    · cases h

theorem nest_occ {tup m : Nat} (as : List Ty) : ∀ {t : Ty}, (nest tup t as).Occurs m →
    t.Occurs m ∨ ∃ a ∈ as, a.Occurs m := by
  induction as with
  | nil => intro t h; exact .inl h
  | cons a as ih =>
    intro t h
    rcases ih h with h | ⟨b, hb, h⟩
    · simp only [Ty.Occurs, false_or] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr ⟨a, by simp, h⟩
    · exact .inr ⟨b, by simp [hb], h⟩

theorem uncSch_lt (n : Nat) : ∀ m, (uncSch 10 n).ty.Occurs m → m < (uncSch 10 n).k := by
  intro m h
  simp only [uncSch, arrP] at h ⊢
  rcases h with h | (h | h | h | h) | h | h
  · rcases curry_occ h with h | ⟨a, ha, h⟩ | h
    · simp [Ty.Occurs] at h; omega
    · have := vars_occ ha h; omega
    · simp [Ty.Occurs] at h; omega
  · rcases nest_occ _ h with h | ⟨a, ha, h⟩
    · simp [Ty.Occurs] at h; omega
    · have := vars_occ (List.mem_of_mem_tail ha) h; omega
  · simp [Ty.Occurs] at h; omega
  · simp [Ty.Occurs] at h; omega
  · cases h
  · cases h
  · cases h

theorem constSch_ok {c s} (h : constSch c = some s) : s.ctx = [] ∧ ∀ n, s.ty.Occurs n → n < s.k := by
  unfold constSch at h
  split at h
  rotate_right
  · split at h
    · split at h
      · cases h; exact ⟨rfl, uncSch_lt _⟩
      · cases h
    · split at h
      · cases h
        exact ⟨rfl, fun n hn => by
          simp [PreludeSchemes.from_result, Ty.Occurs, Stage.Occurs] at hn ⊢; omega⟩
      · cases h
  all_goals
    first
    | (cases h; done)
    | (cases h
       refine ⟨rfl, ?_⟩
       intro n hn
       simp [Ty.Occurs, Stage.Occurs, bindTy, appQ, arrP, optTy, PreludeSchemes.Flick.Seq.each_loop] at hn ⊢
       try omega)

theorem glob_closed : ∀ g s, globF g = some s → s.Closed s.k := by
  intro g s h
  unfold globF at h
  split at h
  · cases e : insts (g / 4) with
    | none => simp [e] at h
    | some ins =>
      simp [e] at h; subst h
      unfold insts at e
      split at e <;> cases e <;> exact trD_closed N (by simp [tyInt, Ty.Occurs])
  · split at h
    · cases e : constSch (g / 4) with
      | none => simp [e] at h
      | some s' =>
        simp [e] at h; subst h
        obtain ⟨hc, hl⟩ := constSch_ok e
        simp only [hc, constSch_bd e]
        exact trT_closed N hl
    · split at h
      · cases h
        intro σ σ' _
        refine ⟨?_, by simp⟩
        simp [strctTy, dicts, trTT, trD, trT, trStageT, tyInt, tyRec, cEq, Flick.Ty.substT,
          Flick.Ty.spine, Flick.Ty.reach]
      · cases h

/-- The witness's constructors are ordinary: each builds `T α₀ … αₖ₋₁`. -/
def resF (K : Flick.Name) : List Flick.Ty :=
  match ctorF K with
  | some (k, _, _) => idTs k
  | none => []

theorem resF_closed : ∀ K k ts T σ, ctorF K = some (k, ts, T) →
    (∀ i, i < k → σ (.v i) = .tvar i) → (resF K).map (Flick.Ty.substT σ) = resF K := by
  intro K k ts T σ h hσ
  simp only [resF, h, idTs, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp, Flick.Ty.substT]
  exact hσ i (List.mem_range.mp hi)

/-- Covariant data parameters of the witness (`Option a`, `List a`). -/
def varF (T : Name) (j : Nat) : Flick.Variance :=
  if (T = "Option" ∨ T = "List") ∧ j = 0 then .pos else .inv

/-- Contravariant dictionary parameters of the witness (`Eq a`, class `0`). -/
def dictVarF (c j : Nat) : Flick.Variance :=
  if c % 8 = 0 ∧ j = 0 then .neg else .inv

theorem varF_ok : ∀ T i, varF T i ≠ .inv → ∀ K k ts, ctorF K = some (k, ts, T) →
    (∀ j u, (resF K)[j]? = some u → j ≠ i → u.NoV i) ∧
    ((i < k ∧ (resF K)[i]? = some (.tvar i) ∧ ∀ f ∈ ts, (varF T i = .bi → f.NoV i) ∧
        (varF T i = .pos ∨ varF T i = .neg → Flick.Ty.Pol varF i (varF T i) true f)) ∨
      (varF T i ≠ .bi ∧ (∃ c, (resF K)[i]? = some c ∧ c.Closed) ∧ ∀ f ∈ ts, f.NoV i)) := by
  intro T i hne K k ts hK
  have hTi : (T = "Option" ∨ T = "List") ∧ i = 0 := by
    unfold varF at hne; split at hne
    · assumption
    · exact absurd rfl hne
  obtain ⟨hT, rfl⟩ := hTi
  have hv : varF T 0 = .pos := by simp [varF, hT]
  unfold ctorF at hK
  split at hK <;> cases hK
  all_goals try (rcases hT with hT | hT <;> simp at hT)
  · refine ⟨fun j u hu hj => by cases j with | zero => exact absurd rfl hj | succ j => simp [resF, ctorF, idTs] at hu,
      .inl ⟨by decide, rfl, fun f hf => ?_⟩⟩
    simp at hf; subst hf
    exact ⟨(fun h => by rw [hv] at h; cases h), fun _ => by rw [hv]; exact .var (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨fun j u hu hj => by cases j with | zero => exact absurd rfl hj | succ j => simp [resF, ctorF, idTs] at hu,
      .inl ⟨by decide, rfl, fun _ hf => by simp at hf⟩⟩
  · exact ⟨fun j u hu hj => by cases j with | zero => exact absurd rfl hj | succ j => simp [resF, ctorF, idTs] at hu,
      .inl ⟨by decide, rfl, fun _ hf => by simp at hf⟩⟩
  · refine ⟨fun j u hu hj => by cases j with | zero => exact absurd rfl hj | succ j => simp [resF, ctorF, idTs] at hu,
      .inl ⟨by decide, rfl, fun f hf => ?_⟩⟩
    simp only [hv]
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact .var (.inl ⟨rfl, rfl⟩)
    · refine .data (T := "List") (us := [.tvar 0]) ?_ ?_ ?_ ?_ ?_ rfl
      · intro j u hu _
        cases j with
        | zero => simp at hu; subst hu; exact .var (.inl ⟨rfl, rfl⟩)
        | succ j => simp at hu
      · intro j u hu hd
        cases j with
        | zero => simp [varF] at hd
        | succ j => simp at hu
      · intro j u hu hd
        cases j with
        | zero => simp [varF] at hd
        | succ j => simp at hu
      · intro j u hu hd
        cases j with
        | zero => simp [varF] at hd
        | succ j => simp at hu
      · intro j u hu hd
        cases j with
        | zero => simp [varF] at hd
        | succ j => simp at hu

theorem dictVarF_ok : ∀ c k fs i, some (c / 8, dfields (c % 8) (c / 8)) = some (k, fs) →
    dictVarF c i ≠ .inv →
    ∀ l s, (l, s) ∈ fs → s.cs.NoV (s.k + i) ∧
      (dictVarF c i = .bi → s.t.NoV (s.k + i)) ∧
      (dictVarF c i = .pos ∨ dictVarF c i = .neg →
        Flick.Ty.PolD varF dictVarF (s.k + i) (dictVarF c i) true s.t) := by
  intro c k fs i h hne l s hs
  cases h
  have hci : c % 8 = 0 ∧ i = 0 := by
    unfold dictVarF at hne; split at hne
    · assumption
    · exact absurd rfl hne
  obtain ⟨hc, rfl⟩ := hci
  have hv : dictVarF c 0 = .neg := by simp [dictVarF, hc]
  rw [hc] at hs
  simp only [dfields, supers, List.map_nil, List.nil_append] at hs
  split at hs
  · simp only [methFs, methsOf, methSch, List.filterMap_cons, List.filterMap_nil,
      Option.map_some, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    simp only [mfield, hv]
    have hcs : ((trBd N []).substT (rot 1 0)).NoV 0 := by
      simp [Facts.NoV, trBd, Facts.none_substT]
    have ht : (trTT N (methTy [] (arrP (.var 0) (arrP (.var 0) boolTy)))).substT (rot 1 0) =
        .arrow (.tvar 0) .pure (.arrow (.tvar 0) .pure (.base .bool) Caps.none) Caps.none := by
      simp [methTy, dicts, arrP, boolTy, trTT, trT, Flick.Ty.substT, rot,
        Flick.Ty.reach, Caps.none_substT]
    refine ⟨hcs, (fun h => by cases h), fun _ => ?_⟩
    rw [ht]
    have hcap : (Flick.Ty.caps Caps.none).NoV 0 := by
      simp [Flick.Ty.NoV, Flick.Ty.substT, Caps.none_substT]
    exact .arrow (fun h => by cases h) (.var (.inr ⟨rfl, rfl⟩)) rfl
      (.arrow (fun h => by cases h) (.var (.inr ⟨rfl, rfl⟩)) rfl (.none rfl) (.inl hcap))
      (.inl hcap)
  · simp at hs

def Sg : Sig where
  ctor := ctorF
  impl _ := .rnil
  ctor_closed := ctorF_closed
  ctor_reach := ctorF_reach
  lease_free := ctorF_lease_free
  res := resF
  res_closed := resF_closed
  impl_closed _ _ _ := rfl
  dict c := some (c / 8, dfields (c % 8) (c / 8))
  glob := globF
  dict_closed := dict_closed
  glob_closed := glob_closed
  op _ _ := none
  op_closed _ _ _ _ _ _ h := by cases h
  op_impl _ _ _ _ _ h := by cases h
  op_field _ _ _ _ h := by cases h
  var := varF
  var_ok := varF_ok
  dictVar := dictVarF
  dictVar_ok := dictVarF_ok

/-- Every constructor of the witness is an ordinary one. -/
theorem sg_plain {K k ts T} (h : Sg.ctor K = some (k, ts, T)) : Sg.res K = idTs k := by
  change ctorF K = _ at h
  change resF K = _
  simp [resF, h]

end Flick.Elab.Witness
