import Formal.Capabilities

/-!
# Soundness of the storage capability derivation

Proves:
1. `sound`: a derived capability holds of every value of the type, read as
   a property of what the value reaches, for any substitution whose givens
   hold, when every contract was derived by its module (`ContractsValid`).
   Values are finite, so the assumption made for a recursive type is
   discharged by induction on the size of the value.
2. `closed_sound`: the same for a closed type with no givens.
3. `forged_contract_unsound`: a contract that its module did not derive from
   the representation can claim a capability that a value lacks, so the
   checker accepts no declared one.
-/
namespace Flick.Capabilities

theorem derive_adt_owned (E : Env) (vis : Nat → Bool) (fuel : Nat) (seen : List (Ty × Cls))
    (G : Nat → List Given) (c : Cls) (owned : Bool) (n : Nat) (args : List Ty) :
    derive E vis fuel seen G c owned (.adt n args) = derive E vis fuel seen G c false (.adt n args) := by
  cases fuel <;> rfl

theorem size_lt_ctor {w : Val} {ws : List Val} {j : Nat} (h : w ∈ ws) :
    sizeOf w < sizeOf (Val.ctor j ws) := by
  have := List.sizeOf_lt_of_mem h
  simp
  omega

/-- The constructor case, shared by visible types and contracts: each field
holds the class when the derivation's assumptions and givens hold of smaller
values. -/
theorem fields_sound {s : Nat} {j : Nat} {ws : List Val} {tys : List Ty}
    {c : Cls} (hv : sizeOf (Val.ctor j ws) = s) (hlen : ws.length = tys.length)
    (hf : ∀ (k : Nat) (w : Val) (f : Ty), ws[k]? = some w → tys[k]? = some f →
      sizeOf w < s → c.Sem w) :
    c.Sem (.ctor j ws) := by
  apply Cls.sem_ctor
  intro w hw
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  have hlt : k < tys.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hk).1
  exact hf k w tys[k] hk (List.getElem?_eq_getElem hlt) (hv ▸ size_lt_ctor hw)

theorem sound (E : Env) (hE : ContractsValid E) (s : Nat) :
    ∀ (v : Val), sizeOf v = s → ∀ (fuel : Nat) (vis : Nat → Bool) (seen : List (Ty × Cls))
      (G : Nat → List Given) (c : Cls) (owned : Bool) (t : Ty) (σ : Nat → Ty) (B : Nat),
      s < B → derive E vis fuel seen G c owned t = true → SeenOK E seen σ B →
      GivensOK E G σ B → HasTy E v (t.subst σ) → Target c owned v := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
  intro v hv fuel vis seen G c owned t σ B hB hd hseen hgiv hty
  cases fuel with
  | zero => simp [derive] at hd
  | succ fuel =>
  cases t with
  | scalar => cases hty; exact target_of_sem (Cls.sem_scalar c)
  | unit => cases hty; exact target_of_sem (Cls.sem_unit c)
  | comp => simp [derive] at hd
  | cell => simp [derive] at hd
  | closed u =>
    simp only [Ty.subst] at hty
    cases hty with
    | closed hw =>
      rename_i w
      have hlt : sizeOf w < s := by subst hv; simp <;> omega
      simp [derive] at hd
      obtain ⟨hc, hd⟩ := hd
      have := ih _ hlt w rfl fuel vis seen G c false u σ B (by omega) hd hseen hgiv hw
      rw [target_false] at this
      apply target_of_sem
      cases c with
      | send => exact .closed this
      | share => exact .closed this
      | frozen => exact absurd rfl hc
  | field sl u =>
    simp only [Ty.subst] at hty
    cases hty with
    | field hw =>
      rename_i w
      have hlt : sizeOf w < s := by subst hv; simp <;> omega
      cases sl with
      | plain =>
        simp only [derive] at hd
        have := ih _ hlt w rfl fuel vis seen G c false u σ B (by omega) hd hseen hgiv hw
        rw [target_false] at this
        apply target_of_sem
        cases c with
        | send => exact .plain this
        | share => exact .plain this
        | frozen => exact .field this
      | mutable =>
        simp [derive] at hd
        obtain ⟨⟨rfl, rfl⟩, hd⟩ := hd
        have := ih _ hlt w rfl fuel vis seen G .send false u σ B (by omega) hd hseen hgiv hw
        rw [target_false] at this
        simp [Target]
        exact .mutable this
      | atomic =>
        simp [derive] at hd
        obtain ⟨hc, hd⟩ := hd
        have := ih _ hlt w rfl fuel vis seen G .share false u σ B (by omega) hd hseen hgiv hw
        rw [target_false] at this
        apply target_of_sem
        cases c with
        | send => exact .atomic this
        | share => exact .atomic this
        | frozen => exact absurd rfl hc
  | prod a b =>
    simp only [Ty.subst] at hty
    cases hty with
    | prod ha hb =>
      rename_i va vb
      have hla : sizeOf va < s := by subst hv; simp <;> omega
      have hlb : sizeOf vb < s := by subst hv; simp <;> omega
      simp [derive] at hd
      have iha := ih _ hla va rfl fuel vis seen G c owned a σ B (by omega) hd.1 hseen hgiv ha
      have ihb := ih _ hlb vb rfl fuel vis seen G c owned b σ B (by omega) hd.2 hseen hgiv hb
      unfold Target at iha ihb ⊢
      split
      · next h => simp [h] at iha ihb; exact .prod iha ihb
      · next h =>
        simp [h] at iha ihb
        cases c with
        | send => exact .prod iha ihb
        | share => exact .prod iha ihb
        | frozen => exact .prod iha ihb
  | owned u =>
    simp only [Ty.subst] at hty
    cases hty with
    | owned hw =>
      rename_i w
      have hlt : sizeOf w < s := by subst hv; simp <;> omega
      simp [derive] at hd
      obtain ⟨rfl, hd⟩ := hd
      have := ih _ hlt w rfl fuel vis seen G .send true u σ B (by omega) hd hseen hgiv hw
      simp [Target] at this
      exact target_of_sem (Sendable.owned this)
  | restricted u =>
    simp only [Ty.subst] at hty
    cases hty with
    | restricted hw =>
      rename_i w
      have hlt : sizeOf w < s := by subst hv; simp <;> omega
      simp [derive] at hd
      obtain ⟨hc, hd⟩ := hd
      have := ih _ hlt w rfl fuel vis seen G c false u σ B (by omega) hd hseen hgiv hw
      rw [target_false] at this
      apply target_of_sem
      cases c with
      | send => exact .resource this
      | share => exact absurd rfl hc
      | frozen => exact .resource this
  | errRow es =>
    simp only [Ty.subst] at hty
    cases hty with
    | err hi hw =>
      rename_i idx w e
      have hlt : sizeOf w < s := by subst hv; simp <;> omega
      rw [Ty.substList_getElem?] at hi
      cases he : es[idx]? with
      | none => simp [he] at hi
      | some e0 =>
        simp [he] at hi
        subst hi
        simp only [derive, List.all_eq_true] at hd
        have hde := hd e0 (List.mem_of_getElem? he)
        have := ih _ hlt w rfl fuel vis seen G c false e0 σ B (by omega) hde hseen hgiv hw
        rw [target_false] at this
        apply target_of_sem
        cases c with
        | send => exact .err this
        | share => exact .err this
        | frozen => exact .err this
  | var i =>
    simp [derive] at hd
    simp only [Ty.subst] at hty
    exact target_of_sem (implied_sound hd fun g hg => hgiv i g hg v (by omega) hty)
  | adt n args =>
    have hd0 := hd
    rw [derive_adt_owned] at hd0
    apply target_of_sem
    simp only [Ty.subst] at hty
    simp only [derive, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hd
    rcases hd with ⟨e, he, hbeq, hc⟩ | hd
    · -- an assumption of the derivation
      have heq := Ty.eq_of_beq _ _ hbeq
      have hc : e.2 = c := by simpa using hc
      have hm : (Ty.adt n args, c) ∈ seen := by
        rw [← heq, ← hc]
        exact he
      exact hseen _ _ hm v (by omega) (by simpa [Ty.subst] using hty)
    · cases hty with
      | ctor hj hlen hfields =>
      rename_i j fs ws
      -- the named type itself holds of smaller values: the coinductive step
      have hself : ∀ w : Val, sizeOf w < s → HasTy E w ((Ty.adt n args).subst σ) → c.Sem w :=
        fun w hw hwt => target_false.mp
          (ih _ hw w rfl (fuel + 1) vis seen G c false (.adt n args) σ B (by omega) hd0 hseen hgiv hwt)
      cases hvis : vis n with
      | true =>
        simp only [hvis, ↓reduceIte, List.all_eq_true] at hd
        have hfs : fs ∈ E.ctors n := List.mem_of_getElem? hj
        refine fields_sound hv hlen fun k w f hw hf hlt => ?_
        have hdf := hd fs hfs f (List.mem_of_getElem? hf)
        have hseen' : SeenOK E ((.adt n args, c) :: seen) σ s := by
          intro t' c' hm x hx hxt
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
            exact hself x hx hxt
          · exact hseen.mono (by omega) t' c' hm x hx hxt
        have hwt : HasTy E w ((f.subst (argsFn args)).subst σ) := by
          rw [Ty.subst_comp]
          have : (fun i => (argsFn args i).subst σ) = argsFn (Ty.substList σ args) :=
            funext (argsFn_subst σ args)
          rw [this]
          exact hfields k w f hw hf
        exact target_false.mp
          (ih _ hlt w rfl fuel vis _ G c false _ σ s hlt hdf hseen' (hgiv.mono (by omega)) hwt)
      | false =>
        simp only [hvis, Bool.false_eq_true, ↓reduceIte] at hd
        split at hd
        · simp at hd
        · next needs hcon =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hd
          obtain ⟨hneeds, hargs⟩ := hd
          obtain ⟨fuel', vis', hvis', hdc⟩ := hE n c needs hcon
          cases fuel' with
          | zero => simp [derive] at hdc
          | succ fuel' =>
          simp only [derive, Bool.or_eq_true, List.any_eq_true, List.not_mem_nil, false_and,
            exists_false, false_or, hvis', ↓reduceIte, List.all_eq_true] at hdc
          have hfs : fs ∈ E.ctors n := List.mem_of_getElem? hj
          -- the contract's parameters stand for the arguments
          let σ' : Nat → Ty := fun i => (argsFn args i).subst σ
          have hσ : (fun i => (argsFn (params needs.length) i).subst σ') =
              argsFn (Ty.substList σ args) := by
            funext i
            unfold argsFn
            rw [params_getElem?]
            by_cases hi : i < needs.length
            · simp only [hi, ↓reduceIte, Option.getD_some, Ty.subst, σ']
              exact argsFn_subst σ args i
            · simp only [hi, ↓reduceIte, Option.getD_none, Ty.subst]
              rw [Ty.substList_getElem?, List.getElem?_eq_none (by omega)]
              rfl
          have hparams : Ty.substList σ' (params needs.length) = Ty.substList σ args := by
            apply List.ext_getElem?
            intro i
            rw [Ty.substList_getElem?, Ty.substList_getElem?, params_getElem?]
            by_cases hi : i < needs.length
            · simp only [hi, ↓reduceIte, Option.map_some, Ty.subst, σ']
              obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a :=
                ⟨args[i], List.getElem?_eq_getElem (by omega)⟩
              simp [argsFn, ha]
            · simp only [hi, ↓reduceIte, Option.map_none]
              rw [List.getElem?_eq_none (by omega)]
              rfl
          refine fields_sound hv hlen fun k w f hw hf hlt => ?_
          have hdf := hdc fs hfs f (List.mem_of_getElem? hf)
          have hseen' : SeenOK E [(.adt n (params needs.length), c)] σ' s := by
            intro t' c' hm x hx hxt
            simp only [List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            simp only [Ty.subst, hparams] at hxt
            exact hself x hx (by simpa [Ty.subst] using hxt)
          have hgiv' : GivensOK E (needsGivens needs) σ' s := by
            intro i g hg x hx hxt
            unfold needsGivens at hg
            split at hg
            · next d hd =>
              simp only [List.mem_singleton] at hg
              subst hg
              have hi : i < args.length := by
                rw [← hneeds]
                exact (List.getElem?_eq_some_iff.mp hd).1
              have ha : args[i]? = some args[i] := List.getElem?_eq_getElem hi
              have hzip : (args[i], d) ∈ args.zip needs := by
                apply List.mem_iff_getElem?.mpr
                exact ⟨i, by simp [List.getElem?_zip_eq_some, ha, hd]⟩
              have hda := hargs _ hzip
              have hxt' : HasTy E x (args[i].subst σ) := by simpa [σ', argsFn, ha] using hxt
              exact target_false.mp
                (ih _ hx x rfl fuel vis seen G d false args[i] σ B (by omega) hda hseen hgiv hxt')
            · simp at hg
          have hwt : HasTy E w ((f.subst (argsFn (params needs.length))).subst σ') := by
            rw [Ty.subst_comp, hσ]
            exact hfields k w f hw hf
          exact target_false.mp
            (ih _ hlt w rfl fuel' vis' _ _ c false _ σ' s hlt hdf hseen' hgiv' hwt)

/-- A derived capability of a closed type holds of each of its values. -/
theorem closed_sound (E : Env) (hE : ContractsValid E) {vis : Nat → Bool} {fuel : Nat}
    {c : Cls} {t : Ty} {v : Val} (hd : derive E vis fuel [] (fun _ => []) c false t = true)
    (hty : HasTy E v t) : c.Sem v := by
  have hty' : HasTy E v (t.subst Ty.var) := by rw [Ty.subst_var]; exact hty
  exact target_false.mp
    (sound E hE _ v rfl fuel vis [] _ c false t Ty.var (sizeOf v + 1) (by omega) hd
      (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm) hty')

/-! ## Contracts cannot be declared -/

/-- One opaque type `0` whose representation is a cell, with a contract that
claims `Send`. -/
def forged : Env where
  ctors := fun _ => [[.cell]]
  contract := fun _ c => if c = .send then some [] else none

theorem forged_contract_unsound :
    derive forged (fun _ => false) 1 [] (fun _ => []) .send false (.adt 0 []) = true ∧
      HasTy forged (.ctor 0 [.cell]) (.adt 0 []) ∧ ¬ Sendable (.ctor 0 [.cell]) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine .ctor (fs := [.cell]) rfl rfl fun k w f hw hf => ?_
    cases k with
    | zero =>
      simp at hw hf
      subst hw hf
      exact .cell
    | succ k => simp at hw
  · intro h
    cases h with
    | ctor h =>
      have := h .cell (by simp)
      cases this

/-! ## Examples -/

/-- `Box a = Box a`, `List a = Nil | Cons a (List a)`, a mutable counter
record `Counter`, and an opaque `Cell a` over an `atomic` slot. -/
def sample : Env where
  ctors
    | 0 => [[.var 0]]
    | 1 => [[], [.var 0, .adt 1 [.var 0]]]
    | 2 => [[.prod (.field .plain .scalar) (.field .mutable .scalar)]]
    | 3 => [[.field .atomic (.var 0)]]
    | 4 => [[.field .atomic (.var 1)], [.field .atomic (.var 0)]]
    | _ => []
  contract
    | 3, .send => some [.share]
    | 3, .share => some [.share]
    | 4, .send => some [.share, .share]
    | 4, .share => some [.share, .share]
    | _, _ => none

/-- Which named types this module sees: all but `Cell` and `Deferred`. -/
def sampleVis (n : Nat) : Bool := n != 3 && n != 4

def counter : Ty := .adt 2 []

example : derive sample sampleVis 8 [] (fun _ => []) .frozen false (.adt 0 [.adt 1 [.scalar]]) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .frozen false (.adt 0 [counter]) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .share false (.adt 1 [counter]) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.owned (.field .mutable .scalar)) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.field .mutable .scalar) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.adt 3 [.adt 1 [.scalar]]) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.adt 3 [.owned .scalar]) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.restricted .scalar) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .share false (.restricted .scalar) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false .comp = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.closed .scalar) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .share false (.closed (.adt 1 [.scalar])) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .frozen false (.closed .scalar) = false := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .send false (.closed .cell) = false := rfl
example : derive sample sampleVis 8 [] (fun i => if i = 0 then [.cls .frozen, .dup] else [])
    .share false (.adt 1 [.var 0]) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .share false
    (.adt 4 [.errRow [.scalar], .scalar]) = true := rfl
example : derive sample sampleVis 8 [] (fun _ => []) .share false
    (.adt 4 [.errRow [.cell], .scalar]) = false := rfl

end Flick.Capabilities
