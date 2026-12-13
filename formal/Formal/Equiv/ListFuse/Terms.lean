import Formal.Equiv.Context

namespace Flick.Equiv

/-! ## Pure step helpers -/

def emptyRoots : Roots := ⟨fun _ => none, fun _ => none⟩

theorem okE_empty : OkE [] := fun _ h => by cases h

theorem PSteps.head {root : Roots} {e e' : Tm} (h : PHead e e') : PSteps root e e' :=
  .step (.head okE_empty h) .refl

theorem PSteps.mono {r₁ r₂ : Roots} {a b : Tm}
    (hsub : ∀ g v, r₁.glob g = some v → r₂.glob g = some v) (hs : PSteps r₁ a b) :
    PSteps r₂ a b := by
  induction hs with
  | refl => exact .refl
  | step s _ ih =>
    cases s with
    | head hE hp => exact .step (.head hE hp) ih
    | glob hE hg => exact .step (.glob hE (hsub _ _ hg)) ih

theorem PSteps.of_empty {root : Roots} {a b : Tm} (hs : PSteps emptyRoots a b) : PSteps root a b :=
  hs.mono fun _ _ h => by cases h

theorem PSteps.appL {root : Roots} {f f' a : Tm} (hs : PSteps root f f') :
    PSteps root (.app f a) (.app f' a) :=
  hs.frame (F := .appL a) trivial

theorem PSteps.appR {root : Roots} {f : Tm} (hf : Value f) {a a' : Tm} (hs : PSteps root a a') :
    PSteps root (.app f a) (.app f a') :=
  hs.frame (F := .appR f) hf

theorem PSteps.letL {root : Roots} {a a' b : Tm} (hs : PSteps root a a') :
    PSteps root (.let_ a b) (.let_ a' b) :=
  hs.frame (F := .let_ b) trivial

theorem PSteps.matchL {root : Roots} {s s' al : Tm} (hs : PSteps root s s') :
    PSteps root (.match_ s al) (.match_ s' al) :=
  hs.frame (F := .match_ al) trivial

theorem Tm.Closed.rename {e : Tm} (hc : e.Closed) (ξ : Nat → Nat) : e.rename ξ = e :=
  Tm.rename_fix e ξ fun i hi => (hc i hi).elim

theorem Tm.Closed.subst {e : Tm} (hc : e.Closed) (σ : Nat → Tm) : e.subst σ = e :=
  Tm.subst_fix e σ fun i hi => (hc i hi).elim

theorem Tm.Closed.free_iff {e : Tm} (hc : e.Closed) (i : Nat) : e.Free i ↔ False :=
  ⟨hc i, False.elim⟩

/-! ## Pure `List` combinator terms in λFlick -/

section ListTerms

variable (nilK consK : Name)

def nilTm : Tm := .ctor nilK

def consTm (hd tl : Tm) : Tm := .app (.app (.ctor consK) hd) tl

def listTm : List Tm → Tm
  | [] => nilTm nilK
  | x :: xs => consTm consK x (listTm xs)

theorem nilTm_value : Value (nilTm nilK) := .ctor

theorem consTm_value {hd tl : Tm} (h₁ : Value hd) (h₂ : Value tl) : Value (consTm consK hd tl) :=
  .ctorApp (K := consK) (.ctorApp (K := consK) .ctor rfl h₁) rfl h₂

theorem listTm_value : ∀ {xs : List Tm}, (∀ x ∈ xs, Value x) → Value (listTm nilK consK xs)
  | [], _ => nilTm_value nilK
  | x :: xs, hx =>
    consTm_value consK (hx x (by simp)) (listTm_value fun y hy => hx y (by simp [hy]))

theorem listTm_closed : ∀ {xs : List Tm}, (∀ x ∈ xs, x.Closed) → (listTm nilK consK xs).Closed
  | [], _ => fun _ h => by cases h
  | x :: xs, hx => by
    intro i hi
    rcases hi with hi | hi
    · rcases hi with hi | hi
      · cases hi
      · exact hx x (by simp) i hi
    · exact listTm_closed (fun y hy => hx y (by simp [hy])) i hi

theorem subst_inst_nil (t : Tm) : t.subst (inst []) = t :=
  Tm.subst_fix t (inst []) (fun _ _ => rfl)

theorem rename_id' (t : Tm) : t.rename (fun x => x) = t :=
  Tm.rename_fix t (fun x => x) (fun _ _ => rfl)

def patNil : Pat := .spine nilK []
def patCons : Pat := .spine consK [.var, .var]

@[simp] theorem pat_ctor_binds (k : Name) : (Pat.ctor k).binds = 0 := rfl
@[simp] theorem pat_var_binds : Pat.var.binds = 1 := rfl
@[simp] theorem pat_lit_binds (l : Lit) : (Pat.lit l).binds = 0 := rfl
@[simp] theorem pat_app_binds (p q : Pat) : (Pat.app p q).binds = p.binds + q.binds := rfl
@[simp] theorem pat_cons_fold_binds (k : Name) :
    (List.foldl Pat.app (Pat.ctor k) [Pat.var, Pat.var]).binds = 2 := rfl
@[simp] theorem patNil_binds : (patNil nilK).binds = 0 := rfl
@[simp] theorem patCons_binds : (patCons consK).binds = 2 := rfl

/-- `if cond then t else e` matching on boolean literals. -/
def ifTm (cond t e : Tm) : Tm :=
  .match_ cond (.acons (.lit (.bool true)) t (.acons (.lit (.bool false)) e .anil))

theorem matchP_patNil : matchP (patNil nilK) (nilTm nilK) = some [] := by
  simp [patNil, nilTm, Pat.spine, matchP]

theorem matchP_patNil_cons (hd tl : Tm) :
    matchP (patNil nilK) (consTm consK hd tl) = none := by
  simp [patNil, consTm, Pat.spine, matchP]

theorem matchP_patCons (hd tl : Tm) :
    matchP (patCons consK) (consTm consK hd tl) = some [hd, tl] := by
  simp [patCons, consTm, Pat.spine, matchP]

theorem ifTm_true {root : Roots} {c t e : Tm} (hc : PSteps root c (.lit (.bool true))) :
    PSteps root (ifTm c t e) t := by
  refine (PSteps.matchL hc).trans ?_
  have h := PSteps.head (root := root) (.matchYes .lit (by simp [matchP]) :
    PHead (ifTm (.lit (.bool true)) t e) (t.subst (inst [])))
  simpa [subst_inst_nil] using h

theorem ifTm_false {root : Roots} {c t e : Tm} (hc : PSteps root c (.lit (.bool false))) :
    PSteps root (ifTm c t e) e := by
  refine (PSteps.matchL hc).trans ?_
  have h1 : PHead (.match_ (.lit (.bool false))
      (.acons (.lit (.bool true)) t (.acons (.lit (.bool false)) e .anil)))
      (.match_ (.lit (.bool false)) (.acons (.lit (.bool false)) e .anil)) :=
    .matchNo .lit (by simp [matchP])
  have h2 := PSteps.head (root := root) (.matchYes .lit (by simp [matchP]) :
    PHead (.match_ (.lit (.bool false)) (.acons (.lit (.bool false)) e .anil))
      (e.subst (inst [])))
  refine (PSteps.head h1).trans ?_
  simpa [subst_inst_nil] using h2

/-- `listMap f xs`. -/
def listMapTm : Tm :=
  .lam (.fix
    (.match_ (.var 0)
      (.acons (patNil nilK) (nilTm nilK)
      (.acons (patCons consK)
        (consTm consK (.app (.var 4) (.var 0)) (.app (.var 3) (.var 1)))
      .anil))))

/-- `listFilter p xs`. -/
def listFilterTm : Tm :=
  .lam (.fix
    (.match_ (.var 0)
      (.acons (patNil nilK) (nilTm nilK)
      (.acons (patCons consK)
        (ifTm (.app (.var 4) (.var 0))
          (consTm consK (.var 0) (.app (.var 3) (.var 1)))
          (.app (.var 3) (.var 1)))
      .anil))))

/-- `listFoldLeft g init xs`. -/
def listFoldLeftTm : Tm :=
  .lam (.fix (.lam
    (.match_ (.var 0)
      (.acons (patNil nilK) (.var 1)
      (.acons (patCons consK)
        (.app (.app (.var 4) (.app (.app (.var 5) (.var 3)) (.var 0))) (.var 1))
      .anil)))))

/-- Fused callback `fun acc x -> g acc (f x)` (for closed `g`, `f`). -/
def fusedMapFoldFn (g f : Tm) : Tm :=
  .lam (.lam (.app (.app g (.var 1)) (.app f (.var 0))))

/-- Fused callback `fun acc x -> if p x then g acc x else acc` (for closed `p`, `g`). -/
def fusedFilterFoldFn (p g : Tm) : Tm :=
  .lam (.lam (ifTm
    (.app p (.var 0))
    (.app (.app g (.var 1)) (.var 0))
    (.var 1)))

/-- Fused callback `fun acc x -> let y = f x in if p y then g acc y else acc` (for closed `f`, `p`, `g`). -/
def fusedMapFilterFoldFn (f p g : Tm) : Tm :=
  .lam (.lam (.let_ (.app f (.var 0))
    (ifTm
      (.app p (.var 0))
      (.app (.app g (.var 2)) (.var 0))
      (.var 2))))

end ListTerms

end Flick.Equiv
