import Formal.Proofs.CheckSound

/-! # Replays by hand: the identity laws of `map` at `Option` and at lists -/

namespace Flick.PT.Examples

open Flick.PT

/-- `Option a` is `unit + a`. -/
def option (a : Ty) : Ty := .sum .unit a

/-- `map f v = match v with | None -> None | Some x -> Some (f x)`. -/
def mapBody : Tm :=
  .lam (.arrow (.var 0) (.var 1)) <| .lam (option (.var 0)) <|
    .case (.var 0) (.inl .unit (.var 1)) (.inr .unit (.app (.var 2) (.var 0)))

def prog : Prog :=
  [ (mapBody, .arrow (.arrow (.var 0) (.var 1)) (.arrow (option (.var 0)) (option (.var 1)))),
    (.lam (.var 0) (.var 0), .arrow (.var 0) (.var 0)) ]

/-- `map identity v = v` for every `v : Option a`. -/
def identityLaw : Stmt where
  ctx := [option (.var 0)]
  facts := []
  lhs := .app (.app (.glob 0 [.var 0, .var 0]) (.glob 1 [.var 0])) (.var 0)
  rhs := .var 0
  ty := option (.var 0)

/-- A split of `v`, and of the `unit` a `None` holds. -/
def identityProof : Cert := .split 0 (.split 0 .refl .refl) .refl

theorem prog_wf : prog.WF := Prog.wf?_sound (by decide)

theorem identityLaw_holds : identityLaw.Holds prog.bodies :=
  check_sound prog_wf (L := []) (by simp) identityProof identityLaw (k := 64) (by decide)

/-! ## Induction on a list -/

/-- `map f xs = match xs with | [] -> [] | [x, ...rest] -> [f x] ++ map f rest`. -/
def mapAllBody : Tm :=
  .lam (.arrow (.var 0) (.var 1)) <| .lam (.list (.var 0)) <|
    .rec_ (.var 0) (.nil (.var 1)) <|
      .lam (.var 0) <| .lam (.list (.var 0)) <| .lam (.list (.var 1)) <|
        .cons (.app (.var 4) (.var 2)) (.var 0)

def listProg : Prog :=
  [ (mapAllBody,
      .arrow (.arrow (.var 0) (.var 1)) (.arrow (.list (.var 0)) (.list (.var 1)))) ]

/-- `map (fun x -> x) xs`. -/
def mapId (xs : Tm) : Tm :=
  .app (.app (.glob 0 [.var 0, .var 0]) (.lam (.var 0) (.var 0))) xs

/-- `map (fun x -> x) xs = xs` for every `xs : List a`. -/
def listLaw : Stmt where
  ctx := [.list (.var 0)]
  facts := []
  lhs := mapId (.var 0)
  rhs := .var 0
  ty := .list (.var 0)

/-- A split of `xs`, where `p` proves the law of the rest, variable `0`. -/
def bySplit (p : Cert) : Cert :=
  .split 0 .refl
    (.trans (.cons (.var 1) (mapId (.var 0))) .refl
      (.cong (.cons (.var 2) (.var 0)) (.list (.var 0)) (mapId (.var 0)) (.var 0) p))

/-- The law itself at the list `xs`. -/
def itself (xs : Nat) : Cert := .ih [] [.var xs] []

theorem listProg_wf : listProg.WF := Prog.wf?_sound (by decide)

theorem listLaw_holds : listLaw.Holds listProg.bodies :=
  check_sound listProg_wf (L := []) (by simp) (.induct 0 (bySplit (itself 0))) listLaw (k := 64)
    (by decide)

/-- The hypothesis at the list itself proves nothing. -/
theorem refused_at_the_whole_list :
    check listProg 64 [] listLaw (.induct 0 (itself 0)) = false := by decide

/-- There is no hypothesis without an induction. -/
theorem refused_without_induction :
    check listProg 64 [] listLaw (bySplit (itself 0)) = false := by decide

/-- A step that does not use the hypothesis leaves the sides different. -/
theorem refused_without_hypothesis :
    check listProg 64 [] listLaw (.induct 0 (bySplit .refl)) = false := by decide

/-- A step at another list is no step: variable `2` is the list before the split. -/
theorem refused_at_another_list :
    check listProg 64 [] listLaw (.induct 0 (bySplit (itself 2))) = false := by decide

end Flick.PT.Examples
