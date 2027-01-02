import Formal.RecordHandler

/-!
# An operation of a record that fails

An operation whose signature names errors gives a `Result` of them, and the call reads it:
`S.op x` is `from_result (perform_{S.op} x)`. The arm of `provide S w` turns the failure of the
field into `Err`, so the error is raised again at the call (`T6c_tail_raise`), where a `try` in
the body takes it, and so it is under a frame kept by a child (`T6c_tail_raise_kept`). An arm of
a `try` gives `Ok` and keeps its own error, which leaves the body, as `hctl` lets its parked part
go.
-/

namespace Flick

/-- `try Ok e with x → Err x`. -/
def reified (ok err : Name) (e : Tm) : Tm :=
  .try_ (.app (.ctor ok) e) (.acons .var (.app (.ctor err) (.var 0)) .anil)

/-- `from_result e`: `match e with Err x → raise x | Ok x → x`. -/
def fromResult (ok err : Name) (e : Tm) : Tm :=
  .match_ e (.acons (Pat.spine err [.var]) (.raise (.var 0))
    (.acons (Pat.spine ok [.var]) (.var 0) .anil))

/-- The arms of a record whose operations name errors: `x → try Ok (w.o x) with e → Err e`. -/
def failArms (w : Tm) (ok err : Name) : List Name → Tm
  | [] => .anil
  | o :: os => .acons (Pat.spine o [.var]) (reified ok err (.app (.proj w o) (.var 0)))
      (failArms w ok err os)

theorem failArms_armOf {w : Tm} {ok err o : Name} :
    ∀ {os : List Name}, o ∈ os →
      (failArms w ok err os).armOf o = some (reified ok err (.app (.proj w o) (.var 0)))
  | o' :: os, h => by
    by_cases he : o' = o
    · subst he; simp [failArms, Tm.armOf, Pat.spine, Pat.headName]
    · simp only [failArms, Tm.armOf, Pat.spine, List.foldl, Pat.headName, Option.some.injEq, he, ite_false]
      exact failArms_armOf ((List.mem_cons.mp h).resolve_left (Ne.symm he))

theorem failArm_subst {w v : Tm} {o ok err : Name} (hc : w.Closed) :
    (reified ok err (.app (.proj w o) (.var 0))).subst (inst [v]) =
      reified ok err (.app (.proj w o) v) := by
  simp [reified, Tm.subst, hc.subst, inst, Pat.binds, liftS]

private theorem okE_cons {F : Frame} {E : List Frame} (hF : F.ok) (hE : OkE E) : OkE (F :: E) := by
  intro G hG
  rcases List.mem_cons.1 hG with rfl | h
  · exact hF
  · exact hE G h

private theorem steps_append {root : Roots} {Q : Lbl → Prop} {Λ Λ₁ Λ₂ : List Rgn}
    {μ μ₁ μ₂ : List Tm} {e e₁ e₂ : Tm} (h₁ : Steps root Q Λ μ e Λ₁ μ₁ e₁)
    (h₂ : Steps root Q Λ₁ μ₁ e₁ Λ₂ μ₂ e₂) : Steps root Q Λ μ e Λ₂ μ₂ e₂ := by
  induction h₁ with
  | refl => exact h₂
  | step s q _ ih => exact .step s q (ih h₂)

/-- `f v` raises `u` wherever it runs. -/
def Raises (root : Roots) (Λ : List Rgn) (μ : List Tm) (f v : Tm) (Λ' : List Rgn) (μ' : List Tm)
    (u : Tm) : Prop :=
  ∀ {E}, OkE E → Steps root (fun _ => True) Λ μ (plug E (.app f v)) Λ' μ' (plug E (.raise u))

/-- The arm gives `Err u` when its field raises `u`. -/
private theorem failArm_raise {root Λ μ Λ' μ' E o w f v u ok err} (hE : OkE E) (hw : Value w)
    (hf : w.field o = some f) (hu : Value u) (hr : Raises root Λ μ f v Λ' μ' u) :
    Steps root (fun _ => True) Λ μ (plug E (reified ok err (.app (.proj w o) v)))
      Λ' μ' (plug E (.app (.ctor err) u)) := by
  let A := Tm.acons .var (.app (.ctor err) (.var 0)) .anil
  have hT : OkE (Frame.try_ A :: E) := okE_cons trivial hE
  have hO : OkE (Frame.appR (.ctor ok) :: Frame.try_ A :: E) := okE_cons .ctor hT
  have field := Step.pure (root := root) (Λ := Λ) (μ := μ)
    (okE_cons (F := .appL v) trivial hO) (PHead.proj hw hf)
  have left := Step.raise (root := root) (Λ := Λ') (μ := μ') (F := .appR (.ctor ok)) hT .ctor
    (fun h => h) (fun h => h) (fun h => h) hu
  have caught := Step.rt (root := root) hE (RHead.tryRaise (Λ := Λ') (μ := μ') (A := A) hu)
  have chosen := Step.rt (root := root) hE (RHead.handleYes (Λ := Λ') (μ := μ') (p := .var)
    (b := .app (.ctor err) (.var 0)) (r := .anil) hu rfl)
  exact .step field trivial (steps_append (hr hO)
    (.step left trivial (.step caught trivial (.step chosen trivial .refl))))

private theorem fromResult_raise {root : Roots} {Λ : List Rgn} {μ : List Tm} {E Ei : List Frame}
    {F : Frame} {u : Tm} {ok err : Name} (hE : OkE E) (hF : F.ok) (hEi : OkE Ei) (hu : Value u) :
    Steps root (fun _ => True) Λ μ
      (plug E (F.plug (plug Ei (fromResult ok err (.app (.ctor err) u))))) Λ μ
      (plug E (F.plug (plug Ei (.raise u)))) := by
  have hB : OkE (Ei ++ F :: E) := by
    intro G hG
    rcases List.mem_append.1 hG with h | h
    · exact hEi G h
    · exact okE_cons hF hE G h
  have raised := Step.pure (root := root) (Λ := Λ) (μ := μ) hB
    (PHead.matchYes (p := Pat.spine err [.var]) (v := .app (.ctor err) u) (δ := [u])
      (b := .raise (.var 0)) (r := .acons (Pat.spine ok [.var]) (.var 0) .anil)
      (.ctorApp .ctor rfl hu) (by simp [Pat.spine, matchP]))
  simp only [plug_append] at raised
  exact .step raised trivial .refl

/-- The error that the field of a record raises is raised at the operation, with the handler in
place. -/
theorem T6c_tail_raise {root Λ μ Λ' μ' E Ei p ℓ Ef r o os w f v u ok err} (hE : OkE E)
    (hEi : OkE Ei) (hh : ∀ G ∈ Ei, G.handles Ef o = none) (ho : o ∈ os) (hw : Value w)
    (hc : w.Closed) (hf : w.field o = some f) (hv : Value v) (hu : Value u)
    (hr : Raises root Λ μ f v Λ' μ' u) :
    let al := failArms w ok err os
    Steps root (fun _ => True) Λ μ (plug E (.hwith p ℓ Ef al r
        (plug Ei (fromResult ok err (.app (.const (.perform Ef o .tail)) v)))))
      Λ' μ' (plug E (.hwith p ℓ Ef al r (plug Ei (.raise u)))) := by
  intro al
  let M := Frame.match_ (.acons (Pat.spine err [.var]) (.raise (.var 0))
    (.acons (Pat.spine ok [.var]) (.var 0) .anil))
  have hM : OkE (M :: Ei) := okE_cons trivial hEi
  have called := Step.performTail (root := root) (Λ := Λ) (μ := μ) (p := p) (ℓ := ℓ) (r := r)
    hE hM (Ef := Ef) (fun G hG => by
      rcases List.mem_cons.1 hG with rfl | h
      · rfl
      · exact hh G h) (failArms_armOf (w := w) (ok := ok) (err := err) ho) hv
  rw [failArm_subst hc] at called
  have hV : Value (.app (.ctor err) u) := .ctorApp .ctor rfl hu
  have given := Step.pure (root := root) (Λ := Λ') (μ := μ') hE (PHead.hctlTail (p := p) (ℓ := ℓ)
    (κ := 0) (E := Ef) (al := al) (r := r) (k := plug (M :: Ei) (.hole p)) hM rfl hV)
  exact .step called trivial (steps_append
    (failArm_raise (okE_cons (F := .hctlA p ℓ 0 true Ef al r (plug (M :: Ei) (.hole p))) trivial hE)
      hw hf hu hr)
    (.step given trivial (fromResult_raise (F := .hwith p ℓ Ef al r) hE trivial hEi hu)))

/-- The same under a handler a child keeps, while its region is live. -/
theorem T6c_tail_raise_kept {root Λ μ Λ' μ' E Ei q ℓ Ef o os w f v u ok err} (hE : OkE E)
    (hEi : OkE Ei) (hh : ∀ G ∈ Ei, G.handles Ef o = none) (ho : o ∈ os) (hw : Value w)
    (hc : w.Closed) (hf : w.field o = some f) (hv : Value v) (hu : Value u) (hl : Live Λ q)
    (hr : Raises root Λ μ f v Λ' μ' u) :
    let al := failArms w ok err os
    Steps root (fun _ => True) Λ μ (plug E (.hkeep q ℓ Ef al
        (plug Ei (fromResult ok err (.app (.const (.perform Ef o .tail)) v)))))
      Λ' μ' (plug E (.hkeep q ℓ Ef al (plug Ei (.raise u)))) := by
  intro al
  let M := Frame.match_ (.acons (Pat.spine err [.var]) (.raise (.var 0))
    (.acons (Pat.spine ok [.var]) (.var 0) .anil))
  have hM : OkE (M :: Ei) := okE_cons trivial hEi
  have called := Step.performKept (root := root) (Λ := Λ) (μ := μ) (q := q) (ℓ := ℓ)
    hE hM (Ef := Ef) (fun G hG => by
      rcases List.mem_cons.1 hG with rfl | h
      · rfl
      · exact hh G h) (failArms_armOf (w := w) (ok := ok) (err := err) ho) hv hl
  rw [failArm_subst hc] at called
  have hV : Value (.app (.ctor err) u) := .ctorApp .ctor rfl hu
  have given := Step.pure (root := root) (Λ := Λ') (μ := μ') hE (PHead.hkarmVal (q := q) (ℓ := ℓ)
    (E := Ef) (al := al) (k := plug (M :: Ei) (.hole q)) hM rfl hV)
  exact .step called trivial (steps_append
    (failArm_raise (okE_cons (F := .hkarmA q ℓ Ef al (plug (M :: Ei) (.hole q))) trivial hE)
      hw hf hu hr)
    (.step given trivial (fromResult_raise (F := .hkeep q ℓ Ef al) hE trivial hEi hu)))

end Flick
