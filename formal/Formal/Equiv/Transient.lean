import Formal.Equiv.ListFuse
import Formal.Equiv.Transient.Session

/-!
# Core-calculus contextual equivalence for automatic transient sessions (`#1055`)

Lifts any session representation (`begin`, `step`, `finish`) obeying the
edit-token abstraction laws in `Formal.Equiv.Transient.Session` to `CtxEquiv`
for both linear dead-version update chains and `List.fold_left` sessions via
`ctxEquiv_of_pure_join`.

Design notes and compiler preconditions: `docs/formal/transients.md`.
-/

namespace Flick.Equiv

/-- Abstract pure session specification linking persistent step `upd` with
    in-session step `step` via representation functions `beginTm` and `finishTm`. -/
structure TransientSpec (beginTm finishTm updTm stepTm : Tm) where
  pBegin : PureFn beginTm
  pFinish : PureFn finishTm
  pUpd : PureFn2 updTm
  pStep : PureFn2 stepTm
  finish_begin : ∀ m, Value m → pFinish.eval (pBegin.eval m) = m
  finish_step : ∀ s x, Value s → Value x →
    pFinish.eval (pStep.eval s x) = pUpd.eval (pFinish.eval s) x

/-- Linear chain of curried 2-argument updates `op (... (op init x₁) ...) xₙ`. -/
def chainApp (op init : Tm) : List Tm → Tm
  | [] => init
  | x :: xs => chainApp op (.app (.app op init) x) xs

theorem chainApp_closed {op init : Tm} {xs : List Tm}
    (hop : op.Closed) (hi : init.Closed) (hxs : ∀ x ∈ xs, x.Closed) :
    (chainApp op init xs).Closed := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x tl ih =>
    refine ih ?_ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    intro i hfree
    simp only [Tm.Free] at hfree
    rcases hfree with (h | h) | h
    · exact hop i h
    · exact hi i h
    · exact hxs x (by simp) i h

theorem chainApp_noDrec {op init : Tm} {xs : List Tm}
    (hop : op.NoDrec) (hi : init.NoDrec) (hxs : ∀ x ∈ xs, x.NoDrec) :
    (chainApp op init xs).NoDrec := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x tl ih =>
    exact ih ⟨⟨hop, hi⟩, hxs x (by simp)⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem chainApp_psteps {op : Tm} (pop : PureFn2 op) :
    ∀ (xs : List Tm) {init e : Tm},
      PSteps emptyRoots e init → Value init → init.Closed →
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      PSteps emptyRoots (chainApp op e xs) (xs.foldl pop.eval init)
  | [], _, _, he, _, _, _, _ => he
  | x :: tl, init, e, he, hi, hic, hvs, hcs => by
    have hx := hvs x (by simp)
    have hxc := hcs x (by simp)
    have h1 : PSteps emptyRoots (.app (.app op e) x) (.app (.app op init) x) :=
      PSteps.appL (PSteps.appR pop.val he)
    have h2 : PSteps emptyRoots (.app (.app op init) x) (pop.eval init x) :=
      pop.steps init x hi hic hx hxc
    exact chainApp_psteps pop tl (h1.trans h2)
      (pop.eval_val init x hi hx) (pop.eval_closed init x hic hxc)
      (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
      (fun y hy => hcs y (List.mem_cons_of_mem _ hy))

theorem foldl_transient_sim {beginTm finishTm updTm stepTm : Tm}
    (spec : TransientSpec beginTm finishTm updTm stepTm) :
    ∀ (xs : List Tm) (s : Tm), Value s → (∀ x ∈ xs, Value x) →
      spec.pFinish.eval (xs.foldl spec.pStep.eval s) =
        xs.foldl spec.pUpd.eval (spec.pFinish.eval s)
  | [], _, _, _ => rfl
  | x :: tl, s, hs, hvs => by
    simp only [List.foldl_cons]
    have hx := hvs x (by simp)
    rw [foldl_transient_sim spec tl (spec.pStep.eval s x) (spec.pStep.eval_val s x hs hx)
      (fun y hy => hvs y (List.mem_cons_of_mem _ hy))]
    rw [spec.finish_step s x hs hx]

theorem foldl_eval_val {g : Tm} (pg : PureFn2 g) :
    ∀ (xs : List Tm) (init : Tm), Value init → (∀ x ∈ xs, Value x) →
      Value (xs.foldl pg.eval init)
  | [], _, hi, _ => hi
  | x :: tl, init, hi, hvs =>
    foldl_eval_val pg tl (pg.eval init x) (pg.eval_val init x hi (hvs x (by simp)))
      (fun y hy => hvs y (List.mem_cons_of_mem _ hy))

theorem foldl_eval_closed {g : Tm} (pg : PureFn2 g) :
    ∀ (xs : List Tm) (init : Tm), init.Closed → (∀ x ∈ xs, x.Closed) →
      (xs.foldl pg.eval init).Closed
  | [], _, hi, _ => hi
  | x :: tl, init, hi, hcs =>
    foldl_eval_closed pg tl (pg.eval init x) (pg.eval_closed init x hi (hcs x (by simp)))
      (fun y hy => hcs y (List.mem_cons_of_mem _ hy))

private theorem chainApp_badDrecSpine {op : Tm} :
    ∀ (ys : List Tm) (e : Tm), e.BadDrecSpine → (chainApp op e ys).BadDrecSpine
  | [], _, he => he
  | y :: rest, e, _ => chainApp_badDrecSpine rest (.app (.app op e) y) trivial

/-- A term whose application head is neither a data constructor nor a
    primitive constant (for example a lambda or `fix`), so applying it is a redex. -/
def NonDataHead (t : Tm) : Prop :=
  (∀ n, t.head ≠ .ctor n) ∧ (∀ c, t.head ≠ .const c)

private theorem app_not_value {f a : Tm} (hf : NonDataHead f) :
    ¬ Value (.app f a) := by
  intro hv
  cases hv with
  | ctorApp _ hh _ => exact hf.1 _ hh
  | constApp _ => exact hf.2 _ rfl

/-- Contextual equivalence for a non-empty dead-version linear chain (`ops = x :: tl`):
    executing the chain inside `begin`/`step`/`finish` is observationally
    indistinguishable from persistent execution in every Flick program context. -/
theorem transient_chain_ctxEquiv {S : Sig} {beginTm finishTm updTm stepTm init x : Tm}
    {tl : List Tm}
    (spec : TransientSpec beginTm finishTm updTm stepTm)
    (hupd_head : NonDataHead updTm)
    (hfin_head : NonDataHead finishTm)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hund : updTm.NoDrec)
    (hvs : ∀ y ∈ (x :: tl), Value y) (hcs : ∀ y ∈ (x :: tl), y.Closed)
    (hnd : ∀ y ∈ (x :: tl), y.NoDrec) :
    CtxEquiv S
      (chainApp updTm init (x :: tl))
      (.app finishTm (chainApp stepTm (.app beginTm init) (x :: tl))) := by
  let xs := x :: tl
  have hp₁ : PSteps emptyRoots (chainApp updTm init xs) (xs.foldl spec.pUpd.eval init) :=
    chainApp_psteps spec.pUpd xs .refl hinit hinitc hvs hcs
  have hbeg_val := spec.pBegin.eval_val init hinit
  have hbeg_cl := spec.pBegin.eval_closed init hinitc
  have hchain2 : PSteps emptyRoots (chainApp stepTm (.app beginTm init) xs)
      (xs.foldl spec.pStep.eval (spec.pBegin.eval init)) :=
    chainApp_psteps spec.pStep xs (spec.pBegin.steps init hinit hinitc) hbeg_val hbeg_cl hvs hcs
  have hstep_val := foldl_eval_val spec.pStep xs (spec.pBegin.eval init) hbeg_val hvs
  have hstep_cl := foldl_eval_closed spec.pStep xs (spec.pBegin.eval init) hbeg_cl hcs
  have hp₂_raw : PSteps emptyRoots
      (.app finishTm (chainApp stepTm (.app beginTm init) xs))
      (spec.pFinish.eval (xs.foldl spec.pStep.eval (spec.pBegin.eval init))) :=
    (PSteps.appR spec.pFinish.val hchain2).trans (spec.pFinish.steps _ hstep_val hstep_cl)
  have hsim : spec.pFinish.eval (xs.foldl spec.pStep.eval (spec.pBegin.eval init)) =
      xs.foldl spec.pUpd.eval init := by
    rw [foldl_transient_sim spec xs (spec.pBegin.eval init) hbeg_val hvs,
      spec.finish_begin init hinit]
  have hp₂ : PSteps emptyRoots
      (.app finishTm (chainApp stepTm (.app beginTm init) xs))
      (xs.foldl spec.pUpd.eval init) := hsim ▸ hp₂_raw
  have hval := foldl_eval_val spec.pUpd xs init hinit hvs
  have hnd₁ : (chainApp updTm init xs).NoDrec := chainApp_noDrec hund hinitnd hnd
  have hnbv := (hp₁.noDrec hnd₁).noBadDrecOuter
  have hc₁ : (chainApp updTm init xs).Closed := chainApp_closed spec.pUpd.closed hinitc hcs
  have hc₂ : (Tm.app finishTm (chainApp stepTm (.app beginTm init) xs)).Closed := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with hi | hi
    · exact spec.pFinish.closed i hi
    · exact chainApp_closed spec.pStep.closed
        (fun j hj => by
          simp only [Tm.Free] at hj
          rcases hj with hj | hj
          · exact spec.pBegin.closed j hj
          · exact hinitc j hj) hcs i hi
  have hbad₁ : (chainApp updTm init xs).BadDrecSpine :=
    chainApp_badDrecSpine tl (.app (.app updTm init) x) trivial
  have hnv₁ : ¬ Value (chainApp updTm init xs) := by
    suffices ∀ (ys : List Tm) (f a : Tm),
        NonDataHead f → ¬ Value (chainApp updTm (.app f a) ys) by
      refine this tl (.app updTm init) x ?_
      exact ⟨fun n => hupd_head.1 n, fun c => hupd_head.2 c⟩
    intro ys
    induction ys with
    | nil => intro f a hf; exact app_not_value hf
    | cons y rest ih =>
      intro f a _
      refine ih (.app updTm (.app f a)) y ?_
      exact ⟨fun n => hupd_head.1 n, fun c => hupd_head.2 c⟩
  have hnv₂ : ¬ Value (.app finishTm (chainApp stepTm (.app beginTm init) xs)) :=
    app_not_value hfin_head
  exact ctxEquiv_of_pure_join hval hnbv hbad₁ trivial hnv₁ hnv₂ hc₁ hc₂ hp₁ hp₂

/-- Contextual equivalence for a `List.fold_left` transient session:
    `List.fold_left upd init xs` is contextually equivalent to
    `finish (List.fold_left step (begin init) xs)` in every Flick context. -/
theorem transient_fold_ctxEquiv {S : Sig} {nilK consK : Name}
    {beginTm finishTm updTm stepTm init : Tm}
    (spec : TransientSpec beginTm finishTm updTm stepTm)
    (hfin_head : NonDataHead finishTm)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hund : updTm.NoDrec)
    (xs : List Tm) (hvs : ∀ y ∈ xs, Value y) (hcs : ∀ y ∈ xs, y.Closed)
    (hnd : ∀ y ∈ xs, y.NoDrec) :
    CtxEquiv S
      (.app (.app (.app (listFoldLeftTm nilK consK) updTm) init) (listTm nilK consK xs))
      (.app finishTm
        (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
          (listTm nilK consK xs))) := by
  have hp₁ : PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) updTm) init) (listTm nilK consK xs))
      (xs.foldl spec.pUpd.eval init) :=
    listFoldLeft_psteps (nilK := nilK) (consK := consK) spec.pUpd init hinit hinitc xs hvs hcs
  have hbeg_val := spec.pBegin.eval_val init hinit
  have hbeg_cl := spec.pBegin.eval_closed init hinitc
  have hunf : PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
        (listTm nilK consK xs))
      (.app (.app (foldLoop nilK consK stepTm) (.app beginTm init)) (listTm nilK consK xs)) :=
    listFoldLeft_unfold spec.pStep.val spec.pStep.closed
  have hbeg : PSteps emptyRoots
      (.app (.app (foldLoop nilK consK stepTm) (.app beginTm init)) (listTm nilK consK xs))
      (.app (.app (foldLoop nilK consK stepTm) (spec.pBegin.eval init)) (listTm nilK consK xs)) :=
    PSteps.appL (PSteps.appR .fix (spec.pBegin.steps init hinit hinitc))
  have hfold : PSteps emptyRoots
      (.app (.app (foldLoop nilK consK stepTm) (spec.pBegin.eval init)) (listTm nilK consK xs))
      (xs.foldl spec.pStep.eval (spec.pBegin.eval init)) :=
    foldLoop_eval (nilK := nilK) (consK := consK) spec.pStep xs
      (spec.pBegin.eval init) hbeg_val hbeg_cl hvs hcs
  have hstep_val := foldl_eval_val spec.pStep xs (spec.pBegin.eval init) hbeg_val hvs
  have hstep_cl := foldl_eval_closed spec.pStep xs (spec.pBegin.eval init) hbeg_cl hcs
  have hp₂_raw : PSteps emptyRoots
      (.app finishTm
        (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
          (listTm nilK consK xs)))
      (spec.pFinish.eval (xs.foldl spec.pStep.eval (spec.pBegin.eval init))) :=
    (PSteps.appR spec.pFinish.val ((hunf.trans hbeg).trans hfold)).trans
      (spec.pFinish.steps _ hstep_val hstep_cl)
  have hsim : spec.pFinish.eval (xs.foldl spec.pStep.eval (spec.pBegin.eval init)) =
      xs.foldl spec.pUpd.eval init := by
    rw [foldl_transient_sim spec xs (spec.pBegin.eval init) hbeg_val hvs,
      spec.finish_begin init hinit]
  have hp₂ : PSteps emptyRoots
      (.app finishTm
        (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
          (listTm nilK consK xs)))
      (xs.foldl spec.pUpd.eval init) := hsim ▸ hp₂_raw
  have hval := foldl_eval_val spec.pUpd xs init hinit hvs
  have hnd₁ : Tm.NoDrec
      (.app (.app (.app (listFoldLeftTm nilK consK) updTm) init) (listTm nilK consK xs)) := by
    refine ⟨⟨⟨?_, hund⟩, hinitnd⟩, listTm_noDrec nilK consK xs hnd⟩
    simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
  have hnbv := (hp₁.noDrec hnd₁).noBadDrecOuter
  have hc₁ : Tm.Closed
      (.app (.app (.app (listFoldLeftTm nilK consK) updTm) init) (listTm nilK consK xs)) :=
    fun i hi => by
      simp only [Tm.Free] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact listFoldLeftTm_closed nilK consK i hi
      · exact spec.pUpd.closed i hi
      · exact hinitc i hi
      · exact listTm_closed nilK consK hcs i hi
  have hc₂ : Tm.Closed
      (.app finishTm
        (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
          (listTm nilK consK xs))) :=
    fun i hi => by
      simp only [Tm.Free] at hi
      rcases hi with hi | (((hi | hi) | (hi | hi)) | hi)
      · exact spec.pFinish.closed i hi
      · exact listFoldLeftTm_closed nilK consK i hi
      · exact spec.pStep.closed i hi
      · exact spec.pBegin.closed i hi
      · exact hinitc i hi
      · exact listTm_closed nilK consK hcs i hi
  have hnv₁ : ¬ Value
      (.app (.app (.app (listFoldLeftTm nilK consK) updTm) init) (listTm nilK consK xs)) := by
    intro hv
    cases hv with
    | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv₂ : ¬ Value
      (.app finishTm
        (.app (.app (.app (listFoldLeftTm nilK consK) stepTm) (.app beginTm init))
          (listTm nilK consK xs))) :=
    app_not_value hfin_head
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv₁ hnv₂ hc₁ hc₂ hp₁ hp₂

end Flick.Equiv
