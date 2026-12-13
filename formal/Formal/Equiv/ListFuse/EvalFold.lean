import Formal.Equiv.ListFuse.EvalMap

namespace Flick.Equiv

section EvalLaws

variable {nilK consK : Name} (hne : nilK ≠ consK)

def foldBody (nilK consK : Name) (g : Tm) : Tm :=
  .lam (.match_ (.var 0)
    (.acons (patNil nilK) (.var 1)
    (.acons (patCons consK)
      (.app (.app (.var 4) (.app (.app g (.var 3)) (.var 0))) (.var 1))
    .anil)))

def foldLoop (nilK consK : Name) (g : Tm) : Tm :=
  .fix (foldBody nilK consK g)

theorem foldLoop_closed {g : Tm} (hg : g.Closed) : (foldLoop nilK consK g).Closed := by
  intro i hi
  simp [foldLoop, foldBody, Tm.Free, patNil, patCons, Pat.spine, Tm.Closed.free_iff hg] at hi

theorem listFoldLeft_unfold {g init xs : Tm} (hg : Value g) (hgc : g.Closed) :
    PSteps emptyRoots (.app (.app (.app (listFoldLeftTm nilK consK) g) init) xs)
      (.app (.app (foldLoop nilK consK g) init) xs) := by
  refine PSteps.appL (PSteps.appL (PSteps.head (.beta hg))) |>.trans ?_
  simp [foldLoop, foldBody, Tm.subst, liftS, inst, hgc.rename, patNil, patCons,
    Pat.spine, Pat.binds]
  exact .refl

theorem foldLoop_eval {g : Tm} (pg : PureFn2 g) :
    ∀ (xs : List Tm) (init : Tm), Value init → init.Closed →
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      PSteps emptyRoots (.app (.app (foldLoop nilK consK g) init) (listTm nilK consK xs))
        (xs.foldl pg.eval init)
  | [], init, hinit, hinitc, _, _ => by
    have hfix : PSteps emptyRoots (.app (foldLoop nilK consK g) init)
        ((foldBody nilK consK g).subst (inst [init, foldLoop nilK consK g])) :=
      PSteps.head (.fix hinit)
    refine (PSteps.appL hfix).trans ?_
    simp [foldBody, Tm.subst, liftS, inst, pg.closed.subst, hinitc.rename, patNil, patCons, Pat.spine]
    refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [hinitc.subst]
    exact .refl
  | hd :: tl, init, hinit, hinitc, hvs, hcs => by
    have hhd : Value hd := hvs hd (by simp)
    have htl : Value (listTm nilK consK tl) := listTm_value nilK consK fun y hy => hvs y (by simp [hy])
    have hxs : Value (consTm consK hd (listTm nilK consK tl)) := consTm_value consK hhd htl
    have hflc := foldLoop_closed (nilK := nilK) (consK := consK) pg.closed
    have hnext_val := pg.eval_val init hd hinit hhd
    have hnext_cl := pg.eval_closed init hd hinitc (hcs hd (by simp))
    have hstep1 : PSteps emptyRoots
        (.app (.app (foldLoop nilK consK g) init) (consTm consK hd (listTm nilK consK tl)))
        (.app (.app (foldLoop nilK consK g) (.app (.app g init) hd)) (listTm nilK consK tl)) := by
      have hfix : PSteps emptyRoots (.app (foldLoop nilK consK g) init)
          ((foldBody nilK consK g).subst (inst [init, foldLoop nilK consK g])) :=
        PSteps.head (.fix hinit)
      refine (PSteps.appL hfix).trans ?_
      simp [foldBody, Tm.subst, liftS, inst, pg.closed.subst, hinitc.rename, patNil, patCons, Pat.spine]
      refine (PSteps.head (.beta hxs)).trans ?_
      simp [Tm.subst, inst, liftS, pg.closed.subst, hflc.rename, hflc.subst, hinitc.subst,
        Pat.binds, consTm]
      refine (PSteps.head (.matchNo hxs (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxs (matchP_patCons consK hd (listTm nilK consK tl)))).trans ?_
      simp [Tm.subst, inst, pg.closed.subst, hflc.subst, hinitc.subst]
      exact .refl
    have hstep2 : PSteps emptyRoots
        (.app (.app (foldLoop nilK consK g) (.app (.app g init) hd)) (listTm nilK consK tl))
        (.app (.app (foldLoop nilK consK g) (pg.eval init hd)) (listTm nilK consK tl)) :=
      PSteps.appL (PSteps.appR .fix (pg.steps init hd hinit hinitc hhd (hcs hd (by simp))))
    have hrest := foldLoop_eval pg tl (pg.eval init hd) hnext_val hnext_cl
      (fun y hy => hvs y (by simp [hy])) (fun y hy => hcs y (by simp [hy]))
    exact hstep1.trans (hstep2.trans hrest)

theorem listFoldLeft_psteps {g : Tm} (pg : PureFn2 g) (init : Tm) (hinit : Value init)
    (hinitc : init.Closed) (xs : List Tm) (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    PSteps emptyRoots (.app (.app (.app (listFoldLeftTm nilK consK) g) init) (listTm nilK consK xs))
      (xs.foldl pg.eval init) :=
  (listFoldLeft_unfold pg.val pg.closed).trans (foldLoop_eval pg xs init hinit hinitc hvs hcs)

/-! ### Pure `PureFn2` specs for fused callbacks and fusion equalities -/

def fusedMapFoldFn_spec {g f : Tm} (pf : PureFn f) (pg : PureFn2 g) :
    PureFn2 (fusedMapFoldFn g f) where
  val := .lam
  closed := fun i hi => by
    simp [fusedMapFoldFn, Tm.Free] at hi
    rcases hi with h | h
    · exact pg.closed _ h
    · exact pf.closed _ h
  part acc := .lam (.app (.app g acc) (.app f (.var 0)))
  part_val _ _ := .lam
  part_closed acc haccc i hi := by
    simp [Tm.Free] at hi
    rcases hi with (h | h) | h
    · exact pg.closed _ h
    · exact haccc _ h
    · exact pf.closed _ h
  steps_part acc hacc haccc := by
    refine (PSteps.head (.beta hacc)).trans ?_
    simp [Tm.subst, inst, liftS, pg.closed.subst, pf.closed.subst, haccc.rename]
    exact .refl
  eval acc x := pg.eval acc (pf.eval x)
  eval_val acc x hacc hx := pg.eval_val acc (pf.eval x) hacc (pf.eval_val x hx)
  eval_closed acc x hacc hx := pg.eval_closed acc (pf.eval x) hacc (pf.eval_closed x hx)
  steps_app acc x hacc haccc hx hxc := by
    have hb : PSteps emptyRoots
        (.app (.lam (.app (.app g acc) (.app f (.var 0)))) x)
        (.app (.app g acc) (.app f x)) := by
      refine (PSteps.head (.beta hx)).trans ?_
      simp [Tm.subst, inst, pg.closed.subst, pf.closed.subst, haccc.subst]
      exact .refl
    have hp := PSteps.appL (a := .app f x) (pg.steps_part acc hacc haccc)
    have hf := PSteps.appR (pg.part_val acc hacc) (pf.steps x hx hxc)
    have hfin := pg.steps_app acc (pf.eval x) hacc haccc (pf.eval_val x hx) (pf.eval_closed x hxc)
    exact hb.trans (hp.trans (hf.trans hfin))

def fusedFilterFoldFn_spec {p g : Tm} (pp : PurePred p) (pg : PureFn2 g) :
    PureFn2 (fusedFilterFoldFn p g) where
  val := .lam
  closed := fun i hi => by
    simp [fusedFilterFoldFn, ifTm, Tm.Free, Pat.binds] at hi
    rcases hi with h | h
    · exact pp.closed _ h
    · exact pg.closed _ h
  part acc := .lam (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc)
  part_val _ _ := .lam
  part_closed acc haccc i hi := by
    simp [ifTm, Tm.Free, Pat.binds, Tm.Closed.free_iff pp.closed, Tm.Closed.free_iff pg.closed,
      Tm.Closed.free_iff haccc] at hi
  steps_part acc hacc haccc := by
    refine (PSteps.head (.beta hacc)).trans ?_
    simp [ifTm, Tm.subst, inst, liftS, pp.closed.subst, pg.closed.subst, haccc.rename, Pat.binds]
    exact .refl
  eval acc x := if pp.eval x then pg.eval acc x else acc
  eval_val acc x hacc hx := by
    split
    · exact pg.eval_val acc x hacc hx
    · exact hacc
  eval_closed acc x hacc hx := by
    split
    · exact pg.eval_closed acc x hacc hx
    · exact hacc
  steps_app acc x hacc haccc hx hxc := by
    have hb : PSteps emptyRoots
        (.app (.lam (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc)) x)
        (ifTm (.app p x) (.app (.app g acc) x) acc) := by
      refine (PSteps.head (.beta hx)).trans ?_
      simp [ifTm, Tm.subst, inst, liftS, pp.closed.subst, pg.closed.subst, haccc.subst, rename_id']
      exact .refl
    cases hcond : pp.eval x with
    | true =>
      have hp_true : PSteps emptyRoots (.app p x) (.lit (.bool true)) := by
        simpa [hcond] using pp.steps x hx hxc
      have hif : PSteps emptyRoots (ifTm (.app p x) (.app (.app g acc) x) acc) (.app (.app g acc) x) :=
        ifTm_true hp_true
      simpa [hcond] using hb.trans (hif.trans (pg.steps acc x hacc haccc hx hxc))
    | false =>
      have hp_false : PSteps emptyRoots (.app p x) (.lit (.bool false)) := by
        simpa [hcond] using pp.steps x hx hxc
      have hif : PSteps emptyRoots (ifTm (.app p x) (.app (.app g acc) x) acc) acc :=
        ifTm_false hp_false
      simpa [hcond] using hb.trans hif

def fusedMapFilterFoldFn_spec {f p g : Tm} (pf : PureFn f) (pp : PurePred p) (pg : PureFn2 g) :
    PureFn2 (fusedMapFilterFoldFn f p g) where
  val := .lam
  closed := fun i hi => by
    simp [fusedMapFilterFoldFn, ifTm, Tm.Free, Pat.binds] at hi
    rcases hi with h | h | h
    · exact pf.closed _ h
    · exact pp.closed _ h
    · exact pg.closed _ h
  part acc := .lam (.let_ (.app f (.var 0))
    (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc))
  part_val _ _ := .lam
  part_closed acc haccc i hi := by
    simp [ifTm, Tm.Free, Pat.binds, Tm.Closed.free_iff pf.closed, Tm.Closed.free_iff pp.closed,
      Tm.Closed.free_iff pg.closed, Tm.Closed.free_iff haccc] at hi
  steps_part acc hacc haccc := by
    refine (PSteps.head (.beta hacc)).trans ?_
    simp [ifTm, Tm.subst, inst, liftS, pf.closed.subst, pp.closed.subst,
      pg.closed.subst, haccc.rename, Pat.binds]
    exact .refl
  eval acc x := let y := pf.eval x; if pp.eval y then pg.eval acc y else acc
  eval_val acc x hacc hx := by
    dsimp only
    split
    · exact pg.eval_val acc (pf.eval x) hacc (pf.eval_val x hx)
    · exact hacc
  eval_closed acc x hacc hx := by
    dsimp only
    split
    · exact pg.eval_closed acc (pf.eval x) hacc (pf.eval_closed x hx)
    · exact hacc
  steps_app acc x hacc haccc hx hxc := by
    have hb : PSteps emptyRoots
        (.app (.lam (.let_ (.app f (.var 0))
          (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc))) x)
        (.let_ (.app f x)
          (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc)) := by
      refine (PSteps.head (.beta hx)).trans ?_
      simp [ifTm, Tm.subst, inst, liftS, pf.closed.subst, pp.closed.subst, pg.closed.subst,
        haccc.subst, Pat.binds]
      exact .refl
    have hletL := PSteps.letL (b := ifTm (.app p (.var 0))
      (.app (.app g acc) (.var 0)) acc) (pf.steps x hx hxc)
    let y := pf.eval x
    have hy : Value y := pf.eval_val x hx
    have hyc : y.Closed := pf.eval_closed x hxc
    have hletV : PSteps emptyRoots
        (.let_ y (ifTm (.app p (.var 0)) (.app (.app g acc) (.var 0)) acc))
        (ifTm (.app p y) (.app (.app g acc) y) acc) := by
      refine (PSteps.head (.let_ hy)).trans ?_
      simp [ifTm, Tm.subst, inst, liftS, pp.closed.subst, pg.closed.subst, haccc.subst,
        Pat.binds, rename_id']
      exact .refl
    have hrest : PSteps emptyRoots (ifTm (.app p y) (.app (.app g acc) y) acc)
        (if pp.eval y then pg.eval acc y else acc) := by
      cases hcond : pp.eval y with
      | true =>
        have hp_true : PSteps emptyRoots (.app p y) (.lit (.bool true)) := by
          simpa [hcond] using pp.steps y hy hyc
        have hif : PSteps emptyRoots (ifTm (.app p y) (.app (.app g acc) y) acc)
            (.app (.app g acc) y) :=
          ifTm_true hp_true
        simpa [hcond] using hif.trans (pg.steps acc y hacc haccc hy hyc)
      | false =>
        have hp_false : PSteps emptyRoots (.app p y) (.lit (.bool false)) := by
          simpa [hcond] using pp.steps y hy hyc
        have hif : PSteps emptyRoots (ifTm (.app p y) (.app (.app g acc) y) acc) acc :=
          ifTm_false hp_false
        simpa [hcond] using hif
    exact hb.trans (hletL.trans (hletV.trans hrest))


end EvalLaws

end Flick.Equiv
