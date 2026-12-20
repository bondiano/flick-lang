import Formal.Equiv.ListFuse.ZipDefs

namespace Flick.Equiv

/-! ## Fused callback specs for `zip` / `zip_with` (`#2120`) -/

section ZipSpecs

variable {pairK : Name}

def fusedZipFoldStep_spec {g : Tm} (pg : PureFn2 g) :
    PureFn3 (fusedZipFoldStep pairK g) where
  val := .lam
  closed := fun i hi => by
    simp [fusedZipFoldStep, pairTm, Tm.Free, Tm.Closed.free_iff pg.closed] at hi
  eval acc x y := pg.eval acc (pairTm pairK x y)
  eval_val acc x y hacc hx hy := pg.eval_val acc (pairTm pairK x y) hacc (pairTm_value pairK hx hy)
  eval_closed acc x y hacc hx hy := pg.eval_closed acc (pairTm pairK x y) hacc (pairTm_closed pairK hx hy)
  steps acc x y hacc haccc hx hxc hy hyc := by
    refine (PSteps.appL (PSteps.appL (PSteps.head (.beta hacc)))).trans ?_
    simp [pairTm, Tm.subst, Tm.rename, inst, liftS, pg.closed.subst, haccc.rename]
    refine (PSteps.appL (PSteps.head (.beta hx))).trans ?_
    simp [Tm.subst, inst, liftS, pg.closed.subst, haccc.subst, hxc.rename]
    refine (PSteps.head (.beta hy)).trans ?_
    simp [Tm.subst, inst, pg.closed.subst, haccc.subst, hxc.subst]
    exact pg.steps acc (pairTm pairK x y) hacc haccc (pairTm_value pairK hx hy) (pairTm_closed pairK hxc hyc)

def fusedZipMapFoldStep_spec {g f : Tm} (pf : PureFn f) (pg : PureFn2 g) :
    PureFn3 (fusedZipMapFoldStep pairK g f) where
  val := .lam
  closed := fun i hi => by
    simp [fusedZipMapFoldStep, pairTm, Tm.Free, Tm.Closed.free_iff pg.closed, Tm.Closed.free_iff pf.closed] at hi
  eval acc x y := pg.eval acc (pf.eval (pairTm pairK x y))
  eval_val acc x y hacc hx hy :=
    pg.eval_val acc (pf.eval (pairTm pairK x y)) hacc (pf.eval_val _ (pairTm_value pairK hx hy))
  eval_closed acc x y hacc hx hy :=
    pg.eval_closed acc (pf.eval (pairTm pairK x y)) hacc (pf.eval_closed _ (pairTm_closed pairK hx hy))
  steps acc x y hacc haccc hx hxc hy hyc := by
    have hb : PSteps emptyRoots
        (.app (.app (.app (fusedZipMapFoldStep pairK g f) acc) x) y)
        (.app (.app g acc) (.app f (pairTm pairK x y))) := by
      refine (PSteps.appL (PSteps.appL (PSteps.head (.beta hacc)))).trans ?_
      simp [pairTm, Tm.subst, Tm.rename, inst, liftS, pg.closed.subst, pf.closed.subst, haccc.rename]
      refine (PSteps.appL (PSteps.head (.beta hx))).trans ?_
      simp [Tm.subst, inst, liftS, pg.closed.subst, pf.closed.subst, haccc.subst, hxc.rename]
      refine (PSteps.head (.beta hy)).trans ?_
      simp [Tm.subst, inst, pg.closed.subst, pf.closed.subst, haccc.subst, hxc.subst]
      exact .refl
    have hp := PSteps.appL (a := .app f (pairTm pairK x y)) (pg.steps_part acc hacc haccc)
    have hf := PSteps.appR (pg.part_val acc hacc)
      (pf.steps (pairTm pairK x y) (pairTm_value pairK hx hy) (pairTm_closed pairK hxc hyc))
    have hfin := pg.steps_app acc (pf.eval (pairTm pairK x y)) hacc haccc
      (pf.eval_val _ (pairTm_value pairK hx hy)) (pf.eval_closed _ (pairTm_closed pairK hxc hyc))
    exact hb.trans (hp.trans (hf.trans hfin))

def fusedZipWithFoldStep_spec {g f : Tm} (pf : PureFn2 f) (pg : PureFn2 g) :
    PureFn3 (fusedZipWithFoldStep g f) where
  val := .lam
  closed := fun i hi => by
    simp [fusedZipWithFoldStep, Tm.Free, Tm.Closed.free_iff pg.closed, Tm.Closed.free_iff pf.closed] at hi
  eval acc x y := pg.eval acc (pf.eval x y)
  eval_val acc x y hacc hx hy := pg.eval_val acc (pf.eval x y) hacc (pf.eval_val x y hx hy)
  eval_closed acc x y hacc hx hy := pg.eval_closed acc (pf.eval x y) hacc (pf.eval_closed x y hx hy)
  steps acc x y hacc haccc hx hxc hy hyc := by
    have hb : PSteps emptyRoots
        (.app (.app (.app (fusedZipWithFoldStep g f) acc) x) y)
        (.app (.app g acc) (.app (.app f x) y)) := by
      refine (PSteps.appL (PSteps.appL (PSteps.head (.beta hacc)))).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, pg.closed.subst, pf.closed.subst, haccc.rename]
      refine (PSteps.appL (PSteps.head (.beta hx))).trans ?_
      simp [Tm.subst, inst, liftS, pg.closed.subst, pf.closed.subst, haccc.subst, hxc.rename]
      refine (PSteps.head (.beta hy)).trans ?_
      simp [Tm.subst, inst, pg.closed.subst, pf.closed.subst, haccc.subst, hxc.subst]
      exact .refl
    have hp := PSteps.appL (a := .app (.app f x) y) (pg.steps_part acc hacc haccc)
    have hf := PSteps.appR (pg.part_val acc hacc) (pf.steps x y hx hxc hy hyc)
    have hfin := pg.steps_app acc (pf.eval x y) hacc haccc
      (pf.eval_val x y hx hy) (pf.eval_closed x y hxc hyc)
    exact hb.trans (hp.trans (hf.trans hfin))

def fusedZipAllPred_spec {p : Tm} (pp : PurePred p) :
    PurePred2 (fusedZipAllPred pairK p) where
  val := .lam
  closed := fun i hi => by
    simp [fusedZipAllPred, pairTm, Tm.Free, Tm.Closed.free_iff pp.closed] at hi
  eval x y := pp.eval (pairTm pairK x y)
  steps x y hx hxc hy hyc := by
    refine (PSteps.appL (PSteps.head (.beta hx))).trans ?_
    simp [pairTm, Tm.subst, inst, liftS, pp.closed.subst, hxc.rename]
    refine (PSteps.head (.beta hy)).trans ?_
    simp [Tm.subst, inst, pp.closed.subst, hxc.subst]
    exact pp.steps (pairTm pairK x y) (pairTm_value pairK hx hy) (pairTm_closed pairK hxc hyc)

end ZipSpecs

end Flick.Equiv
