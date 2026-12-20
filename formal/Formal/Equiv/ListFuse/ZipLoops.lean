import Formal.Equiv.ListFuse.ZipDefs

namespace Flick.Equiv

/-! ## Loop evaluation and fused callback specs for `zip` / `zip_with` (`#2120`) -/

section ZipLoops

variable {nilK consK pairK : Name}

theorem allLoop_eval {p : Tm} (pp : PurePred p) :
    ∀ (xs : List Tm), (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      PSteps emptyRoots (.app (allLoop nilK consK p) (listTm nilK consK xs))
        (.lit (.bool (xs.all pp.eval)))
  | [], _, _ => by
    have hfix : PSteps emptyRoots (.app (allLoop nilK consK p) (nilTm nilK))
        ((allBody nilK consK p).subst (inst [nilTm nilK, allLoop nilK consK p])) :=
      PSteps.head (.fix (nilTm_value nilK))
    refine hfix.trans ?_
    simp [allBody, ifTm, Tm.subst, inst, liftS, patNil, patCons, Pat.spine, Pat.binds, pp.closed.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [Tm.subst]
    exact .refl
  | x :: xt, hvx, hcx => by
    have hx : Value x := hvx x (by simp)
    have hxtv : Value (listTm nilK consK xt) :=
      listTm_value nilK consK fun a ha => hvx a (by simp [ha])
    have hxv : Value (consTm consK x (listTm nilK consK xt)) := consTm_value consK hx hxtv
    have hlc := allLoop_closed (nilK := nilK) (consK := consK) pp.closed
    have hstep1 : PSteps emptyRoots
        (.app (allLoop nilK consK p) (consTm consK x (listTm nilK consK xt)))
        (ifTm (.app p x) (.app (allLoop nilK consK p) (listTm nilK consK xt)) (.lit (.bool false))) := by
      have hfix : PSteps emptyRoots
          (.app (allLoop nilK consK p) (consTm consK x (listTm nilK consK xt)))
          ((allBody nilK consK p).subst
            (inst [consTm consK x (listTm nilK consK xt), allLoop nilK consK p])) :=
        PSteps.head (.fix hxv)
      refine hfix.trans ?_
      simp [allBody, ifTm, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        consTm, pp.closed.subst, hlc.rename]
      refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
      simp [Tm.subst, inst, liftS, pp.closed.subst, hlc.subst, Pat.binds, rename_id']
      exact .refl
    cases hcond : pp.eval x with
    | true =>
      have hp_true : PSteps emptyRoots (.app p x) (.lit (.bool true)) := by
        simpa [hcond] using pp.steps x hx (hcx x (by simp))
      have ih := allLoop_eval pp xt (fun a ha => hvx a (by simp [ha])) (fun a ha => hcx a (by simp [ha]))
      simpa [List.all, hcond, listTm] using hstep1.trans ((ifTm_true hp_true).trans ih)
    | false =>
      have hp_false : PSteps emptyRoots (.app p x) (.lit (.bool false)) := by
        simpa [hcond] using pp.steps x hx (hcx x (by simp))
      simpa [List.all, hcond, listTm] using hstep1.trans (ifTm_false hp_false)

theorem listAll_app_psteps {p xs_tm : Tm} {xs' : List Tm} (pp : PurePred p)
    (hxs_tm : PSteps emptyRoots xs_tm (listTm nilK consK xs'))
    (hvs' : ∀ x ∈ xs', Value x) (hcs' : ∀ x ∈ xs', x.Closed) :
    PSteps emptyRoots (.app (.app (listAllTm nilK consK) p) xs_tm)
      (.lit (.bool (xs'.all pp.eval))) := by
  have hunfold : PSteps emptyRoots (.app (.app (listAllTm nilK consK) p) xs_tm)
      (.app (allLoop nilK consK p) xs_tm) := by
    refine (PSteps.appL (PSteps.head (.beta pp.val))).trans ?_
    simp [allLoop, allBody, ifTm, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine,
      Pat.binds, pp.closed.rename]
    exact .refl
  exact hunfold.trans ((PSteps.appR .fix hxs_tm).trans (allLoop_eval pp xs' hvs' hcs'))

theorem zipFold3Loop_eval {h : Tm} (ph : PureFn3 h) :
    ∀ (xs ys : List Tm) (init : Tm), Value init → init.Closed →
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      (∀ y ∈ ys, Value y) → (∀ y ∈ ys, y.Closed) →
      PSteps emptyRoots
        (.app (.app (.app (zipFold3Loop nilK consK h) init) (listTm nilK consK xs)) (listTm nilK consK ys))
        ((xs.zip ys).foldl (fun acc p => ph.eval acc p.1 p.2) init)
  | [], ys, init, hinit, hinitc, _, _, hvy, _ => by
    have hyv := listTm_value nilK consK hvy
    have hlc := zipFold3Loop_closed (nilK := nilK) (consK := consK) ph.closed
    have hfix : PSteps emptyRoots (.app (zipFold3Loop nilK consK h) init)
        ((zipFold3Body nilK consK h).subst (inst [init, zipFold3Loop nilK consK h])) :=
      PSteps.head (.fix hinit)
    refine (PSteps.appL (PSteps.appL hfix)).trans ?_
    simp [zipFold3Body, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      ph.closed.subst, hlc.rename, hinitc.rename]
    refine (PSteps.appL (PSteps.head (.beta (nilTm_value nilK)))).trans ?_
    simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, nilTm, ph.closed.subst, hlc.subst,
      hinitc.subst]
    refine (PSteps.head (.beta hyv)).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [hinitc.subst]
    exact .refl
  | x :: xt, [], init, hinit, hinitc, hvx, hcx, _, _ => by
    have hxv := listTm_value nilK consK hvx
    have hxcl := listTm_closed nilK consK hcx
    have hlc := zipFold3Loop_closed (nilK := nilK) (consK := consK) ph.closed
    have hfix : PSteps emptyRoots (.app (zipFold3Loop nilK consK h) init)
        ((zipFold3Body nilK consK h).subst (inst [init, zipFold3Loop nilK consK h])) :=
      PSteps.head (.fix hinit)
    refine (PSteps.appL (PSteps.appL hfix)).trans ?_
    simp [zipFold3Body, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      ph.closed.subst, hlc.rename, hinitc.rename]
    refine (PSteps.appL (PSteps.head (.beta hxv))).trans ?_
    simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst,
      hxcl.rename]
    refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst, hxcl.subst]
    refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
    refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
    simp [Tm.subst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [hinitc.subst]
    exact .refl
  | x :: xt, y :: yt, init, hinit, hinitc, hvx, hcx, hvy, hcy => by
    have hx : Value x := hvx x (by simp)
    have hy : Value y := hvy y (by simp)
    have hxtv : Value (listTm nilK consK xt) :=
      listTm_value nilK consK fun a ha => hvx a (by simp [ha])
    have hytv : Value (listTm nilK consK yt) :=
      listTm_value nilK consK fun b hb => hvy b (by simp [hb])
    have hxv : Value (consTm consK x (listTm nilK consK xt)) := consTm_value consK hx hxtv
    have hyv : Value (consTm consK y (listTm nilK consK yt)) := consTm_value consK hy hytv
    have hlc := zipFold3Loop_closed (nilK := nilK) (consK := consK) ph.closed
    have hxc : x.Closed := hcx x (by simp)
    have hxtc : (listTm nilK consK xt).Closed :=
      listTm_closed nilK consK fun a ha => hcx a (by simp [ha])
    have hyc : y.Closed := hcy y (by simp)
    have hycl : (consTm consK y (listTm nilK consK yt)).Closed := listTm_closed nilK consK hcy
    have hstep1 : PSteps emptyRoots
        (.app (.app (.app (zipFold3Loop nilK consK h) init) (consTm consK x (listTm nilK consK xt)))
          (consTm consK y (listTm nilK consK yt)))
        (.app (.app (.app (zipFold3Loop nilK consK h) (.app (.app (.app h init) x) y))
          (listTm nilK consK xt)) (listTm nilK consK yt)) := by
      have hfix : PSteps emptyRoots (.app (zipFold3Loop nilK consK h) init)
          ((zipFold3Body nilK consK h).subst (inst [init, zipFold3Loop nilK consK h])) :=
        PSteps.head (.fix hinit)
      refine (PSteps.appL (PSteps.appL hfix)).trans ?_
      simp [zipFold3Body, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        ph.closed.subst, hlc.rename, hinitc.rename]
      refine (PSteps.appL (PSteps.head (.beta hxv))).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, consTm, ph.closed.subst, hlc.subst,
        hinitc.subst, hxc.rename, hxtc.rename]
      refine (PSteps.head (.beta hyv)).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst,
        hxc.subst, hxtc.subst, hycl.rename]
      refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
      simp [Tm.subst, inst, liftS, Pat.binds, ph.closed.subst, hlc.subst, hinitc.subst,
        hycl.subst, hxc.rename, hxtc.rename]
      refine (PSteps.head (.matchNo hyv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hyv (matchP_patCons consK y (listTm nilK consK yt)))).trans ?_
      simp [Tm.subst, inst, ph.closed.subst, hlc.subst, hinitc.subst, hxc.subst, hxtc.subst]
      exact .refl
    have hstep2 : PSteps emptyRoots
        (.app (.app (.app (zipFold3Loop nilK consK h) (.app (.app (.app h init) x) y))
          (listTm nilK consK xt)) (listTm nilK consK yt))
        (.app (.app (.app (zipFold3Loop nilK consK h) (ph.eval init x y))
          (listTm nilK consK xt)) (listTm nilK consK yt)) :=
      PSteps.appL (PSteps.appL (PSteps.appR .fix (ph.steps init x y hinit hinitc hx hxc hy hyc)))
    have ih := zipFold3Loop_eval ph xt yt (ph.eval init x y)
      (ph.eval_val init x y hinit hx hy) (ph.eval_closed init x y hinitc hxc hyc)
      (fun a ha => hvx a (by simp [ha])) (fun a ha => hcx a (by simp [ha]))
      (fun b hb => hvy b (by simp [hb])) (fun b hb => hcy b (by simp [hb]))
    exact hstep1.trans (hstep2.trans ih)

theorem zipAll2Loop_eval {p : Tm} (pp : PurePred2 p) :
    ∀ (xs ys : List Tm),
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      (∀ y ∈ ys, Value y) → (∀ y ∈ ys, y.Closed) →
      PSteps emptyRoots
        (.app (.app (zipAll2Loop nilK consK p) (listTm nilK consK xs)) (listTm nilK consK ys))
        (.lit (.bool ((xs.zip ys).all fun q => pp.eval q.1 q.2)))
  | [], ys, _, _, hvy, _ => by
    have hyv := listTm_value nilK consK hvy
    have hlc := zipAll2Loop_closed (nilK := nilK) (consK := consK) pp.closed
    have hfix : PSteps emptyRoots (.app (zipAll2Loop nilK consK p) (nilTm nilK))
        ((zipAll2Body nilK consK p).subst (inst [nilTm nilK, zipAll2Loop nilK consK p])) :=
      PSteps.head (.fix (nilTm_value nilK))
    refine (PSteps.appL hfix).trans ?_
    simp [zipAll2Body, ifTm, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      pp.closed.subst, hlc.rename]
    refine (PSteps.head (.beta hyv)).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, pp.closed.subst, hlc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [Tm.subst]
    exact .refl
  | x :: xt, [], hvx, hcx, _, _ => by
    have hxv := listTm_value nilK consK hvx
    have hxcl := listTm_closed nilK consK hcx
    have hlc := zipAll2Loop_closed (nilK := nilK) (consK := consK) pp.closed
    have hfix : PSteps emptyRoots (.app (zipAll2Loop nilK consK p) (listTm nilK consK (x :: xt)))
        ((zipAll2Body nilK consK p).subst (inst [listTm nilK consK (x :: xt), zipAll2Loop nilK consK p])) :=
      PSteps.head (.fix hxv)
    refine (PSteps.appL hfix).trans ?_
    simp [zipAll2Body, ifTm, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      pp.closed.subst, hlc.rename, hxcl.rename]
    refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, pp.closed.subst, hlc.subst, hxcl.subst]
    refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
    refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
    simp [Tm.subst, liftS, Pat.binds, pp.closed.subst, hlc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [Tm.subst]
    exact .refl
  | x :: xt, y :: yt, hvx, hcx, hvy, hcy => by
    have hx : Value x := hvx x (by simp)
    have hy : Value y := hvy y (by simp)
    have hxtv : Value (listTm nilK consK xt) :=
      listTm_value nilK consK fun a ha => hvx a (by simp [ha])
    have hytv : Value (listTm nilK consK yt) :=
      listTm_value nilK consK fun b hb => hvy b (by simp [hb])
    have hxv : Value (consTm consK x (listTm nilK consK xt)) := consTm_value consK hx hxtv
    have hyv : Value (consTm consK y (listTm nilK consK yt)) := consTm_value consK hy hytv
    have hlc := zipAll2Loop_closed (nilK := nilK) (consK := consK) pp.closed
    have hxc : x.Closed := hcx x (by simp)
    have hxtc : (listTm nilK consK xt).Closed :=
      listTm_closed nilK consK fun a ha => hcx a (by simp [ha])
    have hyc : y.Closed := hcy y (by simp)
    have hycl : (consTm consK y (listTm nilK consK yt)).Closed := listTm_closed nilK consK hcy
    have hstep1 : PSteps emptyRoots
        (.app (.app (zipAll2Loop nilK consK p) (consTm consK x (listTm nilK consK xt)))
          (consTm consK y (listTm nilK consK yt)))
        (ifTm (.app (.app p x) y)
          (.app (.app (zipAll2Loop nilK consK p) (listTm nilK consK xt)) (listTm nilK consK yt))
          (.lit (.bool false))) := by
      have hfix : PSteps emptyRoots
          (.app (zipAll2Loop nilK consK p) (consTm consK x (listTm nilK consK xt)))
          ((zipAll2Body nilK consK p).subst
            (inst [consTm consK x (listTm nilK consK xt), zipAll2Loop nilK consK p])) :=
        PSteps.head (.fix hxv)
      refine (PSteps.appL hfix).trans ?_
      simp [zipAll2Body, ifTm, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        consTm, pp.closed.subst, hlc.rename, hxc.rename, hxtc.rename]
      refine (PSteps.head (.beta hyv)).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, pp.closed.subst, hlc.subst,
        hxc.subst, hxtc.subst, hycl.rename]
      refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
      simp [Tm.subst, inst, liftS, Pat.binds, pp.closed.subst, hlc.subst,
        hycl.subst, hxc.rename, hxtc.rename]
      refine (PSteps.head (.matchNo hyv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hyv (matchP_patCons consK y (listTm nilK consK yt)))).trans ?_
      simp [Tm.subst, inst, liftS, pp.closed.subst, hlc.subst, hxc.subst, hxtc.subst,
        Pat.binds, rename_id']
      exact .refl
    cases hcond : pp.eval x y with
    | true =>
      have hp_true : PSteps emptyRoots (.app (.app p x) y) (.lit (.bool true)) := by
        simpa [hcond] using pp.steps x y hx hxc hy hyc
      have ih := zipAll2Loop_eval pp xt yt
        (fun a ha => hvx a (by simp [ha])) (fun a ha => hcx a (by simp [ha]))
        (fun b hb => hvy b (by simp [hb])) (fun b hb => hcy b (by simp [hb]))
      simpa [List.zip, List.all, hcond, listTm] using hstep1.trans ((ifTm_true hp_true).trans ih)
    | false =>
      have hp_false : PSteps emptyRoots (.app (.app p x) y) (.lit (.bool false)) := by
        simpa [hcond] using pp.steps x y hx hxc hy hyc
      simpa [List.zip, List.all, hcond, listTm] using hstep1.trans (ifTm_false hp_false)

end ZipLoops

end Flick.Equiv
