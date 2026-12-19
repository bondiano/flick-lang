import Formal.Equiv.ListFuse.Equiv

namespace Flick.Equiv

/-! ## Pure `zip`, `zip_with`, and `all` definitions and producer lemmas (`#2120`) -/

section ZipDefs

variable (nilK consK pairK : Name)

def pairTm (x y : Tm) : Tm := .app (.app (.ctor pairK) x) y

theorem pairTm_value {x y : Tm} (hx : Value x) (hy : Value y) : Value (pairTm pairK x y) :=
  .ctorApp (K := pairK) (.ctorApp (K := pairK) .ctor rfl hx) rfl hy

theorem pairTm_closed {x y : Tm} (hx : x.Closed) (hy : y.Closed) : (pairTm pairK x y).Closed := by
  intro i hi
  rcases hi with (hi | hi) | hi
  · cases hi
  · exact hx i hi
  · exact hy i hi

def zipBody : Tm :=
  .lam (.match_ (.var 1)
    (.acons (patNil nilK) (nilTm nilK)
    (.acons (patCons consK)
      (.match_ (.var 2)
        (.acons (patNil nilK) (nilTm nilK)
        (.acons (patCons consK)
          (consTm consK (pairTm pairK (.var 2) (.var 0)) (.app (.app (.var 6) (.var 3)) (.var 1)))
        .anil)))
    .anil)))

/-- `listZip xs ys`: pairs up to the shorter input. -/
def listZipTm : Tm := .fix (zipBody nilK consK pairK)

def zipWithBody (f : Tm) : Tm :=
  .lam (.match_ (.var 1)
    (.acons (patNil nilK) (nilTm nilK)
    (.acons (patCons consK)
      (.match_ (.var 2)
        (.acons (patNil nilK) (nilTm nilK)
        (.acons (patCons consK)
          (consTm consK (.app (.app f (.var 2)) (.var 0)) (.app (.app (.var 6) (.var 3)) (.var 1)))
        .anil)))
    .anil)))

def zipWithLoop (f : Tm) : Tm := .fix (zipWithBody nilK consK f)

/-- `listZipWith ys f xs`: matches Flick's `List.zip_with ys f xs` argument order. -/
def listZipWithTm : Tm :=
  .lam (.lam (.lam (.app (.app
    (.fix (.lam (.match_ (.var 1)
      (.acons (patNil nilK) (nilTm nilK)
      (.acons (patCons consK)
        (.match_ (.var 2)
          (.acons (patNil nilK) (nilTm nilK)
          (.acons (patCons consK)
            (consTm consK (.app (.app (.var 8) (.var 2)) (.var 0)) (.app (.app (.var 6) (.var 3)) (.var 1)))
          .anil)))
      .anil)))))
    (.var 0)) (.var 2))))

def allBody (p : Tm) : Tm :=
  .match_ (.var 0)
    (.acons (patNil nilK) (.lit (.bool true))
    (.acons (patCons consK)
      (ifTm (.app p (.var 0)) (.app (.var 3) (.var 1)) (.lit (.bool false)))
    .anil))

def allLoop (p : Tm) : Tm := .fix (allBody nilK consK p)

/-- `listAll p xs`: short-circuiting universal predicate. -/
def listAllTm : Tm :=
  .lam (.fix (.match_ (.var 0)
    (.acons (patNil nilK) (.lit (.bool true))
    (.acons (patCons consK)
      (ifTm (.app (.var 4) (.var 0)) (.app (.var 3) (.var 1)) (.lit (.bool false)))
    .anil))))

def zipFold3Body (g : Tm) : Tm :=
  .lam (.lam (.match_ (.var 1)
    (.acons (patNil nilK) (.var 2)
    (.acons (patCons consK)
      (.match_ (.var 2)
        (.acons (patNil nilK) (.var 4)
        (.acons (patCons consK)
          (.app (.app (.app (.var 7) (.app (.app (.app g (.var 6)) (.var 2)) (.var 0))) (.var 3)) (.var 1))
        .anil)))
    .anil))))

/-- Direct two-input fold without building pair lists. -/
def zipFold3Loop (g : Tm) : Tm := .fix (zipFold3Body nilK consK g)

def zipAll2Body (p : Tm) : Tm :=
  .lam (.match_ (.var 1)
    (.acons (patNil nilK) (.lit (.bool true))
    (.acons (patCons consK)
      (.match_ (.var 2)
        (.acons (patNil nilK) (.lit (.bool true))
        (.acons (patCons consK)
          (ifTm (.app (.app p (.var 2)) (.var 0)) (.app (.app (.var 6) (.var 3)) (.var 1)) (.lit (.bool false)))
        .anil)))
    .anil)))

/-- Direct two-input short-circuiting `all` without building pair lists. -/
def zipAll2Loop (p : Tm) : Tm := .fix (zipAll2Body nilK consK p)

/-- Fused 3-arg step `fun acc x y -> g acc (pair x y)`. -/
def fusedZipFoldStep (g : Tm) : Tm :=
  .lam (.lam (.lam (.app (.app g (.var 2)) (pairTm pairK (.var 1) (.var 0)))))

/-- Fused 3-arg step `fun acc x y -> g acc (f (pair x y))`. -/
def fusedZipMapFoldStep (g f : Tm) : Tm :=
  .lam (.lam (.lam (.app (.app g (.var 2)) (.app f (pairTm pairK (.var 1) (.var 0))))))

/-- Fused 3-arg step `fun acc x y -> g acc (f x y)`. -/
def fusedZipWithFoldStep (g f : Tm) : Tm :=
  .lam (.lam (.lam (.app (.app g (.var 2)) (.app (.app f (.var 1)) (.var 0)))))

/-- Fused 2-arg predicate `fun x y -> p (pair x y)`. -/
def fusedZipAllPred (p : Tm) : Tm :=
  .lam (.lam (.app p (pairTm pairK (.var 1) (.var 0))))

end ZipDefs

section ZipProducerEval

variable {nilK consK pairK : Name}

structure PureFn3 (h : Tm) where
  val : Value h
  closed : h.Closed
  eval : Tm → Tm → Tm → Tm
  eval_val : ∀ acc x y, Value acc → Value x → Value y → Value (eval acc x y)
  eval_closed : ∀ acc x y, acc.Closed → x.Closed → y.Closed → (eval acc x y).Closed
  steps : ∀ acc x y, Value acc → acc.Closed → Value x → x.Closed → Value y → y.Closed →
    PSteps emptyRoots (.app (.app (.app h acc) x) y) (eval acc x y)

structure PurePred2 (p : Tm) where
  val : Value p
  closed : p.Closed
  eval : Tm → Tm → Bool
  steps : ∀ x y, Value x → x.Closed → Value y → y.Closed →
    PSteps emptyRoots (.app (.app p x) y) (.lit (.bool (eval x y)))

theorem listZipTm_closed (nilK consK pairK : Name) : (listZipTm nilK consK pairK).Closed := by
  intro i hi
  simp [listZipTm, zipBody, Tm.Free, patNil, patCons, Pat.spine, nilTm, consTm, pairTm] at hi

theorem zipWithLoop_closed {f : Tm} (hf : f.Closed) : (zipWithLoop nilK consK f).Closed := by
  intro i hi
  simp [zipWithLoop, zipWithBody, Tm.Free, patNil, patCons, Pat.spine, nilTm, consTm,
    Tm.Closed.free_iff hf] at hi

theorem listZipWithTm_closed (nilK consK : Name) : (listZipWithTm nilK consK).Closed := by
  intro i hi
  simp [listZipWithTm, Tm.Free, patNil, patCons, Pat.spine, nilTm, consTm] at hi

theorem allLoop_closed {p : Tm} (hp : p.Closed) : (allLoop nilK consK p).Closed := by
  intro i hi
  simp [allLoop, allBody, ifTm, Tm.Free, patNil, patCons, Pat.spine, Tm.Closed.free_iff hp] at hi

theorem listAllTm_closed (nilK consK : Name) : (listAllTm nilK consK).Closed := by
  intro i hi
  simp [listAllTm, ifTm, Tm.Free, patNil, patCons, Pat.spine] at hi

theorem zipFold3Loop_closed {g : Tm} (hg : g.Closed) : (zipFold3Loop nilK consK g).Closed := by
  intro i hi
  simp [zipFold3Loop, zipFold3Body, Tm.Free, patNil, patCons, Pat.spine, Tm.Closed.free_iff hg] at hi

theorem zipAll2Loop_closed {p : Tm} (hp : p.Closed) : (zipAll2Loop nilK consK p).Closed := by
  intro i hi
  simp [zipAll2Loop, zipAll2Body, ifTm, Tm.Free, patNil, patCons, Pat.spine, Tm.Closed.free_iff hp] at hi

theorem listZip_psteps :
    ∀ (xs ys : List Tm),
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      (∀ y ∈ ys, Value y) → (∀ y ∈ ys, y.Closed) →
      PSteps emptyRoots
        (.app (.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))
        (listTm nilK consK ((xs.zip ys).map fun p => pairTm pairK p.1 p.2))
  | [], ys, _, _, hvy, _ => by
    have hyv := listTm_value nilK consK hvy
    have hzc := listZipTm_closed nilK consK pairK
    have hfix : PSteps emptyRoots (.app (listZipTm nilK consK pairK) (nilTm nilK))
        ((zipBody nilK consK pairK).subst (inst [nilTm nilK, listZipTm nilK consK pairK])) :=
      PSteps.head (.fix (nilTm_value nilK))
    refine (PSteps.appL hfix).trans ?_
    simp [zipBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      nilTm, consTm, pairTm, hzc.rename]
    refine (PSteps.head (.beta hyv)).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, hzc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [Tm.subst]
    exact .refl
  | x :: xt, [], hvx, hcx, _, _ => by
    have hxv := listTm_value nilK consK hvx
    have hxcl := listTm_closed nilK consK hcx
    have hzc := listZipTm_closed nilK consK pairK
    have hfix : PSteps emptyRoots (.app (listZipTm nilK consK pairK) (listTm nilK consK (x :: xt)))
        ((zipBody nilK consK pairK).subst (inst [listTm nilK consK (x :: xt), listZipTm nilK consK pairK])) :=
      PSteps.head (.fix hxv)
    refine (PSteps.appL hfix).trans ?_
    simp [zipBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      nilTm, consTm, pairTm, hzc.rename, hxcl.rename]
    refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, hzc.subst, hxcl.subst]
    refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
    refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
    simp [Tm.subst, liftS, Pat.binds, hzc.subst]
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
    have hzc := listZipTm_closed nilK consK pairK
    have hxc : x.Closed := hcx x (by simp)
    have hxtc : (listTm nilK consK xt).Closed :=
      listTm_closed nilK consK fun a ha => hcx a (by simp [ha])
    have hycl : (consTm consK y (listTm nilK consK yt)).Closed := listTm_closed nilK consK hcy
    have hstep1 : PSteps emptyRoots
        (.app (.app (listZipTm nilK consK pairK) (consTm consK x (listTm nilK consK xt)))
          (consTm consK y (listTm nilK consK yt)))
        (consTm consK (pairTm pairK x y)
          (.app (.app (listZipTm nilK consK pairK) (listTm nilK consK xt)) (listTm nilK consK yt))) := by
      have hfix : PSteps emptyRoots
          (.app (listZipTm nilK consK pairK) (consTm consK x (listTm nilK consK xt)))
          ((zipBody nilK consK pairK).subst
            (inst [consTm consK x (listTm nilK consK xt), listZipTm nilK consK pairK])) :=
        PSteps.head (.fix hxv)
      refine (PSteps.appL hfix).trans ?_
      simp [zipBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        nilTm, consTm, pairTm, hzc.rename, hxc.rename, hxtc.rename]
      refine (PSteps.head (.beta hyv)).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, hzc.subst, hxc.subst, hxtc.subst, hycl.rename]
      refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
      simp [Tm.subst, inst, liftS, Pat.binds, hzc.subst, hycl.subst, hxc.rename, hxtc.rename]
      refine (PSteps.head (.matchNo hyv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hyv (matchP_patCons consK y (listTm nilK consK yt)))).trans ?_
      simp [Tm.subst, inst, hzc.subst, hxc.subst, hxtc.subst]
      exact .refl
    have ih := listZip_psteps xt yt
      (fun a ha => hvx a (by simp [ha])) (fun a ha => hcx a (by simp [ha]))
      (fun b hb => hvy b (by simp [hb])) (fun b hb => hcy b (by simp [hb]))
    exact hstep1.trans (PSteps.appR (.ctorApp (K := consK) .ctor rfl (pairTm_value pairK hx hy)) ih)

theorem zipWithLoop_eval {f : Tm} (pf : PureFn2 f) :
    ∀ (xs ys : List Tm),
      (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      (∀ y ∈ ys, Value y) → (∀ y ∈ ys, y.Closed) →
      PSteps emptyRoots
        (.app (.app (zipWithLoop nilK consK f) (listTm nilK consK xs)) (listTm nilK consK ys))
        (listTm nilK consK ((xs.zip ys).map fun p => pf.eval p.1 p.2))
  | [], ys, _, _, hvy, _ => by
    have hyv := listTm_value nilK consK hvy
    have hlc := zipWithLoop_closed (nilK := nilK) (consK := consK) pf.closed
    have hfix : PSteps emptyRoots (.app (zipWithLoop nilK consK f) (nilTm nilK))
        ((zipWithBody nilK consK f).subst (inst [nilTm nilK, zipWithLoop nilK consK f])) :=
      PSteps.head (.fix (nilTm_value nilK))
    refine (PSteps.appL hfix).trans ?_
    simp [zipWithBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      nilTm, consTm, pf.closed.subst, hlc.rename]
    refine (PSteps.head (.beta hyv)).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, pf.closed.subst, hlc.subst]
    refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
    simp [Tm.subst]
    exact .refl
  | x :: xt, [], hvx, hcx, _, _ => by
    have hxv := listTm_value nilK consK hvx
    have hxcl := listTm_closed nilK consK hcx
    have hlc := zipWithLoop_closed (nilK := nilK) (consK := consK) pf.closed
    have hfix : PSteps emptyRoots (.app (zipWithLoop nilK consK f) (listTm nilK consK (x :: xt)))
        ((zipWithBody nilK consK f).subst (inst [listTm nilK consK (x :: xt), zipWithLoop nilK consK f])) :=
      PSteps.head (.fix hxv)
    refine (PSteps.appL hfix).trans ?_
    simp [zipWithBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      nilTm, consTm, pf.closed.subst, hlc.rename, hxcl.rename]
    refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
    simp [Tm.subst, inst, liftS, Pat.binds, pf.closed.subst, hlc.subst, hxcl.subst]
    refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
    refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
    simp [Tm.subst, liftS, Pat.binds, pf.closed.subst, hlc.subst]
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
    have hlc := zipWithLoop_closed (nilK := nilK) (consK := consK) pf.closed
    have hxc : x.Closed := hcx x (by simp)
    have hxtc : (listTm nilK consK xt).Closed :=
      listTm_closed nilK consK fun a ha => hcx a (by simp [ha])
    have hyc : y.Closed := hcy y (by simp)
    have hycl : (consTm consK y (listTm nilK consK yt)).Closed := listTm_closed nilK consK hcy
    have hstep1 : PSteps emptyRoots
        (.app (.app (zipWithLoop nilK consK f) (consTm consK x (listTm nilK consK xt)))
          (consTm consK y (listTm nilK consK yt)))
        (consTm consK (.app (.app f x) y)
          (.app (.app (zipWithLoop nilK consK f) (listTm nilK consK xt)) (listTm nilK consK yt))) := by
      have hfix : PSteps emptyRoots
          (.app (zipWithLoop nilK consK f) (consTm consK x (listTm nilK consK xt)))
          ((zipWithBody nilK consK f).subst
            (inst [consTm consK x (listTm nilK consK xt), zipWithLoop nilK consK f])) :=
        PSteps.head (.fix hxv)
      refine (PSteps.appL hfix).trans ?_
      simp [zipWithBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        nilTm, consTm, pf.closed.subst, hlc.rename, hxc.rename, hxtc.rename]
      refine (PSteps.head (.beta hyv)).trans ?_
      simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, pf.closed.subst, hlc.subst, hxc.subst,
        hxtc.subst, hycl.rename]
      refine (PSteps.head (.matchNo hxv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxv (matchP_patCons consK x (listTm nilK consK xt)))).trans ?_
      simp [Tm.subst, inst, liftS, Pat.binds, pf.closed.subst, hlc.subst, hycl.subst,
        hxc.rename, hxtc.rename]
      refine (PSteps.head (.matchNo hyv (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hyv (matchP_patCons consK y (listTm nilK consK yt)))).trans ?_
      simp [Tm.subst, inst, pf.closed.subst, hlc.subst, hxc.subst, hxtc.subst]
      exact .refl
    have hstep2 : PSteps emptyRoots
        (consTm consK (.app (.app f x) y)
          (.app (.app (zipWithLoop nilK consK f) (listTm nilK consK xt)) (listTm nilK consK yt)))
        (consTm consK (pf.eval x y)
          (.app (.app (zipWithLoop nilK consK f) (listTm nilK consK xt)) (listTm nilK consK yt))) :=
      PSteps.appL (PSteps.appR (hf := .ctor) (pf.steps x y hx hxc hy hyc))
    have ih := zipWithLoop_eval pf xt yt
      (fun a ha => hvx a (by simp [ha])) (fun a ha => hcx a (by simp [ha]))
      (fun b hb => hvy b (by simp [hb])) (fun b hb => hcy b (by simp [hb]))
    exact hstep1.trans (hstep2.trans (PSteps.appR (.ctorApp (K := consK) .ctor rfl (pf.eval_val x y hx hy)) ih))

theorem listZipWith_psteps {f : Tm} (pf : PureFn2 f) (xs ys : List Tm)
    (hvx : ∀ x ∈ xs, Value x) (hcx : ∀ x ∈ xs, x.Closed)
    (hvy : ∀ y ∈ ys, Value y) (hcy : ∀ y ∈ ys, y.Closed) :
    PSteps emptyRoots
      (.app (.app (.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f) (listTm nilK consK xs))
      (listTm nilK consK ((xs.zip ys).map fun p => pf.eval p.1 p.2)) := by
  have hyv := listTm_value nilK consK hvy
  have hycl := listTm_closed nilK consK hcy
  have hxv := listTm_value nilK consK hvx
  have hunfold : PSteps emptyRoots
      (.app (.app (.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f) (listTm nilK consK xs))
      (.app (.app (zipWithLoop nilK consK f) (listTm nilK consK xs)) (listTm nilK consK ys)) := by
    refine (PSteps.appL (PSteps.appL (PSteps.head (.beta hyv)))).trans ?_
    simp [Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
      nilTm, consTm, hycl.rename]
    refine (PSteps.appL (PSteps.head (.beta pf.val))).trans ?_
    simp [Tm.subst, Tm.rename, inst, liftS, Pat.binds, pf.closed.rename, hycl.subst]
    refine (PSteps.head (.beta hxv)).trans ?_
    simp [zipWithLoop, zipWithBody, Tm.subst, Tm.rename, inst, liftS, patNil, patCons, Pat.spine,
      Pat.binds, nilTm, consTm, pf.closed.subst, hycl.subst]
    exact .refl
  exact hunfold.trans (zipWithLoop_eval pf xs ys hvx hcx hvy hcy)

end ZipProducerEval

end Flick.Equiv
