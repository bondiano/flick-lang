import Formal.Equiv.ListFuse.Terms

namespace Flick.Equiv

/-! ## Total pure callback specifications -/

structure PureFn (f : Tm) where
  val : Value f
  closed : f.Closed
  eval : Tm → Tm
  eval_val : ∀ a, Value a → Value (eval a)
  eval_closed : ∀ a, a.Closed → (eval a).Closed
  steps : ∀ a, Value a → a.Closed → PSteps emptyRoots (.app f a) (eval a)

structure PurePred (p : Tm) where
  val : Value p
  closed : p.Closed
  eval : Tm → Bool
  steps : ∀ a, Value a → a.Closed → PSteps emptyRoots (.app p a) (.lit (.bool (eval a)))

structure PureFn2 (g : Tm) where
  val : Value g
  closed : g.Closed
  part : Tm → Tm
  part_val : ∀ acc, Value acc → Value (part acc)
  part_closed : ∀ acc, acc.Closed → (part acc).Closed
  steps_part : ∀ acc, Value acc → acc.Closed → PSteps emptyRoots (.app g acc) (part acc)
  eval : Tm → Tm → Tm
  eval_val : ∀ acc a, Value acc → Value a → Value (eval acc a)
  eval_closed : ∀ acc a, acc.Closed → a.Closed → (eval acc a).Closed
  steps_app : ∀ acc a, Value acc → acc.Closed → Value a → a.Closed →
    PSteps emptyRoots (.app (part acc) a) (eval acc a)

theorem PureFn2.steps {g : Tm} (pg : PureFn2 g) (acc a : Tm)
    (hacc : Value acc) (haccc : acc.Closed) (ha : Value a) (hac : a.Closed) :
    PSteps emptyRoots (.app (.app g acc) a) (pg.eval acc a) :=
  (PSteps.appL (pg.steps_part acc hacc haccc)).trans (pg.steps_app acc a hacc haccc ha hac)

section EvalLaws

variable {nilK consK : Name} (hne : nilK ≠ consK)

def mapBody (nilK consK : Name) (f : Tm) : Tm :=
  .match_ (.var 0)
    (.acons (patNil nilK) (nilTm nilK)
    (.acons (patCons consK)
      (consTm consK (.app f (.var 0)) (.app (.var 3) (.var 1)))
    .anil))

def mapLoop (nilK consK : Name) (f : Tm) : Tm :=
  .fix (mapBody nilK consK f)

theorem mapLoop_closed {f : Tm} (hf : f.Closed) : (mapLoop nilK consK f).Closed := by
  intro i hi
  simp [mapLoop, mapBody, Tm.Free, patNil, patCons, Pat.spine, nilTm, consTm,
    Tm.Closed.free_iff hf] at hi

theorem listMap_unfold {f xs : Tm} (hf : Value f) (hfc : f.Closed) :
    PSteps emptyRoots (.app (.app (listMapTm nilK consK) f) xs)
      (.app (mapLoop nilK consK f) xs) := by
  refine PSteps.appL (PSteps.head (.beta hf)) |>.trans ?_
  simp [mapLoop, mapBody, Tm.subst, liftS, inst, hfc.rename, patNil, patCons,
    Pat.spine, Pat.binds, nilTm, consTm]
  exact .refl

theorem mapLoop_eval {f : Tm} (pf : PureFn f) :
    ∀ (xs : List Tm), (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      PSteps emptyRoots (.app (mapLoop nilK consK f) (listTm nilK consK xs))
        (listTm nilK consK (xs.map pf.eval))
  | [], _, _ => by
    refine (PSteps.head (.fix (nilTm_value nilK))).trans ?_
    refine PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))
  | hd :: tl, hvs, hcs => by
    have hhd : Value hd := hvs hd (by simp)
    have htl : Value (listTm nilK consK tl) := listTm_value nilK consK fun y hy => hvs y (by simp [hy])
    have hxs : Value (consTm consK hd (listTm nilK consK tl)) := consTm_value consK hhd htl
    have hmlc := mapLoop_closed (nilK := nilK) (consK := consK) pf.closed
    have ih := mapLoop_eval pf tl (fun y hy => hvs y (by simp [hy])) (fun y hy => hcs y (by simp [hy]))
    have hstep1 : PSteps emptyRoots (.app (mapLoop nilK consK f) (consTm consK hd (listTm nilK consK tl)))
        (consTm consK (.app f hd) (.app (mapLoop nilK consK f) (listTm nilK consK tl))) := by
      have hfix : PSteps emptyRoots (.app (mapLoop nilK consK f) (consTm consK hd (listTm nilK consK tl)))
          ((mapBody nilK consK f).subst (inst [consTm consK hd (listTm nilK consK tl), mapLoop nilK consK f])) :=
        PSteps.head (.fix hxs)
      refine hfix.trans ?_
      simp [mapBody, Tm.subst, inst, liftS, pf.closed.subst, patNil, patCons,
        Pat.spine, Pat.binds, nilTm, consTm]
      refine (PSteps.head (.matchNo hxs (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxs (matchP_patCons consK hd (listTm nilK consK tl)))).trans ?_
      simp [Tm.subst, inst, pf.closed.subst, hmlc.rename, hmlc.subst]
      exact .refl
    have hstep2 : PSteps emptyRoots
        (consTm consK (.app f hd) (.app (mapLoop nilK consK f) (listTm nilK consK tl)))
        (consTm consK (pf.eval hd) (.app (mapLoop nilK consK f) (listTm nilK consK tl))) :=
      PSteps.appL (PSteps.appR (hf := .ctor) (pf.steps hd hhd (hcs hd (by simp))))
    have hstep3 : PSteps emptyRoots
        (consTm consK (pf.eval hd) (.app (mapLoop nilK consK f) (listTm nilK consK tl)))
        (consTm consK (pf.eval hd) (listTm nilK consK (tl.map pf.eval))) :=
      PSteps.appR (.ctorApp .ctor rfl (pf.eval_val hd hhd)) ih
    exact hstep1.trans (hstep2.trans hstep3)

theorem listMap_psteps {f : Tm} (pf : PureFn f) (xs : List Tm)
    (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    PSteps emptyRoots (.app (.app (listMapTm nilK consK) f) (listTm nilK consK xs))
      (listTm nilK consK (xs.map pf.eval)) :=
  (listMap_unfold pf.val pf.closed).trans (mapLoop_eval pf xs hvs hcs)

/-! ### `filter` and `fold_left` pure evaluation -/

def filterBody (nilK consK : Name) (p : Tm) : Tm :=
  .match_ (.var 0)
    (.acons (patNil nilK) (nilTm nilK)
    (.acons (patCons consK)
      (ifTm (.app (p.rename (· + 4)) (.var 0))
        (consTm consK (.var 0) (.app (.var 3) (.var 1)))
        (.app (.var 3) (.var 1)))
    .anil))

def filterLoop (nilK consK : Name) (p : Tm) : Tm :=
  .fix (filterBody nilK consK p)

theorem filterLoop_closed {p : Tm} (hp : p.Closed) : (filterLoop nilK consK p).Closed := by
  intro i hi
  simp [filterLoop, filterBody, ifTm, Tm.Free, patNil, patCons, Pat.spine, nilTm, consTm,
    hp.rename, Tm.Closed.free_iff hp] at hi

theorem listFilter_unfold {p xs : Tm} (hp : Value p) (hpc : p.Closed) :
    PSteps emptyRoots (.app (.app (listFilterTm nilK consK) p) xs)
      (.app (filterLoop nilK consK p) xs) := by
  refine PSteps.appL (PSteps.head (.beta hp)) |>.trans ?_
  simp [filterLoop, filterBody, Tm.subst, liftS, inst, Tm.rename, hpc.rename, patNil, patCons,
    Pat.spine, Pat.binds, nilTm, consTm, ifTm]
  exact .refl

theorem filterLoop_eval {p : Tm} (pp : PurePred p) :
    ∀ (xs : List Tm), (∀ x ∈ xs, Value x) → (∀ x ∈ xs, x.Closed) →
      PSteps emptyRoots (.app (filterLoop nilK consK p) (listTm nilK consK xs))
        (listTm nilK consK (xs.filter pp.eval))
  | [], _, _ => by
    refine (PSteps.head (.fix (nilTm_value nilK))).trans ?_
    refine PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))
  | hd :: tl, hvs, hcs => by
    have hhd : Value hd := hvs hd (by simp)
    have htl : Value (listTm nilK consK tl) := listTm_value nilK consK fun y hy => hvs y (by simp [hy])
    have hxs : Value (consTm consK hd (listTm nilK consK tl)) := consTm_value consK hhd htl
    have hflc := filterLoop_closed (nilK := nilK) (consK := consK) pp.closed
    have ih := filterLoop_eval pp tl (fun y hy => hvs y (by simp [hy])) (fun y hy => hcs y (by simp [hy]))
    have hstep1 : PSteps emptyRoots (.app (filterLoop nilK consK p) (consTm consK hd (listTm nilK consK tl)))
        (ifTm (.app p hd)
          (consTm consK hd (.app (filterLoop nilK consK p) (listTm nilK consK tl)))
          (.app (filterLoop nilK consK p) (listTm nilK consK tl))) := by
      have hfix : PSteps emptyRoots (.app (filterLoop nilK consK p) (consTm consK hd (listTm nilK consK tl)))
          ((filterBody nilK consK p).subst (inst [consTm consK hd (listTm nilK consK tl), filterLoop nilK consK p])) :=
        PSteps.head (.fix hxs)
      refine hfix.trans ?_
      simp [filterBody, Tm.subst, inst, liftS, Tm.rename, pp.closed.rename, pp.closed.subst, hflc.rename,
        patNil, patCons, Pat.spine, Pat.binds, nilTm, consTm, ifTm]
      refine (PSteps.head (.matchNo hxs (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxs (matchP_patCons consK hd (listTm nilK consK tl)))).trans ?_
      simp [Tm.subst, inst, liftS, pp.closed.subst, hflc.subst, Pat.binds, rename_id']
      exact .refl
    cases hcond : pp.eval hd with
    | true =>
      have hp_true : PSteps emptyRoots (.app p hd) (.lit (.bool true)) := by
        simpa [hcond] using pp.steps hd hhd (hcs hd (by simp))
      have hif : PSteps emptyRoots
          (ifTm (.app p hd)
            (consTm consK hd (.app (filterLoop nilK consK p) (listTm nilK consK tl)))
            (.app (filterLoop nilK consK p) (listTm nilK consK tl)))
          (consTm consK hd (.app (filterLoop nilK consK p) (listTm nilK consK tl))) :=
        ifTm_true hp_true
      have htail := PSteps.appR (.ctorApp (K := consK) .ctor rfl hhd) ih
      simpa [List.filter, hcond, listTm, consTm] using hstep1.trans (hif.trans htail)
    | false =>
      have hp_false : PSteps emptyRoots (.app p hd) (.lit (.bool false)) := by
        simpa [hcond] using pp.steps hd hhd (hcs hd (by simp))
      have hif : PSteps emptyRoots
          (ifTm (.app p hd)
            (consTm consK hd (.app (filterLoop nilK consK p) (listTm nilK consK tl)))
            (.app (filterLoop nilK consK p) (listTm nilK consK tl)))
          (.app (filterLoop nilK consK p) (listTm nilK consK tl)) :=
        ifTm_false hp_false
      simpa [List.filter, hcond, listTm] using hstep1.trans (hif.trans ih)

theorem listFilter_psteps {p : Tm} (pp : PurePred p) (xs : List Tm)
    (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    PSteps emptyRoots (.app (.app (listFilterTm nilK consK) p) (listTm nilK consK xs))
      (listTm nilK consK (xs.filter pp.eval)) :=
  (listFilter_unfold pp.val pp.closed).trans (filterLoop_eval pp xs hvs hcs)


end EvalLaws

end Flick.Equiv
