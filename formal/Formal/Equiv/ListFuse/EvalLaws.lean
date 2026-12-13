import Formal.Equiv.ListFuse.EvalFold

namespace Flick.Equiv

section EvalLaws

variable {nilK consK : Name} (hne : nilK ≠ consK)

/-! ### Fusion reduction theorems (`PSteps emptyRoots lhs v ∧ PSteps emptyRoots rhs v`) -/

theorem listFoldLeft_app_psteps {g init xs_tm : Tm} {xs' : List Tm} (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed)
    (hxs_tm : PSteps emptyRoots xs_tm (listTm nilK consK xs'))
    (hvs' : ∀ x ∈ xs', Value x) (hcs' : ∀ x ∈ xs', x.Closed) :
    PSteps emptyRoots (.app (.app (.app (listFoldLeftTm nilK consK) g) init) xs_tm)
      (xs'.foldl pg.eval init) := by
  have hunfold : PSteps emptyRoots (.app (.app (.app (listFoldLeftTm nilK consK) g) init) xs_tm)
      (.app (.lam (Tm.subst (liftS 1 (inst [init, foldLoop nilK consK g]))
        (Tm.match_ (.var 0)
          (.acons (patNil nilK) (.var 1)
          (.acons (patCons consK)
            (.app (.app (.var 4) (.app (.app g (.var 3)) (.var 0))) (.var 1))
          .anil))))) xs_tm) := by
    refine (listFoldLeft_unfold pg.val pg.closed).trans ?_
    refine PSteps.appL (PSteps.head (.fix hinit)) |>.trans ?_
    simp [Tm.subst]
    exact .refl
  have hxs_step : PSteps emptyRoots
      (.app (.lam (Tm.subst (liftS 1 (inst [init, foldLoop nilK consK g]))
        (Tm.match_ (.var 0)
          (.acons (patNil nilK) (.var 1)
          (.acons (patCons consK)
            (.app (.app (.var 4) (.app (.app g (.var 3)) (.var 0))) (.var 1))
          .anil))))) (listTm nilK consK xs'))
      (xs'.foldl pg.eval init) := by
    cases xs' with
    | nil =>
      refine (PSteps.head (.beta (nilTm_value nilK))).trans ?_
      simp [Tm.subst, inst, liftS, patNil, patCons, Pat.spine, Pat.binds,
        nilTm, hinitc.subst, hinitc.rename]
      refine (PSteps.head (.matchYes (nilTm_value nilK) (matchP_patNil nilK))).trans ?_
      simp [hinitc.subst]
      exact .refl
    | cons hd tl =>
      have hhd : Value hd := hvs' hd (by simp)
      have htl : Value (listTm nilK consK tl) :=
        listTm_value nilK consK fun y hy => hvs' y (by simp [hy])
      have hxs_v : Value (consTm consK hd (listTm nilK consK tl)) := consTm_value consK hhd htl
      have hflc := foldLoop_closed (nilK := nilK) (consK := consK) pg.closed
      refine (PSteps.head (.beta hxs_v)).trans ?_
      simp [Tm.subst, inst, liftS, pg.closed.subst, hflc.rename, hflc.subst, hinitc.subst,
        hinitc.rename, consTm, patNil, patCons, Pat.spine, Pat.binds]
      refine (PSteps.head (.matchNo hxs_v (matchP_patNil_cons nilK consK _ _))).trans ?_
      refine (PSteps.head (.matchYes hxs_v (matchP_patCons consK hd (listTm nilK consK tl)))).trans ?_
      simp [Tm.subst, inst, pg.closed.subst, hflc.subst, hinitc.subst]
      have harg := PSteps.appL (a := listTm nilK consK tl)
        (PSteps.appR (f := foldLoop nilK consK g) .fix (pg.steps init hd hinit hinitc hhd (hcs' hd (by simp))))
      have hrest := foldLoop_eval (nilK := nilK) (consK := consK) pg tl (pg.eval init hd)
        (pg.eval_val init hd hinit hhd) (pg.eval_closed init hd hinitc (hcs' hd (by simp)))
        (fun y hy => hvs' y (by simp [hy])) (fun y hy => hcs' y (by simp [hy]))
      exact harg.trans hrest
  exact hunfold.trans ((PSteps.appR .lam hxs_tm).trans hxs_step)

theorem fuse_map_fold_psteps {f g init : Tm} (pf : PureFn f) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (xs : List Tm)
    (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    let v := xs.foldl (fun acc x => pg.eval acc (pf.eval x)) init
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) g) init)
        (.app (.app (listMapTm nilK consK) f) (listTm nilK consK xs))) v ∧
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) (fusedMapFoldFn g f)) init)
        (listTm nilK consK xs)) v := by
  have hm := listMap_psteps (nilK := nilK) (consK := consK) pf xs hvs hcs
  have hvs' : ∀ y ∈ xs.map pf.eval, Value y := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact pf.eval_val x (hvs x hx)
  have hcs' : ∀ y ∈ xs.map pf.eval, y.Closed := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact pf.eval_closed x (hcs x hx)
  have hl := listFoldLeft_app_psteps pg hinit hinitc hm hvs' hcs'
  have hr := listFoldLeft_psteps (nilK := nilK) (consK := consK)
    (fusedMapFoldFn_spec pf pg) init hinit hinitc xs hvs hcs
  rw [List.foldl_map] at hl
  exact ⟨hl, hr⟩

private theorem foldl_filter_eq {α : Type} (p : α → Bool) (g : Tm → α → Tm) :
    ∀ (xs : List α) (init : Tm),
      (xs.filter p).foldl g init = xs.foldl (fun acc x => if p x then g acc x else acc) init
  | [], _ => rfl
  | x :: xs, init => by
    simp only [List.filter_cons, List.foldl_cons]
    cases p x <;> simp [foldl_filter_eq p g xs]

private theorem foldl_map_filter_eq {α β : Type} (f : α → β) (p : β → Bool) (g : Tm → β → Tm) :
    ∀ (xs : List α) (init : Tm),
      ((xs.map f).filter p).foldl g init =
        xs.foldl (fun acc x => let y := f x; if p y then g acc y else acc) init
  | [], _ => rfl
  | x :: xs, init => by
    simp only [List.map_cons, List.filter_cons, List.foldl_cons]
    cases p (f x) <;> simp [foldl_map_filter_eq f p g xs]

theorem fuse_filter_fold_psteps {p g init : Tm} (pp : PurePred p) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (xs : List Tm)
    (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    let v := xs.foldl (fun acc x => if pp.eval x then pg.eval acc x else acc) init
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) g) init)
        (.app (.app (listFilterTm nilK consK) p) (listTm nilK consK xs))) v ∧
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) (fusedFilterFoldFn p g)) init)
        (listTm nilK consK xs)) v := by
  have hf := listFilter_psteps (nilK := nilK) (consK := consK) pp xs hvs hcs
  have hvs' : ∀ y ∈ xs.filter pp.eval, Value y :=
    fun y hy => hvs y (List.mem_filter.1 hy).1
  have hcs' : ∀ y ∈ xs.filter pp.eval, y.Closed :=
    fun y hy => hcs y (List.mem_filter.1 hy).1
  have hl := listFoldLeft_app_psteps pg hinit hinitc hf hvs' hcs'
  have hr := listFoldLeft_psteps (nilK := nilK) (consK := consK)
    (fusedFilterFoldFn_spec pp pg) init hinit hinitc xs hvs hcs
  rw [foldl_filter_eq pp.eval pg.eval xs init] at hl
  exact ⟨hl, hr⟩

theorem fuse_map_filter_fold_psteps {f p g init : Tm}
    (pf : PureFn f) (pp : PurePred p) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (xs : List Tm)
    (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) :
    let v := xs.foldl (fun acc x => let y := pf.eval x; if pp.eval y then pg.eval acc y else acc) init
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) g) init)
        (.app (.app (listFilterTm nilK consK) p)
          (.app (.app (listMapTm nilK consK) f) (listTm nilK consK xs)))) v ∧
    PSteps emptyRoots
      (.app (.app (.app (listFoldLeftTm nilK consK) (fusedMapFilterFoldFn f p g)) init)
        (listTm nilK consK xs)) v := by
  have hm := listMap_psteps (nilK := nilK) (consK := consK) pf xs hvs hcs
  have hvs1 : ∀ y ∈ xs.map pf.eval, Value y := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact pf.eval_val x (hvs x hx)
  have hcs1 : ∀ y ∈ xs.map pf.eval, y.Closed := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact pf.eval_closed x (hcs x hx)
  have hfm : PSteps emptyRoots
      (.app (.app (listFilterTm nilK consK) p) (.app (.app (listMapTm nilK consK) f) (listTm nilK consK xs)))
      (listTm nilK consK ((xs.map pf.eval).filter pp.eval)) :=
    (listFilter_unfold pp.val pp.closed).trans
      ((PSteps.appR .fix hm).trans (filterLoop_eval pp (xs.map pf.eval) hvs1 hcs1))
  have hvs2 : ∀ y ∈ (xs.map pf.eval).filter pp.eval, Value y :=
    fun y hy => hvs1 y (List.mem_filter.1 hy).1
  have hcs2 : ∀ y ∈ (xs.map pf.eval).filter pp.eval, y.Closed :=
    fun y hy => hcs1 y (List.mem_filter.1 hy).1
  have hl := listFoldLeft_app_psteps pg hinit hinitc hfm hvs2 hcs2
  have hr := listFoldLeft_psteps (nilK := nilK) (consK := consK)
    (fusedMapFilterFoldFn_spec pf pp pg) init hinit hinitc xs hvs hcs
  rw [foldl_map_filter_eq pf.eval pp.eval pg.eval xs init] at hl
  exact ⟨hl, hr⟩

end EvalLaws

end Flick.Equiv
