import Formal.Equiv.ListFuse.ZipLoops
import Formal.Equiv.ListFuse.ZipSpecs

namespace Flick.Equiv

/-! ## Contextual equivalence theorems for `zip` and `zip_with` fusion (`#2120`) -/

section ZipEquiv

theorem zip_fold_ctxEquiv {S : Sig} {nilK consK pairK : Name} {g init : Tm}
    (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hgnd : g.NoDrec)
    (xs ys : List Tm)
    (hvx : ∀ x ∈ xs, Value x) (hcx : ∀ x ∈ xs, x.Closed) (hndx : ∀ x ∈ xs, x.NoDrec)
    (hvy : ∀ y ∈ ys, Value y) (hcy : ∀ y ∈ ys, y.Closed) (hndy : ∀ y ∈ ys, y.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))
      (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipFoldStep pairK g)) init)
        (listTm nilK consK xs)) (listTm nilK consK ys)) := by
  have hz := listZip_psteps (nilK := nilK) (consK := consK) (pairK := pairK) xs ys hvx hcx hvy hcy
  have hvs' : ∀ q ∈ (xs.zip ys).map (fun p => pairTm pairK p.1 p.2), Value q := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_value pairK (hvx a (List.of_mem_zip hab).1) (hvy b (List.of_mem_zip hab).2)
  have hcs' : ∀ q ∈ (xs.zip ys).map (fun p => pairTm pairK p.1 p.2), q.Closed := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_closed pairK (hcx a (List.of_mem_zip hab).1) (hcy b (List.of_mem_zip hab).2)
  have hp1 := listFoldLeft_app_psteps pg hinit hinitc hz hvs' hcs'
  rw [List.foldl_map] at hp1
  have hp2 := zipFold3Loop_eval (nilK := nilK) (consK := consK)
    (fusedZipFoldStep_spec (pairK := pairK) pg) xs ys init hinit hinitc hvx hcx hvy hcy
  have hval : Value ((xs.zip ys).foldl (fun acc p => pg.eval acc (pairTm pairK p.1 p.2)) init) := by
    have hall : ∀ p ∈ xs.zip ys, Value (pairTm pairK p.1 p.2) := fun p hp =>
      pairTm_value pairK (hvx p.1 (List.of_mem_zip hp).1) (hvy p.2 (List.of_mem_zip hp).2)
    generalize xs.zip ys = ps at hall ⊢
    clear hz hvs' hcs' hp1 hp2 hinitc hinitnd hgnd hvx hcx hndx hvy hcy hndy
    induction ps generalizing init with
    | nil => exact hinit
    | cons p tl ih =>
      exact ih (pg.eval_val init _ hinit (hall p (by simp))) (fun q hq => hall q (by simp [hq]))
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨?_, listTm_noDrec nilK consK xs hndx⟩, listTm_noDrec nilK consK ys hndy⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listZipTm, zipBody, patNil, patCons, Pat.spine, nilTm, consTm, pairTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | ((hi | hi) | hi)
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listZipTm_closed nilK consK pairK i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipFoldStep pairK g)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact zipFold3Loop_closed (fusedZipFoldStep_spec (pairK := pairK) pg).closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipFoldStep pairK g)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [zipFold3Loop, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

theorem zip_all_ctxEquiv {S : Sig} {nilK consK pairK : Name} {p : Tm}
    (pp : PurePred p)
    (xs ys : List Tm)
    (hvx : ∀ x ∈ xs, Value x) (hcx : ∀ x ∈ xs, x.Closed)
    (hvy : ∀ y ∈ ys, Value y) (hcy : ∀ y ∈ ys, y.Closed) :
    CtxEquiv S
      (Tm.app (Tm.app (listAllTm nilK consK) p)
        (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))
      (Tm.app (Tm.app (zipAll2Loop nilK consK (fusedZipAllPred pairK p))
        (listTm nilK consK xs)) (listTm nilK consK ys)) := by
  have hz := listZip_psteps (nilK := nilK) (consK := consK) (pairK := pairK) xs ys hvx hcx hvy hcy
  have hvs' : ∀ q ∈ (xs.zip ys).map (fun q => pairTm pairK q.1 q.2), Value q := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_value pairK (hvx a (List.of_mem_zip hab).1) (hvy b (List.of_mem_zip hab).2)
  have hcs' : ∀ q ∈ (xs.zip ys).map (fun q => pairTm pairK q.1 q.2), q.Closed := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_closed pairK (hcx a (List.of_mem_zip hab).1) (hcy b (List.of_mem_zip hab).2)
  have hp1 := listAll_app_psteps pp hz hvs' hcs'
  rw [List.all_map] at hp1
  have hp2 := zipAll2Loop_eval (nilK := nilK) (consK := consK)
    (fusedZipAllPred_spec (pairK := pairK) pp) xs ys hvx hcx hvy hcy
  have hc1 : Tm.Closed (Tm.app (Tm.app (listAllTm nilK consK) p)
      (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with (hi | hi) | ((hi | hi) | hi)
    · exact listAllTm_closed nilK consK i hi
    · exact pp.closed i hi
    · exact listZipTm_closed nilK consK pairK i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (zipAll2Loop nilK consK (fusedZipAllPred pairK p))
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with (hi | hi) | hi
    · exact zipAll2Loop_closed (fusedZipAllPred_spec (pairK := pairK) pp).closed i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (listAllTm nilK consK) p)
      (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listAllTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (zipAll2Loop nilK consK (fusedZipAllPred pairK p))
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [zipAll2Loop, Tm.head] at hh
  exact ctxEquiv_of_pure_join .lit (by simp [Tm.HasBadDrecOuter]) trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

theorem zip_map_fold_ctxEquiv {S : Sig} {nilK consK pairK : Name} {f g init : Tm}
    (pf : PureFn f) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hfnd : f.NoDrec) (hgnd : g.NoDrec)
    (xs ys : List Tm)
    (hvx : ∀ x ∈ xs, Value x) (hcx : ∀ x ∈ xs, x.Closed) (hndx : ∀ x ∈ xs, x.NoDrec)
    (hvy : ∀ y ∈ ys, Value y) (hcy : ∀ y ∈ ys, y.Closed) (hndy : ∀ y ∈ ys, y.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (listMapTm nilK consK) f)
          (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys))))
      (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipMapFoldStep pairK g f)) init)
        (listTm nilK consK xs)) (listTm nilK consK ys)) := by
  have hz := listZip_psteps (nilK := nilK) (consK := consK) (pairK := pairK) xs ys hvx hcx hvy hcy
  have hvs1 : ∀ q ∈ (xs.zip ys).map (fun p => pairTm pairK p.1 p.2), Value q := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_value pairK (hvx a (List.of_mem_zip hab).1) (hvy b (List.of_mem_zip hab).2)
  have hcs1 : ∀ q ∈ (xs.zip ys).map (fun p => pairTm pairK p.1 p.2), q.Closed := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pairTm_closed pairK (hcx a (List.of_mem_zip hab).1) (hcy b (List.of_mem_zip hab).2)
  have hm : PSteps emptyRoots
      (.app (.app (listMapTm nilK consK) f)
        (.app (.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))
      (listTm nilK consK (((xs.zip ys).map fun p => pairTm pairK p.1 p.2).map pf.eval)) :=
    (listMap_unfold pf.val pf.closed).trans
      ((PSteps.appR .fix hz).trans (mapLoop_eval pf _ hvs1 hcs1))
  have hvs2 : ∀ y ∈ (((xs.zip ys).map fun p => pairTm pairK p.1 p.2).map pf.eval), Value y := by
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact pf.eval_val q (hvs1 q hq)
  have hcs2 : ∀ y ∈ (((xs.zip ys).map fun p => pairTm pairK p.1 p.2).map pf.eval), y.Closed := by
    intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact pf.eval_closed q (hcs1 q hq)
  have hp1 := listFoldLeft_app_psteps pg hinit hinitc hm hvs2 hcs2
  rw [List.foldl_map, List.foldl_map] at hp1
  have hp2 := zipFold3Loop_eval (nilK := nilK) (consK := consK)
    (fusedZipMapFoldStep_spec (pairK := pairK) pf pg) xs ys init hinit hinitc hvx hcx hvy hcy
  have hval : Value ((xs.zip ys).foldl (fun acc p => pg.eval acc (pf.eval (pairTm pairK p.1 p.2))) init) := by
    have hall : ∀ p ∈ xs.zip ys, Value (pf.eval (pairTm pairK p.1 p.2)) := fun p hp =>
      pf.eval_val _ (pairTm_value pairK (hvx p.1 (List.of_mem_zip hp).1) (hvy p.2 (List.of_mem_zip hp).2))
    generalize xs.zip ys = ps at hall ⊢
    clear hz hvs1 hcs1 hm hvs2 hcs2 hp1 hp2 hinitc hinitnd hfnd hgnd hvx hcx hndx hvy hcy hndy
    induction ps generalizing init with
    | nil => exact hinit
    | cons p tl ih =>
      exact ih (pg.eval_val init _ hinit (hall p (by simp))) (fun q hq => hall q (by simp [hq]))
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f)
        (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨?_, hfnd⟩, ⟨⟨?_, listTm_noDrec nilK consK xs hndx⟩, listTm_noDrec nilK consK ys hndy⟩⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listMapTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.NoDrec]
    · simp [listZipTm, zipBody, patNil, patCons, Pat.spine, nilTm, consTm, pairTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f)
        (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | ((hi | hi) | ((hi | hi) | hi))
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listMapTm_closed nilK consK i hi
    · exact pf.closed i hi
    · exact listZipTm_closed nilK consK pairK i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipMapFoldStep pairK g f)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact zipFold3Loop_closed (fusedZipMapFoldStep_spec (pairK := pairK) pf pg).closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f)
        (Tm.app (Tm.app (listZipTm nilK consK pairK) (listTm nilK consK xs)) (listTm nilK consK ys)))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipMapFoldStep pairK g f)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [zipFold3Loop, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

theorem zipWith_fold_ctxEquiv {S : Sig} {nilK consK : Name} {f g init : Tm}
    (pf : PureFn2 f) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hfnd : f.NoDrec) (hgnd : g.NoDrec)
    (xs ys : List Tm)
    (hvx : ∀ x ∈ xs, Value x) (hcx : ∀ x ∈ xs, x.Closed) (hndx : ∀ x ∈ xs, x.NoDrec)
    (hvy : ∀ y ∈ ys, Value y) (hcy : ∀ y ∈ ys, y.Closed) (hndy : ∀ y ∈ ys, y.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (Tm.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f)
          (listTm nilK consK xs)))
      (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipWithFoldStep g f)) init)
        (listTm nilK consK xs)) (listTm nilK consK ys)) := by
  have hzw := listZipWith_psteps (nilK := nilK) (consK := consK) pf xs ys hvx hcx hvy hcy
  have hvs' : ∀ q ∈ (xs.zip ys).map (fun p => pf.eval p.1 p.2), Value q := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pf.eval_val a b (hvx a (List.of_mem_zip hab).1) (hvy b (List.of_mem_zip hab).2)
  have hcs' : ∀ q ∈ (xs.zip ys).map (fun p => pf.eval p.1 p.2), q.Closed := by
    intro q hq; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hq
    exact pf.eval_closed a b (hcx a (List.of_mem_zip hab).1) (hcy b (List.of_mem_zip hab).2)
  have hp1 := listFoldLeft_app_psteps pg hinit hinitc hzw hvs' hcs'
  rw [List.foldl_map] at hp1
  have hp2 := zipFold3Loop_eval (nilK := nilK) (consK := consK)
    (fusedZipWithFoldStep_spec pf pg) xs ys init hinit hinitc hvx hcx hvy hcy
  have hval : Value ((xs.zip ys).foldl (fun acc p => pg.eval acc (pf.eval p.1 p.2)) init) := by
    have hall : ∀ p ∈ xs.zip ys, Value (pf.eval p.1 p.2) := fun p hp =>
      pf.eval_val p.1 p.2 (hvx p.1 (List.of_mem_zip hp).1) (hvy p.2 (List.of_mem_zip hp).2)
    generalize xs.zip ys = ps at hall ⊢
    clear hzw hvs' hcs' hp1 hp2 hinitc hinitnd hfnd hgnd hvx hcx hndx hvy hcy hndy
    induction ps generalizing init with
    | nil => exact hinit
    | cons p tl ih =>
      exact ih (pg.eval_val init _ hinit (hall p (by simp))) (fun q hq => hall q (by simp [hq]))
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (Tm.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f)
        (listTm nilK consK xs))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨⟨?_, listTm_noDrec nilK consK ys hndy⟩, hfnd⟩, listTm_noDrec nilK consK xs hndx⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listZipWithTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (Tm.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f)
        (listTm nilK consK xs))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | (((hi | hi) | hi) | hi)
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listZipWithTm_closed nilK consK i hi
    · exact listTm_closed nilK consK hcy i hi
    · exact pf.closed i hi
    · exact listTm_closed nilK consK hcx i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipWithFoldStep g f)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact zipFold3Loop_closed (fusedZipWithFoldStep_spec pf pg).closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcx i hi
    · exact listTm_closed nilK consK hcy i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (Tm.app (listZipWithTm nilK consK) (listTm nilK consK ys)) f)
        (listTm nilK consK xs))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (zipFold3Loop nilK consK (fusedZipWithFoldStep g f)) init)
      (listTm nilK consK xs)) (listTm nilK consK ys)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [zipFold3Loop, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

end ZipEquiv

end Flick.Equiv
