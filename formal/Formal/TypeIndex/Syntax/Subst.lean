import Formal.TypeIndex.Syntax.Base

namespace Flick.TypeIndex

/-! ## Renaming and Parallel De Bruijn Substitution -/

/-- Lifts a variable renaming under `k` binders. -/
def liftRen (k : Nat) (ξ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else ξ (i - k) + k

mutual
  def Term.ren (ξ : Nat → Nat) : Term → Term
    | .var i => .var (ξ i)
    | .ctor c args => .ctor c (renList ξ args)
    | .call name args => .call name (renList ξ args)
    | .prim op args => .prim op (renList ξ args)
    | .lam hint dom body => .lam hint dom (body.ren (liftRen 1 ξ))
    | .app f a => .app (f.ren ξ) (a.ren ξ)
    | .letIn hint val body => .letIn hint (val.ren ξ) (body.ren (liftRen 1 ξ))
    | .if_ c y n => .if_ (c.ren ξ) (y.ren ξ) (n.ren ξ)
    | .match_ s arms => .match_ (s.ren ξ) (renArms ξ arms)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n
    | .recClosed fs => .recClosed (renFields ξ fs)

  def renList (ξ : Nat → Nat) : List Term → List Term
    | [] => []
    | t :: ts => t.ren ξ :: renList ξ ts

  def renArms (ξ : Nat → Nat) : List (Pat × Term) → List (Pat × Term)
    | [] => []
    | (p, b) :: rest => (p, b.ren (liftRen p.binds ξ)) :: renArms ξ rest

  def renFields (ξ : Nat → Nat) : List (String × Term) → List (String × Term)
    | [] => []
    | (l, t) :: rest => (l, t.ren ξ) :: renFields ξ rest
end

/-- Shifts free de Bruijn indices up by `k`. -/
def Term.shift (k : Nat) (t : Term) : Term :=
  t.ren (· + k)

/-- Lifts a parallel substitution under `k` binders. -/
def liftSubst (k : Nat) (σ : Nat → Term) (i : Nat) : Term :=
  if i < k then .var i else (σ (i - k)).shift k

mutual
  def Term.subst (σ : Nat → Term) : Term → Term
    | .var i => σ i
    | .ctor c args => .ctor c (substList σ args)
    | .call name args => .call name (substList σ args)
    | .prim op args => .prim op (substList σ args)
    | .lam hint dom body => .lam hint dom (body.subst (liftSubst 1 σ))
    | .app f a => .app (f.subst σ) (a.subst σ)
    | .letIn hint val body => .letIn hint (val.subst σ) (body.subst (liftSubst 1 σ))
    | .if_ c y n => .if_ (c.subst σ) (y.subst σ) (n.subst σ)
    | .match_ s arms => .match_ (s.subst σ) (substArms σ arms)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n
    | .recClosed fs => .recClosed (substFields σ fs)

  def substList (σ : Nat → Term) : List Term → List Term
    | [] => []
    | t :: ts => t.subst σ :: substList σ ts

  def substArms (σ : Nat → Term) : List (Pat × Term) → List (Pat × Term)
    | [] => []
    | (p, b) :: rest => (p, b.subst (liftSubst p.binds σ)) :: substArms σ rest

  def substFields (σ : Nat → Term) : List (String × Term) → List (String × Term)
    | [] => []
    | (l, t) :: rest => (l, t.subst σ) :: substFields σ rest
end

@[simp] theorem substList_length (σ : Nat → Term) (ts : List Term) :
    (substList σ ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [substList, ih]

@[simp] theorem renList_length (ξ : Nat → Nat) (ts : List Term) :
    (renList ξ ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [renList, ih]

/-- Builds a parallel substitution from a value environment (`0` innermost). -/
def envSubst (vals : List Term) (i : Nat) : Term :=
  match vals[i]? with
  | some v => v
  | none => .var (i - vals.length)

/-- Substitutes outer-to-inner pattern bindings `bs` (`bs.reverse` puts innermost at `0`). -/
def substBindings (bs : List Term) (body : Term) : Term :=
  body.subst (envSubst bs.reverse)

/-- Substitutes a single innermost binder `0 := arg`. -/
def substOne (arg body : Term) : Term :=
  body.subst (envSubst [arg])

theorem liftRen_id (k : Nat) : liftRen k id = id := by
  funext i
  simp only [liftRen, id]
  split
  · rfl
  · omega

theorem liftRen_comp (k : Nat) (ξ₁ ξ₂ : Nat → Nat) :
    (fun i => liftRen k ξ₂ (liftRen k ξ₁ i)) = liftRen k (fun i => ξ₂ (ξ₁ i)) := by
  funext i
  simp only [liftRen]
  split
  · rfl
  · rename_i h
    have h₂ : ¬ (ξ₁ (i - k) + k < k) := by omega
    have hsub : ξ₁ (i - k) + k - k = ξ₁ (i - k) := by omega
    simp [h₂, hsub]

theorem liftSubst_var (k : Nat) : liftSubst k Term.var = Term.var := by
  funext i
  simp only [liftSubst, Term.shift, Term.ren]
  split
  · rfl
  · congr 1; omega

mutual
  theorem Term.ren_id (t : Term) : t.ren id = t := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.ren, renList_id]
    | call n args => simp [Term.ren, renList_id]
    | prim op args => simp [Term.ren, renList_id]
    | lam h d b => simp [Term.ren, liftRen_id, Term.ren_id b]
    | app f a => simp [Term.ren, Term.ren_id f, Term.ren_id a]
    | letIn h v b => simp [Term.ren, liftRen_id, Term.ren_id v, Term.ren_id b]
    | if_ c y n => simp [Term.ren, Term.ren_id c, Term.ren_id y, Term.ren_id n]
    | match_ s arms => simp [Term.ren, Term.ren_id s, renArms_id]
    | recClosed fs => simp [Term.ren, renFields_id]

  theorem renList_id (ts : List Term) : renList id ts = ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [renList, Term.ren_id t, renList_id ts]

  theorem renArms_id (arms : List (Pat × Term)) : renArms id arms = arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [renArms, liftRen_id, Term.ren_id b, renArms_id rest]

  theorem renFields_id (fs : List (String × Term)) : renFields id fs = fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [renFields, Term.ren_id t, renFields_id rest]
end

mutual
  theorem Term.ren_ren (ξ₁ ξ₂ : Nat → Nat) (t : Term) :
      (t.ren ξ₁).ren ξ₂ = t.ren (fun i => ξ₂ (ξ₁ i)) := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.ren, renList_ren]
    | call n args => simp [Term.ren, renList_ren]
    | prim op args => simp [Term.ren, renList_ren]
    | lam h d b => simp [Term.ren, Term.ren_ren, liftRen_comp]
    | app f a => simp [Term.ren, Term.ren_ren]
    | letIn h v b => simp [Term.ren, Term.ren_ren, liftRen_comp]
    | if_ c y n => simp [Term.ren, Term.ren_ren]
    | match_ s arms => simp [Term.ren, Term.ren_ren, renArms_ren]
    | recClosed fs => simp [Term.ren, renFields_ren]

  theorem renList_ren (ξ₁ ξ₂ : Nat → Nat) (ts : List Term) :
      renList ξ₂ (renList ξ₁ ts) = renList (fun i => ξ₂ (ξ₁ i)) ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [renList, Term.ren_ren, renList_ren]

  theorem renArms_ren (ξ₁ ξ₂ : Nat → Nat) (arms : List (Pat × Term)) :
      renArms ξ₂ (renArms ξ₁ arms) = renArms (fun i => ξ₂ (ξ₁ i)) arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [renArms, Term.ren_ren, liftRen_comp, renArms_ren]

  theorem renFields_ren (ξ₁ ξ₂ : Nat → Nat) (fs : List (String × Term)) :
      renFields ξ₂ (renFields ξ₁ fs) = renFields (fun i => ξ₂ (ξ₁ i)) fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [renFields, Term.ren_ren, renFields_ren]
end

theorem liftSubst_ren_comm (k : Nat) (ξ : Nat → Nat) (σ : Nat → Term) :
    (fun i => liftSubst k σ (liftRen k ξ i)) = liftSubst k (fun i => σ (ξ i)) := by
  funext i
  simp only [liftRen, liftSubst]
  split
  · rfl
  · rename_i h
    have h₂ : ¬ (ξ (i - k) + k < k) := by omega
    have hsub : ξ (i - k) + k - k = ξ (i - k) := by omega
    simp [h₂, hsub]

mutual
  theorem Term.ren_subst (ξ : Nat → Nat) (σ : Nat → Term) (t : Term) :
      (t.ren ξ).subst σ = t.subst (fun i => σ (ξ i)) := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.ren, Term.subst, renList_subst]
    | call n args => simp [Term.ren, Term.subst, renList_subst]
    | prim op args => simp [Term.ren, Term.subst, renList_subst]
    | lam h d b => simp [Term.ren, Term.subst, Term.ren_subst, liftSubst_ren_comm]
    | app f a => simp [Term.ren, Term.subst, Term.ren_subst]
    | letIn h v b => simp [Term.ren, Term.subst, Term.ren_subst, liftSubst_ren_comm]
    | if_ c y n => simp [Term.ren, Term.subst, Term.ren_subst]
    | match_ s arms => simp [Term.ren, Term.subst, Term.ren_subst, renArms_subst]
    | recClosed fs => simp [Term.ren, Term.subst, renFields_subst]

  theorem renList_subst (ξ : Nat → Nat) (σ : Nat → Term) (ts : List Term) :
      substList σ (renList ξ ts) = substList (fun i => σ (ξ i)) ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [renList, substList, Term.ren_subst, renList_subst]

  theorem renArms_subst (ξ : Nat → Nat) (σ : Nat → Term) (arms : List (Pat × Term)) :
      substArms σ (renArms ξ arms) = substArms (fun i => σ (ξ i)) arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [renArms, substArms, Term.ren_subst, liftSubst_ren_comm, renArms_subst]

  theorem renFields_subst (ξ : Nat → Nat) (σ : Nat → Term) (fs : List (String × Term)) :
      substFields σ (renFields ξ fs) = substFields (fun i => σ (ξ i)) fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [renFields, substFields, Term.ren_subst, renFields_subst]
end

theorem ren_liftSubst_comm (k : Nat) (σ : Nat → Term) (ξ : Nat → Nat) :
    (fun i => (liftSubst k σ i).ren (liftRen k ξ)) = liftSubst k (fun i => (σ i).ren ξ) := by
  funext i
  simp only [liftSubst, Term.shift]
  split
  · rename_i h
    simp [Term.ren, liftRen, h]
  · rename_i h
    rw [Term.ren_ren, Term.ren_ren]
    congr 1
    funext j
    simp only [liftRen]
    have h₂ : ¬ (j + k < k) := by omega
    have hsub : j + k - k = j := by omega
    simp [h₂, hsub]

mutual
  theorem Term.subst_ren (σ : Nat → Term) (ξ : Nat → Nat) (t : Term) :
      (t.subst σ).ren ξ = t.subst (fun i => (σ i).ren ξ) := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.subst, Term.ren, substList_ren]
    | call n args => simp [Term.subst, Term.ren, substList_ren]
    | prim op args => simp [Term.subst, Term.ren, substList_ren]
    | lam h d b => simp [Term.subst, Term.ren, Term.subst_ren, ren_liftSubst_comm]
    | app f a => simp [Term.subst, Term.ren, Term.subst_ren]
    | letIn h v b => simp [Term.subst, Term.ren, Term.subst_ren, ren_liftSubst_comm]
    | if_ c y n => simp [Term.subst, Term.ren, Term.subst_ren]
    | match_ s arms => simp [Term.subst, Term.ren, Term.subst_ren, substArms_ren]
    | recClosed fs => simp [Term.subst, Term.ren, substFields_ren]

  theorem substList_ren (σ : Nat → Term) (ξ : Nat → Nat) (ts : List Term) :
      renList ξ (substList σ ts) = substList (fun i => (σ i).ren ξ) ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [substList, renList, Term.subst_ren, substList_ren]

  theorem substArms_ren (σ : Nat → Term) (ξ : Nat → Nat) (arms : List (Pat × Term)) :
      renArms ξ (substArms σ arms) = substArms (fun i => (σ i).ren ξ) arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [substArms, renArms, Term.subst_ren, ren_liftSubst_comm, substArms_ren]

  theorem substFields_ren (σ : Nat → Term) (ξ : Nat → Nat) (fs : List (String × Term)) :
      renFields ξ (substFields σ fs) = substFields (fun i => (σ i).ren ξ) fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [substFields, renFields, Term.subst_ren, substFields_ren]
end

theorem liftSubst_comp (k : Nat) (σ τ : Nat → Term) :
    (fun i => (liftSubst k σ i).subst (liftSubst k τ)) =
      liftSubst k (fun i => (σ i).subst τ) := by
  funext i
  simp only [liftSubst]
  split
  · rename_i h
    simp [Term.subst, liftSubst, h]
  · rename_i h
    simp only [Term.shift]
    rw [Term.ren_subst, Term.subst_ren]
    congr 1
    funext j
    simp only [liftSubst, Term.shift]
    have h₂ : ¬ (j + k < k) := by omega
    have hsub : j + k - k = j := by omega
    simp [h₂, hsub]

mutual
  theorem Term.subst_comp (σ τ : Nat → Term) (t : Term) :
      (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.subst, substList_comp]
    | call n args => simp [Term.subst, substList_comp]
    | prim op args => simp [Term.subst, substList_comp]
    | lam h d b => simp [Term.subst, Term.subst_comp, liftSubst_comp]
    | app f a => simp [Term.subst, Term.subst_comp]
    | letIn h v b => simp [Term.subst, Term.subst_comp, liftSubst_comp]
    | if_ c y n => simp [Term.subst, Term.subst_comp]
    | match_ s arms => simp [Term.subst, Term.subst_comp, substArms_comp]
    | recClosed fs => simp [Term.subst, substFields_comp]

  theorem substList_comp (σ τ : Nat → Term) (ts : List Term) :
      substList τ (substList σ ts) = substList (fun i => (σ i).subst τ) ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [substList, Term.subst_comp, substList_comp]

  theorem substArms_comp (σ τ : Nat → Term) (arms : List (Pat × Term)) :
      substArms τ (substArms σ arms) = substArms (fun i => (σ i).subst τ) arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [substArms, Term.subst_comp, liftSubst_comp, substArms_comp]

  theorem substFields_comp (σ τ : Nat → Term) (fs : List (String × Term)) :
      substFields τ (substFields σ fs) = substFields (fun i => (σ i).subst τ) fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [substFields, Term.subst_comp, substFields_comp]
end

mutual
  theorem Term.subst_var (t : Term) : t.subst Term.var = t := by
    cases t with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor c args => simp [Term.subst, substList_var]
    | call n args => simp [Term.subst, substList_var]
    | prim op args => simp [Term.subst, substList_var]
    | lam h d b => simp [Term.subst, liftSubst_var, Term.subst_var b]
    | app f a => simp [Term.subst, Term.subst_var f, Term.subst_var a]
    | letIn h v b => simp [Term.subst, liftSubst_var, Term.subst_var v, Term.subst_var b]
    | if_ c y n => simp [Term.subst, Term.subst_var c, Term.subst_var y, Term.subst_var n]
    | match_ s arms => simp [Term.subst, Term.subst_var s, substArms_var]
    | recClosed fs => simp [Term.subst, substFields_var]

  theorem substList_var (ts : List Term) : substList Term.var ts = ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [substList, Term.subst_var t, substList_var ts]

  theorem substArms_var (arms : List (Pat × Term)) : substArms Term.var arms = arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp [substArms, liftSubst_var, Term.subst_var b, substArms_var rest]

  theorem substFields_var (fs : List (String × Term)) : substFields Term.var fs = fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp [substFields, Term.subst_var t, substFields_var rest]
end

@[simp] theorem envSubst_nil : envSubst [] = Term.var := by
  funext i
  simp [envSubst]

theorem shift_subst_envSubst (rs : List Term) (w : Term) :
    (w.shift rs.length).subst (envSubst rs) = w := by
  simp only [Term.shift]
  rw [Term.ren_subst]
  have hfn : (fun i => envSubst rs (i + rs.length)) = Term.var := by
    funext i
    have hnone : rs[i + rs.length]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [envSubst, hnone]
    congr 1
    omega
  rw [hfn, Term.subst_var]

theorem subst_liftSubst_envSubst (rs qEnv : List Term) (t : Term) :
    (t.subst (liftSubst rs.length (envSubst qEnv))).subst (envSubst rs) =
      t.subst (envSubst (rs ++ qEnv)) := by
  rw [Term.subst_comp]
  congr 1
  funext i
  simp only [liftSubst]
  split
  · rename_i hi
    have hrs : (rs ++ qEnv)[i]? = some rs[i] := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    have hri : rs[i]? = some rs[i] := List.getElem?_eq_getElem hi
    simp [Term.subst, envSubst, hrs, hri]
  · rename_i hi
    rw [shift_subst_envSubst]
    have hge : rs.length ≤ i := by omega
    have hrs : (rs ++ qEnv)[i]? = qEnv[i - rs.length]? := List.getElem?_append_right hge
    simp only [envSubst, hrs]
    cases hq : qEnv[i - rs.length]? with
    | some v => rfl
    | none =>
      congr 1
      simp [List.length_append]
      omega

theorem substOne_liftSubst_envSubst (u : Term) (qEnv : List Term) (t : Term) :
    substOne u (t.subst (liftSubst 1 (envSubst qEnv))) =
      t.subst (envSubst (u :: qEnv)) :=
  subst_liftSubst_envSubst [u] qEnv t

theorem substBindings_liftSubst_envSubst {k : Nat} (bs qEnv : List Term) (t : Term)
    (hk : bs.length = k) :
    substBindings bs (t.subst (liftSubst k (envSubst qEnv))) =
      t.subst (envSubst (bs.reverse ++ qEnv)) := by
  have hrev : bs.reverse.length = k := by simp [hk]
  rw [← hrev]
  exact subst_liftSubst_envSubst bs.reverse qEnv t


end Flick.TypeIndex
