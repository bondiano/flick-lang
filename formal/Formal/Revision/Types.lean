import Formal.Revision.Code

/-!
# Types of two revisions

A type parameter may have another name in each revision. The type of a function is compared
without those names (`Ty.erase`), and a data type by its declaration with a number for each of
its parameters (`Decl.place`). The order of its constructors does not count, since they are found by
name (`Decl.Same`). The same values are then of the type (`HasTy.same`).
-/

namespace Flick.Contract

mutual
/-- The type with one name for every type parameter. The compiler asks for more, that each stands
at the same place; what follows does not need it. -/
def Ty.erase : Ty → Ty
  | .rigid _ => .rigid 0
  | .tuple ts => .tuple (Ty.erases ts)
  | .data d ts => .data d (Ty.erases ts)
  | .fn a b => .fn a.erase b.erase
  | t => t
def Ty.erases : List Ty → List Ty
  | [] => []
  | t :: ts => t.erase :: Ty.erases ts
end

mutual
/-- The data types a type names. -/
def Ty.datas : Ty → List Name
  | .tuple ts => Ty.datasAll ts
  | .data d ts => d :: Ty.datasAll ts
  | .fn a b => a.datas ++ b.datas
  | _ => []
def Ty.datasAll : List Ty → List Name
  | [] => []
  | t :: ts => t.datas ++ Ty.datasAll ts
end

mutual
/-- The type with the place of each parameter among `ps` for its name. -/
def Ty.place (ps : List Name) : Ty → Ty
  | .rigid a => .rigid (a.index ps)
  | .tuple ts => .tuple (Ty.places ps ts)
  | .data d ts => .data d (Ty.places ps ts)
  | .fn a b => .fn (a.place ps) (b.place ps)
  | t => t
def Ty.places (ps : List Name) : List Ty → List Ty
  | [] => []
  | t :: ts => t.place ps :: Ty.places ps ts
end

/-- A declaration without the names of its parameters. -/
def Decl.place (d : Decl) : Nat × List (Name × List Ty) :=
  (d.params.length, d.ctors.map fun c => (c.1, Ty.places d.params c.2))

/-- As many parameters and the same constructors with the same fields, in any order. -/
def Decl.Same (d e : Decl) : Prop :=
  d.params.length = e.params.length ∧ ∀ c, c ∈ d.place.2 ↔ c ∈ e.place.2

theorem Decl.Same.of_place {d e : Decl} (h : d.place = e.place) : d.Same e :=
  ⟨congrArg Prod.fst h, fun _ => by rw [h]⟩

theorem Decl.Same.symm {d e : Decl} (h : d.Same e) : e.Same d :=
  ⟨h.1.symm, fun c => (h.2 c).symm⟩

/-- `T` holds data types that both programs declare the same way, and all that these name. -/
structure SameTypes (P Q : Program) (T : Name → Prop) : Prop where
  decl : ∀ d, T d → Option.Rel Decl.Same (P.decl? d) (Q.decl? d)
  fields : ∀ d decl, T d → P.decl? d = some decl → ∀ c ∈ decl.ctors, ∀ e ∈ Ty.datasAll c.2, T e

variable {P Q : Program} {T : Name → Prop}

mutual
theorem Ty.datas_erase : (t : Ty) → t.erase.datas = t.datas
  | .int | .bool | .unit | .refused | .rigid _ => rfl
  | .tuple ts | .data _ ts => by simp only [Ty.erase, Ty.datas, Ty.datasAll_erases ts]
  | .fn a b => by simp only [Ty.erase, Ty.datas, a.datas_erase, b.datas_erase]
theorem Ty.datasAll_erases : (ts : List Ty) → Ty.datasAll (Ty.erases ts) = Ty.datasAll ts
  | [] => rfl
  | t :: ts => by simp only [Ty.erases, Ty.datasAll, t.datas_erase, Ty.datasAll_erases ts]
end

theorem Ty.erases_length : (ts : List Ty) → (Ty.erases ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Ty.erases, Ty.erases_length ts]

theorem Ty.places_length (ps : List Name) : (ts : List Ty) → (Ty.places ps ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Ty.places, Ty.places_length ps ts]

mutual
theorem Ty.datas_place (ps : List Name) : (t : Ty) → (t.place ps).datas = t.datas
  | .int | .bool | .unit | .refused | .rigid _ => rfl
  | .tuple ts | .data _ ts => by simp only [Ty.place, Ty.datas, Ty.datasAll_places ps ts]
  | .fn a b => by simp only [Ty.place, Ty.datas, a.datas_place ps, b.datas_place ps]
theorem Ty.datasAll_places (ps : List Name) : (ts : List Ty) →
    Ty.datasAll (Ty.places ps ts) = Ty.datasAll ts
  | [] => rfl
  | t :: ts => by simp only [Ty.places, Ty.datasAll, t.datas_place ps, Ty.datasAll_places ps ts]
end

/-- A constructor of the one declaration is in the other, with the same fields. -/
theorem Decl.ctor_same {d e : Decl} (h : d.Same e) {k : Name} {ts : List Ty}
    (hk : (k, ts) ∈ d.ctors) : d.params.length = e.params.length ∧
      ∃ us, (k, us) ∈ e.ctors ∧ Ty.places d.params ts = Ty.places e.params us := by
  have := (h.2 _).mp
    (List.mem_map_of_mem (f := fun c : Name × List Ty => (c.1, Ty.places d.params c.2)) hk)
  obtain ⟨⟨k', us⟩, hmem, heq⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at heq
  exact ⟨h.1, us, heq.1 ▸ hmem, heq.2.symm⟩

theorem _root_.Option.Rel.right {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) {y : β} (hb : b = some y) : ∃ x, a = some x ∧ r x y := by
  subst hb; cases h with | some h => exact ⟨_, rfl, h⟩

theorem _root_.Option.Rel.left {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) {x : α} (ha : a = some x) : ∃ y, b = some y ∧ r x y := by
  subst ha; cases h with | some h => exact ⟨_, rfl, h⟩

theorem SameTypes.symm (h : SameTypes P Q T) : SameTypes Q P T where
  decl d hd := by
    have := h.decl d hd
    revert this
    cases P.decl? d <;> cases Q.decl? d <;> intro this <;> cases this
    · exact .none
    · next this => exact .some this.symm
  fields d decl hd hdecl c hc e he := by
    obtain ⟨old, hold, hsame⟩ := (h.decl d hd).right hdecl
    obtain ⟨-, us, hus, heq⟩ := Decl.ctor_same hsame.symm (k := c.1) (ts := c.2) hc
    refine h.fields d old hd hold _ hus e ?_
    rwa [← Ty.datasAll_places old.params, ← heq, Ty.datasAll_places]

theorem argOf_same {a b : Name} : {ps qs : List Name} → {ts us : List Ty} →
    ps.length = qs.length → a.index ps = b.index qs → Ty.erases ts = Ty.erases us →
    (argOf a ps ts).erase = (argOf b qs us).erase
  | [], [], _, _, _, _, _ => by simp [argOf, Ty.erase]
  | _ :: _, _ :: _, [], [], _, _, _ => by simp [argOf, Ty.erase]
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, _, h | _ :: _, _ :: _, _ :: _, [], _, _, h => by
    simp [Ty.erases] at h
  | p :: ps, q :: qs, t :: ts, u :: us, hl, hi, h => by
    simp only [Ty.erases, List.cons.injEq] at h
    simp only [Name.index] at hi
    simp only [argOf, eq_comm (a := p), eq_comm (a := q)]
    by_cases ha : a = p <;> by_cases hb : b = q <;> simp only [ha, hb, ite_true, ite_false] at hi ⊢
    · exact h.1
    · simp at hi
    · simp at hi
    · exact argOf_same (by simpa using hl) (Nat.succ.inj hi) h.2

mutual
theorem Ty.inst_same {ps qs : List Name} {ts us : List Ty} (hl : ps.length = qs.length)
    (h : Ty.erases ts = Ty.erases us) : (t : Ty) → {u : Ty} → t.place ps = u.place qs →
    (t.inst ps ts).erase = (u.inst qs us).erase
  | .rigid a, u, hp => by
    cases u <;> simp only [Ty.place, reduceCtorEq, Ty.rigid.injEq] at hp
    exact argOf_same hl hp h
  | .int, u, hp | .bool, u, hp | .unit, u, hp | .refused, u, hp => by
    cases u <;> simp only [Ty.place, reduceCtorEq] at hp <;> rfl
  | .tuple vs, u, hp => by
    cases u <;> simp only [Ty.place, reduceCtorEq, Ty.tuple.injEq] at hp
    simp only [Ty.inst, Ty.erase, Ty.insts_same hl h vs hp]
  | .data _ vs, u, hp => by
    cases u <;> simp only [Ty.place, reduceCtorEq, Ty.data.injEq] at hp
    simp only [Ty.inst, Ty.erase, hp.1, Ty.insts_same hl h vs hp.2]
  | .fn a b, u, hp => by
    cases u <;> simp only [Ty.place, reduceCtorEq, Ty.fn.injEq] at hp
    simp only [Ty.inst, Ty.erase, a.inst_same hl h hp.1, b.inst_same hl h hp.2]
theorem Ty.insts_same {ps qs : List Name} {ts us : List Ty} (hl : ps.length = qs.length)
    (h : Ty.erases ts = Ty.erases us) : (vs : List Ty) → {ws : List Ty} →
    Ty.places ps vs = Ty.places qs ws →
    Ty.erases (Ty.insts ps ts vs) = Ty.erases (Ty.insts qs us ws)
  | [], ws, hp => by cases ws <;> simp only [Ty.places, reduceCtorEq] at hp; rfl
  | v :: vs, ws, hp => by
    cases ws <;> simp only [Ty.places, reduceCtorEq, List.cons.injEq] at hp
    simp only [Ty.insts, Ty.erases, v.inst_same hl h hp.1, Ty.insts_same hl h vs hp.2]
end

theorem argOf_datas {a d : Name} : {ps : List Name} → {ts : List Ty} →
    d ∈ (argOf a ps ts).datas → d ∈ Ty.datasAll ts
  | [], _, h | _ :: _, [], h => by simp [argOf, Ty.datas] at h
  | p :: ps, t :: ts, h => by
    simp only [argOf] at h
    simp only [Ty.datasAll, List.mem_append]
    split at h
    · exact .inl h
    · exact .inr (argOf_datas h)

mutual
theorem Ty.inst_datas {ps : List Name} {ts : List Ty} {d : Name} : (t : Ty) →
    d ∈ (t.inst ps ts).datas → d ∈ t.datas ∨ d ∈ Ty.datasAll ts
  | .rigid _, h => .inr (argOf_datas h)
  | .int, h | .bool, h | .unit, h | .refused, h => .inl h
  | .tuple vs, h => by simp only [Ty.inst, Ty.datas] at h ⊢; exact Ty.insts_datas vs h
  | .data e vs, h => by
    simp only [Ty.inst, Ty.datas, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (Ty.insts_datas vs h).imp_left .inr
  | .fn a b, h => by
    simp only [Ty.inst, Ty.datas, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (a.inst_datas h).imp_left .inl
    · exact (b.inst_datas h).imp_left .inr
theorem Ty.insts_datas {ps : List Name} {ts : List Ty} {d : Name} : (vs : List Ty) →
    d ∈ Ty.datasAll (Ty.insts ps ts vs) → d ∈ Ty.datasAll vs ∨ d ∈ Ty.datasAll ts
  | [], h => .inl h
  | v :: vs, h => by
    simp only [Ty.insts, Ty.datasAll, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (v.inst_datas h).imp_left .inl
    · exact (Ty.insts_datas vs h).imp_left .inr
end

mutual
/-- A value of a type is one of the same type of the other revision. -/
theorem HasTy.same (hT : SameTypes P Q T) : (v : Val) → (t : Ty) → {u : Ty} → t.erase = u.erase →
    (∀ d ∈ t.datas, T d) → HasTy P v t → HasTy Q v u
  | .con c vs, .tuple ts, u, he, hd, h => by
    cases u <;> simp only [Ty.erase, reduceCtorEq, Ty.tuple.injEq] at he
    simp only [HasTy, Ty.datas] at h hd ⊢
    have := congrArg List.length he
    simp only [Ty.erases_length] at this
    exact ⟨this ▸ h.1, HasTys.same hT vs ts he hd h.2⟩
  | .con c vs, .data d args, u, he, hd, h => by
    cases u <;> simp only [Ty.erase, reduceCtorEq, Ty.data.injEq] at he
    obtain ⟨rfl, he⟩ := he
    simp only [HasTy, Ty.datas, List.mem_cons] at h hd ⊢
    obtain ⟨decl, k, ts, hdecl, hk, hc, hvs⟩ := h
    obtain ⟨decl', hdecl', hsame⟩ := (hT.decl d (hd d (.inl rfl))).left hdecl
    obtain ⟨hl, us, hk', hp⟩ := Decl.ctor_same hsame hk
    refine ⟨decl', k, us, hdecl', hk', ?_,
      HasTys.same hT vs _ (Ty.insts_same hl he ts hp) (fun e h => ?_) hvs⟩
    · have := congrArg List.length hp
      simp only [Ty.places_length] at this
      exact this ▸ hc
    · exact (Ty.insts_datas ts h).elim (hT.fields d decl (hd d (.inl rfl)) hdecl _ hk e)
        fun h => hd e (.inr h)
  | v, .rigid _, u, he, _, _ | v, .fn _ _, u, he, _, _ | v, .refused, u, he, _, _ => by
    cases u <;> simp only [Ty.erase, reduceCtorEq] at he <;> cases v <;> simp only [HasTy]
  | .int _, .int, u, he, _, h | .bool _, .bool, u, he, _, h | .unit, .unit, u, he, _, h => by
    cases u <;> simp only [Ty.erase, reduceCtorEq] at he
    exact h
  | .int _, .bool, _, _, _, h | .int _, .unit, _, _, _, h | .int _, .tuple _, _, _, _, h
  | .int _, .data _ _, _, _, _, h | .bool _, .int, _, _, _, h | .bool _, .unit, _, _, _, h
  | .bool _, .tuple _, _, _, _, h | .bool _, .data _ _, _, _, _, h | .unit, .int, _, _, _, h
  | .unit, .bool, _, _, _, h | .unit, .tuple _, _, _, _, h | .unit, .data _ _, _, _, _, h
  | .con _ _, .int, _, _, _, h | .con _ _, .bool, _, _, _, h | .con _ _, .unit, _, _, _, h
  | .clo .., .int, _, _, _, h | .clo .., .bool, _, _, _, h | .clo .., .unit, _, _, _, h
  | .clo .., .tuple _, _, _, _, h | .clo .., .data _ _, _, _, _, h | .fn _ _, .int, _, _, _, h
  | .fn _ _, .bool, _, _, _, h | .fn _ _, .unit, _, _, _, h | .fn _ _, .tuple _, _, _, _, h
  | .fn _ _, .data _ _, _, _, _, h => by simp [HasTy] at h
theorem HasTys.same (hT : SameTypes P Q T) : (vs : List Val) → (ts : List Ty) → {us : List Ty} →
    Ty.erases ts = Ty.erases us → (∀ d ∈ Ty.datasAll ts, T d) → HasTys P vs ts → HasTys Q vs us
  | [], [], us, he, _, _ => by
    cases us <;> simp only [Ty.erases, reduceCtorEq] at he
    simp only [HasTys]
  | v :: vs, t :: ts, us, he, hd, h => by
    cases us <;> simp only [Ty.erases, reduceCtorEq, List.cons.injEq] at he
    simp only [HasTys, Ty.datasAll, List.mem_append] at h hd ⊢
    exact ⟨HasTy.same hT v t he.1 (fun d h => hd d (.inl h)) h.1,
      HasTys.same hT vs ts he.2 (fun d h => hd d (.inr h)) h.2⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [HasTys] at h
end

end Flick.Contract
