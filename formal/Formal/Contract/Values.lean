import Formal.Contract.World

/-!
# Values a contract sees from outside

An argument, a result and a field of a refined value may stand in the body of a function and in
its clauses alike. `Den.outside` is why: a value without a function in it, all its integers in
range, is of both kinds. `Den.hasTy` gives it the type the contract says, once `fits` has
compared the shapes.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth

variable {P : Program}

/-- What `Den` asks more of a kind than of another. -/
structure Kind.le (k l : Kind) : Prop where
  ranged : l.ranged = true → k.ranged = true
  strict : l.strict = true → k.strict = true

theorem Kind.le.refl (k : Kind) : k.le k := ⟨id, id⟩
theorem Kind.data_le (k : Kind) : Kind.data.le k := ⟨fun _ => rfl, fun _ => rfl⟩

mutual
theorem Den.mono {W V : World} {k l : Kind} (hle : W.le V) (hk : k.le l) :
    (v : Sym) → (u : Val) → Den P W k v u → Den P V l v u
  | .int f, .int n, h => by
    simp only [Den] at h ⊢
    exact ⟨(h.2.1 V hle).trans h.1, h.2.1.mono hle, fun hr => h.2.2 (hk.ranged hr)⟩
  | .bool _, .bool _, h => by simpa only [Den] using h
  | .expr _, .bool _, h => by simp only [Den] at h ⊢; exact h.mono hle
  | .unit, .unit, _ => by simp only [Den]
  | .con _ vs, .con _ us, h => by
    simp only [Den] at h ⊢; exact ⟨h.1, Dens.mono hle hk vs us h.2⟩
  | .clo _ env _ _, .clo _ venv _ _, h => by
    simp only [Den] at h ⊢
    exact ⟨h.1, h.2.1, fun hs => h.2.2.1 (hk.strict hs), fun hr => h.2.2.2.1 (hk.ranged hr),
      DenEnv.mono hle hk env venv h.2.2.2.2⟩
  | .fn _ vs, .fn _ us, h => by
    simp only [Den] at h ⊢; exact ⟨h.1, Dens.mono hle hk vs us h.2⟩
  | .sym id _, u, h => by
    simp only [Den] at h ⊢
    exact ⟨Nat.lt_of_lt_of_le h.1 hle.syms, (hle.val id h.1).trans h.2.1, h.2.2⟩
  | .int _, .bool _, h | .int _, .unit, h | .int _, .con .., h | .int _, .clo .., h
  | .int _, .fn .., h | .bool _, .int _, h | .bool _, .unit, h | .bool _, .con .., h
  | .bool _, .clo .., h | .bool _, .fn .., h | .expr _, .int _, h | .expr _, .unit, h
  | .expr _, .con .., h | .expr _, .clo .., h | .expr _, .fn .., h | .unit, .int _, h
  | .unit, .bool _, h | .unit, .con .., h | .unit, .clo .., h | .unit, .fn .., h
  | .con .., .int _, h | .con .., .bool _, h | .con .., .unit, h | .con .., .clo .., h
  | .con .., .fn .., h | .clo .., .int _, h | .clo .., .bool _, h | .clo .., .unit, h
  | .clo .., .con .., h | .clo .., .fn .., h | .fn .., .int _, h | .fn .., .bool _, h
  | .fn .., .unit, h | .fn .., .con .., h | .fn .., .clo .., h => by simp only [Den] at h
theorem Dens.mono {W V : World} {k l : Kind} (hle : W.le V) (hk : k.le l) :
    (vs : List Sym) → (us : List Val) → Dens P W k vs us → Dens P V l vs us
  | [], [], _ => by simp only [Dens]
  | v :: vs, u :: us, h => by
    simp only [Dens] at h ⊢; exact ⟨Den.mono hle hk v u h.1, Dens.mono hle hk vs us h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp only [Dens] at h
theorem DenEnv.mono {W V : World} {k l : Kind} (hle : W.le V) (hk : k.le l) :
    (env : List (Name × Sym)) → (venv : List (Name × Val)) →
      DenEnv P W k env venv → DenEnv P V l env venv
  | [], [], _ => by simp only [DenEnv]
  | (_, v) :: env, (_, u) :: venv, h => by
    simp only [DenEnv] at h ⊢
    exact ⟨h.1, Den.mono hle hk v u h.2.1, DenEnv.mono hle hk env venv h.2.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp only [DenEnv] at h
end

section
variable {W V : World} {k l : Kind}

theorem Den.grow {v : Sym} {u : Val} (h : Den P W k v u) (hle : W.le V) : Den P V k v u :=
  Den.mono hle (.refl k) v u h
theorem Den.weaken {v : Sym} {u : Val} (h : Den P W k v u) (hk : k.le l) : Den P W l v u :=
  Den.mono (.refl W) hk v u h
theorem DenEnv.grow {env : Env} {venv : ValEnv} (h : DenEnv P W k env venv) (hle : W.le V) :
    DenEnv P V k env venv := DenEnv.mono hle (.refl k) env venv h
theorem DenEnv.weaken {env : Env} {venv : ValEnv} (h : DenEnv P W k env venv) (hk : k.le l) :
    DenEnv P W l env venv := DenEnv.mono (.refl W) hk env venv h
theorem Dens.grow {vs : List Sym} {us : List Val} (h : Dens P W k vs us) (hle : W.le V) :
    Dens P V k vs us := Dens.mono hle (.refl k) vs us h
theorem Dens.weaken {vs : List Sym} {us : List Val} (h : Dens P W k vs us) (hk : k.le l) :
    Dens P W l vs us := Dens.mono (.refl W) hk vs us h

theorem Dens.length : {vs : List Sym} → {us : List Val} → Dens P W k vs us →
    us.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Dens] at h; simp only [List.length_cons, Dens.length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp only [Dens] at h

theorem Dens.append : {vs ws : List Sym} → {us xs : List Val} → Dens P W k vs us →
    Dens P W k ws xs → Dens P W k (vs ++ ws) (us ++ xs)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [Dens, List.cons_append] at h ⊢; exact ⟨h.1, Dens.append h.2 h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by simp only [Dens] at h

theorem DenEnv.append : {env e : Env} → {venv ve : ValEnv} → DenEnv P W k env venv →
    DenEnv P W k e ve → DenEnv P W k (env ++ e) (venv ++ ve)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [DenEnv, List.cons_append] at h ⊢; exact ⟨h.1, h.2.1, DenEnv.append h.2.2 h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by simp only [DenEnv] at h

theorem DenEnv.reverse {venv : ValEnv} : {env : Env} → DenEnv P W k env venv →
    DenEnv P W k env.reverse venv.reverse := by
  induction venv with
  | nil => intro env h; cases env with
    | nil => exact h
    | cons => simp only [DenEnv] at h
  | cons b venv ih => intro env h; cases env with
    | nil => simp only [DenEnv] at h
    | cons a env =>
      simp only [DenEnv] at h
      rw [List.reverse_cons, List.reverse_cons]
      exact (ih h.2.2).append (by simp only [DenEnv]; exact ⟨h.1, h.2.1, trivial⟩)

theorem DenEnv.zip : {names : List Name} → {vs : List Sym} → {us : List Val} →
    Dens P W k vs us → DenEnv P W k (names.zip vs) (names.zip us)
  | [], _, _, _ => by simp only [List.zip_nil_left, DenEnv]
  | _ :: _, [], [], _ => by simp only [List.zip_nil_right, DenEnv]
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [Dens] at h
    simp only [List.zip_cons_cons, DenEnv]; exact ⟨trivial, h.1, DenEnv.zip h.2⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp only [Dens] at h

theorem DenEnv.bindAll {names : List Name} {vs : List Sym} {us : List Val} {env : Env}
    {venv : ValEnv} (h : Dens P W k vs us) (henv : DenEnv P W k env venv) :
    DenEnv P W k (bindAll names vs env) (bindAll names us venv) :=
  (DenEnv.zip h).reverse.append henv

theorem DenEnv.lookup {x : Name} {v : Sym} : {env : Env} → {venv : ValEnv} →
    DenEnv P W k env venv → env.lookup x = some v → ∃ u, venv.lookup x = some u ∧ Den P W k v u
  | [], [], _, h => by simp at h
  | (y, w) :: env, (z, u) :: venv, h, hx => by
    simp only [DenEnv] at h
    obtain ⟨rfl, hd, hrest⟩ := h
    simp only [List.lookup_cons] at hx ⊢
    split at hx
    · next hxy => simp only [Option.some.injEq] at hx; exact ⟨u, by simp, hx ▸ hd⟩
    · next hxy => exact DenEnv.lookup hrest hx
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp only [DenEnv] at h

end

/-! ## What leaves a body or a clause -/

mutual
/-- A value without a function in it, its integers in range, is of every kind. -/
theorem Den.outside {W : World} {k l : Kind} : (v : Sym) → (u : Val) → Den P W k v u →
    v.escapes = false → (k.ranged = false → ∀ f ∈ v.ints, inRange 32 true (f.eval W.int)) →
    Den P W l v u
  | .int f, .int n, h, _, hr => by
    simp only [Den] at h ⊢
    refine ⟨h.1, h.2.1, fun _ => ?_⟩
    cases hk : k.ranged with
    | true => exact h.2.2 hk
    | false => exact h.1 ▸ hr hk f (by simp [Sym.ints])
  | .con _ vs, .con _ us, h, he, hr => by
    simp only [Den] at h ⊢
    simp only [Sym.escapes] at he
    simp only [Sym.ints] at hr
    exact ⟨h.1, Dens.outside vs us h.2 he hr⟩
  | .bool _, u, h, _, _ | .expr _, u, h, _, _ | .unit, u, h, _, _ => by
    cases u <;> simp only [Den] at h ⊢ <;> exact h
  | .sym .., u, h, _, _ => by simpa only [Den] using h
  | .clo .., _, _, he, _ | .fn .., _, _, he, _ => by simp [Sym.escapes] at he
  | .int _, .bool _, h, _, _ | .int _, .unit, h, _, _ | .int _, .con .., h, _, _
  | .int _, .clo .., h, _, _ | .int _, .fn .., h, _, _ | .con .., .int _, h, _, _
  | .con .., .bool _, h, _, _ | .con .., .unit, h, _, _ | .con .., .clo .., h, _, _
  | .con .., .fn .., h, _, _ => by simp only [Den] at h
theorem Dens.outside {W : World} {k l : Kind} : (vs : List Sym) → (us : List Val) →
    Dens P W k vs us → Sym.escapesAny vs = false →
    (k.ranged = false → ∀ f ∈ Sym.intsOf vs, inRange 32 true (f.eval W.int)) → Dens P W l vs us
  | [], [], _, _, _ => by simp only [Dens]
  | v :: vs, u :: us, h, he, hr => by
    simp only [Dens] at h ⊢
    simp only [Sym.escapesAny, Bool.or_eq_false_iff] at he
    simp only [Sym.intsOf, List.mem_append] at hr
    exact ⟨Den.outside v u h.1 he.1 fun hk f hf => hr hk f (.inl hf),
      Dens.outside vs us h.2 he.2 fun hk f hf => hr hk f (.inr hf)⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp only [Dens] at h
end

/-! ## Types -/

theorem hasTy_any {v : Val} {a : Name} : HasTy P v (.rigid a) := by
  cases v <;> simp only [HasTy]
theorem hasTy_fn {v : Val} {s t : Ty} : HasTy P v (.fn s t) := by cases v <;> simp only [HasTy]
theorem hasTy_refused {v : Val} : HasTy P v .refused := by cases v <;> simp only [HasTy]

theorem Ty.les_length : {ts us : List Ty} → Ty.les ts us = true → ts.length = us.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Ty.les, Bool.and_eq_true] at h
    simp only [List.length_cons, Ty.les_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.les] at h

mutual
theorem Ty.le_refl : (t : Ty) → t.le t = true
  | .int | .bool | .unit | .rigid _ | .fn .. | .refused => by simp [Ty.le]
  | .tuple ts => by simp only [Ty.le, Ty.les_refl ts]
  | .data _ ts => by simp [Ty.le, Ty.les_refl ts]
theorem Ty.les_refl : (ts : List Ty) → Ty.les ts ts = true
  | [] => rfl
  | t :: ts => by simp [Ty.les, Ty.le_refl t, Ty.les_refl ts]
end

theorem argOf_le (a : Name) : (params : List Name) → (ts us : List Ty) → Ty.les ts us = true →
    (argOf a params ts).le (argOf a params us) = true
  | [], _, _, _ => by simp [argOf, Ty.le]
  | _ :: _, [], [], _ => by simp [argOf, Ty.le]
  | p :: ps, t :: ts, u :: us, h => by
    simp only [Ty.les, Bool.and_eq_true] at h
    simp only [argOf]
    split
    · exact h.1
    · exact argOf_le a ps ts us h.2
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [Ty.les] at h

mutual
theorem inst_le (params : List Name) {ts us : List Ty} (h : Ty.les ts us = true) :
    (t : Ty) → (t.inst params ts).le (t.inst params us) = true
  | .int | .bool | .unit | .fn .. | .refused => by simp [Ty.inst, Ty.le]
  | .rigid a => by simpa only [Ty.inst] using argOf_le a params ts us h
  | .tuple xs => by simpa only [Ty.inst, Ty.le] using insts_le params h xs
  | .data _ xs => by simpa [Ty.inst, Ty.le] using insts_le params h xs
theorem insts_le (params : List Name) {ts us : List Ty} (h : Ty.les ts us = true) :
    (xs : List Ty) → Ty.les (Ty.insts params ts xs) (Ty.insts params us xs) = true
  | [] => rfl
  | x :: xs => by simp [Ty.insts, Ty.les, inst_le params h x, insts_le params h xs]
end

theorem Ty.insts_length (params : List Name) (args : List Ty) :
    (ts : List Ty) → (Ty.insts params args ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp only [Ty.insts, List.length_cons, Ty.insts_length params args ts]

mutual
/-- A value of a type is one of each type above it. -/
theorem HasTy.le : (v : Val) → (t u : Ty) → HasTy P v t → t.le u = true → HasTy P v u
  | v, _, .rigid _, _, _ => hasTy_any
  | v, _, .fn .., _, _ => hasTy_fn
  | v, _, .refused, _, _ => hasTy_refused
  | v, .int, .int, h, _ | v, .bool, .bool, h, _ | v, .unit, .unit, h, _ => h
  | .con c vs, .tuple ts, .tuple us, h, hle => by
    simp only [Ty.le] at hle
    simp only [HasTy] at h ⊢
    exact ⟨Ty.les_length hle ▸ h.1, HasTys.le vs ts us h.2 hle⟩
  | .con c vs, .data d ts, .data e us, h, hle => by
    simp only [Ty.le, Bool.and_eq_true, beq_iff_eq] at hle
    obtain ⟨rfl, hle⟩ := hle
    simp only [HasTy] at h ⊢
    obtain ⟨decl, k, xs, hdecl, hk, hc, h⟩ := h
    exact ⟨decl, k, xs, hdecl, hk, hc, HasTys.le vs _ _ h (insts_le decl.params hle xs)⟩
  | .int _, .tuple _, .tuple _, h, _ | .bool _, .tuple _, .tuple _, h, _
  | .unit, .tuple _, .tuple _, h, _ | .clo .., .tuple _, .tuple _, h, _
  | .fn .., .tuple _, .tuple _, h, _ | .int _, .data .., .data .., h, _
  | .bool _, .data .., .data .., h, _ | .unit, .data .., .data .., h, _
  | .clo .., .data .., .data .., h, _ | .fn .., .data .., .data .., h, _ => by
    simp only [HasTy] at h
  | _, .int, .bool, _, h | _, .int, .unit, _, h | _, .int, .tuple _, _, h
  | _, .int, .data .., _, h | _, .bool, .int, _, h | _, .bool, .unit, _, h
  | _, .bool, .tuple _, _, h | _, .bool, .data .., _, h | _, .unit, .int, _, h
  | _, .unit, .bool, _, h | _, .unit, .tuple _, _, h | _, .unit, .data .., _, h
  | _, .tuple _, .int, _, h | _, .tuple _, .bool, _, h | _, .tuple _, .unit, _, h
  | _, .tuple _, .data .., _, h | _, .data .., .int, _, h | _, .data .., .bool, _, h
  | _, .data .., .unit, _, h | _, .data .., .tuple _, _, h | _, .rigid _, .int, _, h
  | _, .rigid _, .bool, _, h | _, .rigid _, .unit, _, h | _, .rigid _, .tuple _, _, h
  | _, .rigid _, .data .., _, h | _, .fn .., .int, _, h | _, .fn .., .bool, _, h
  | _, .fn .., .unit, _, h | _, .fn .., .tuple _, _, h | _, .fn .., .data .., _, h
  | _, .refused, .int, _, h | _, .refused, .bool, _, h | _, .refused, .unit, _, h
  | _, .refused, .tuple _, _, h | _, .refused, .data .., _, h => by simp [Ty.le] at h
theorem HasTys.le : (vs : List Val) → (ts us : List Ty) → HasTys P vs ts →
    Ty.les ts us = true → HasTys P vs us
  | [], [], [], _, _ => by simp only [HasTys]
  | v :: vs, t :: ts, u :: us, h, hle => by
    simp only [Ty.les, Bool.and_eq_true] at hle
    simp only [HasTys] at h ⊢
    exact ⟨HasTy.le v t u h.1 hle.1, HasTys.le vs ts us h.2 hle.2⟩
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [Ty.les] at h
  | _ :: _, [], [], h, _ | [], _ :: _, _ :: _, h, _ => by simp only [HasTys] at h
end

end Flick.Contract
