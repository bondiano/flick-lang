import Formal.Contract.Run

/-!
# Values computed

`compute` finds the value that `Run` gives a job, if the fuel lasts: with it a concrete call is
settled by evaluation. `breaks` does so for a call that breaks a contract: where it says `true`
the contract is false (`breaks_sound`), so no certificate of it may ever be accepted. Nothing in
the soundness of the checker rests on this file.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine

def Val.int? : Val → Option Int
  | .int n => some n
  | _ => none
def Val.bool? : Val → Option Bool
  | .bool b => some b
  | _ => none
def Val.ctor? : Val → Option Ctor
  | .con c _ => some c
  | _ => none

def compute (P : Program) : Nat → Job → Option Val
  | 0, _ => none
  | fuel + 1, .term a env t =>
    let eval (s : Term) : Option Val := compute P fuel (.term a env s)
    match t with
    | .var x => env.lookup x
    | .int n => some (.int n)
    | .bool b => some (.bool b)
    | .unit => some .unit
    | .con c => some (.con c [])
    | .lam x t => some (.clo a env x t)
    | .add s t => do
      some (.int (← a.result ((← (← eval s).int?) + (← (← eval t).int?))))
    | .sub s t => do
      some (.int (← a.result ((← (← eval s).int?) - (← (← eval t).int?))))
    | .neg s => do some (.int (← a.result (-(← (← eval s).int?))))
    | .cmp op s t => do some (.bool (op.eval (← (← eval s).int?) (← (← eval t).int?)))
    | .boolEq e s t => do
      some (.bool (((← (← eval s).bool?) == (← (← eval t).bool?)) == e))
    | .tagEq e s t => do
      some (.bool (((← (← eval s).ctor?) == (← (← eval t).ctor?)) == e))
    | .not s => do some (.bool (!(← (← eval s).bool?)))
    | .and s t => eval (.ite s t (.bool false))
    | .or s t => eval (.ite s (.bool true) t)
    | .ite c t e => do eval (if ← (← eval c).bool? then t else e)
    | .bind x s t => do compute P fuel (.term a ((x, ← eval s) :: env) t)
    | .case s cases => do compute P fuel (.arms a env (← eval s) cases)
    | .app s t _ => do compute P fuel (.apply (← eval s) (← eval t))
    | .ref (.value f) =>
      match P.fn? f with
      | some g => if g.params = [] then compute P fuel (.term .wraps [] g.body) else some (.fn f [])
      | none => do compute P fuel (.term .wraps [] (← P.def? (.value f)))
    | .ref (.method f) => do compute P fuel (.term .wraps [] (← P.def? (.method f)))
    | .ref (.operator f) => do compute P fuel (.term a [] (← P.def? (.operator f)))
  | fuel + 1, .apply (.clo a env x t) u => compute P fuel (.term a ((x, u) :: env) t)
  | _ + 1, .apply (.con c vs) u =>
    if vs.length < c.arity then some (.con c (vs ++ [u])) else none
  | fuel + 1, .apply (.fn f vs) u => do
    let g ← P.fn? f
    if vs.length + 1 < g.params.length then some (.fn f (vs ++ [u]))
    else compute P fuel (.term .wraps (bindAll (g.params.map (·.1)) (vs ++ [u]) []) g.body)
  | _ + 1, .apply _ _ => none
  | _ + 1, .arms _ _ _ [] => none
  | fuel + 1, .arms a env u ((p, t) :: rest) =>
    match p.run u with
    | none => none
    | some none => compute P fuel (.arms a env u rest)
    | some (some bs) => compute P fuel (.term a (extend bs env) t)

theorem int?_eq {v : Val} {n : Int} (h : v.int? = some n) : v = .int n := by
  cases v <;> simp_all [Val.int?]
theorem bool?_eq {v : Val} {b : Bool} (h : v.bool? = some b) : v = .bool b := by
  cases v <;> simp_all [Val.bool?]
theorem ctor?_eq {v : Val} {c : Ctor} (h : v.ctor? = some c) : ∃ vs, v = .con c vs := by
  cases v <;> simp_all [Val.ctor?]

theorem compute_sound {P : Program} : {fuel : Nat} → {j : Job} → {v : Val} →
    compute P fuel j = some v → Run P j v
  | 0, _, _, h => by simp [compute] at h
  | fuel + 1, .term a env t, v, h => by
    have ih : ∀ {j : Job} {v : Val}, compute P fuel j = some v → Run P j v := compute_sound
    unfold compute at h
    simp only [Option.bind_eq_bind] at h
    split at h
    · exact .var h
    · obtain rfl := Option.some.inj h; exact .int
    · obtain rfl := Option.some.inj h; exact .bool
    · obtain rfl := Option.some.inj h; exact .unit
    · obtain rfl := Option.some.inj h; exact .con
    · obtain rfl := Option.some.inj h; exact .lam
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, w, hw, y, hy, r, hr, rfl⟩ := h
      obtain rfl := int?_eq hx
      obtain rfl := int?_eq hy
      exact .add (ih hu) (ih hw) hr
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, w, hw, y, hy, r, hr, rfl⟩ := h
      obtain rfl := int?_eq hx
      obtain rfl := int?_eq hy
      exact .sub (ih hu) (ih hw) hr
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, r, hr, rfl⟩ := h
      obtain rfl := int?_eq hx
      exact .neg (ih hu) hr
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, w, hw, y, hy, rfl⟩ := h
      obtain rfl := int?_eq hx
      obtain rfl := int?_eq hy
      exact .cmp (ih hu) (ih hw)
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, w, hw, y, hy, rfl⟩ := h
      obtain rfl := bool?_eq hx
      obtain rfl := bool?_eq hy
      exact .boolEq (ih hu) (ih hw)
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, w, hw, y, hy, rfl⟩ := h
      obtain ⟨_, rfl⟩ := ctor?_eq hx
      obtain ⟨_, rfl⟩ := ctor?_eq hy
      exact .tagEq (ih hu) (ih hw)
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨u, hu, x, hx, rfl⟩ := h
      obtain rfl := bool?_eq hx
      exact .not (ih hu)
    · exact .and (ih h)
    · exact .or (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, x, hx, h⟩ := h
      obtain rfl := bool?_eq hx
      exact .ite (ih hu) (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact .bind (ih hu) (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact .case (ih hu) (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, h⟩ := h
      exact .app (ih hu) (ih hw) (ih h)
    · split at h
      · next hg =>
        split at h
        · next hnil => exact .const hg hnil (ih h)
        · next hne => obtain rfl := Option.some.inj h; exact .fn hg hne
      · next hg =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨t, ht, h⟩ := h
        exact .value hg ht (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      exact .method ht (ih h)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      exact .operator ht (ih h)
  | fuel + 1, .apply (.clo a env x t) u, v, h => by
    simp only [compute] at h; exact .beta (compute_sound h)
  | fuel + 1, .apply (.con c vs) u, v, h => by
    simp only [compute] at h
    split at h
    · next hlen => obtain rfl := Option.some.inj h; exact .fill hlen
    · simp at h
  | fuel + 1, .apply (.fn f vs) u, v, h => by
    simp only [compute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · next hlen => obtain rfl := Option.some.inj h; exact .more hg hlen
    · next hlen => exact .call hg hlen (compute_sound h)
  | fuel + 1, .apply (.int _) _, _, h | fuel + 1, .apply (.bool _) _, _, h
  | fuel + 1, .apply .unit _, _, h | fuel + 1, .arms _ _ _ [], _, h => by simp [compute] at h
  | fuel + 1, .arms a env u ((p, t) :: rest), v, h => by
    simp only [compute] at h
    split at h
    · simp at h
    · next hp => exact .miss hp (compute_sound h)
    · next hp => exact .hit hp (compute_sound h)

/-! ## A call that breaks a contract -/

mutual
/-- `HasTy` for the values of a call: numbers, `Bool`s and data. One of a type parameter may be
any value. -/
def Val.typed (P : Program) : Val → Ty → Bool
  | .int n, .int => decide (-2147483648 ≤ n ∧ n ≤ 2147483647)
  | .bool _, .bool | .unit, .unit => true
  | .con c vs, .tuple ts => c == .tuple ts.length && Val.typedAll P vs ts
  | .con (.data e k n) vs, .data d args =>
    match P.decl? d with
    | none => false
    | some decl =>
      match decl.ctors.lookup k with
      | none => false
      | some ts => e == d && n == ts.length && Val.typedAll P vs (Ty.insts decl.params args ts)
  | _, .rigid _ => true
  | _, _ => false
def Val.typedAll (P : Program) : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.typed P t && Val.typedAll P vs ts
  | _, _ => false
end

theorem mem_of_lookup' {β : Type} {a : Name} {b : β} :
    {l : List (Name × β)} → l.lookup a = some b → (a, b) ∈ l
  | (x, y) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next hx => simp only [Option.some.injEq] at h; simp [h, beq_iff_eq.mp hx]
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

mutual
theorem typed_sound {P : Program} : (v : Val) → (t : Ty) → v.typed P t = true → HasTy P v t
  | .int n, .int, h => by
    simp only [HasTy]; exact Flick.Omega.inRange_iff.mpr (by simpa [Val.typed] using h)
  | .bool _, .bool, _ | .unit, .unit, _ => by simp only [HasTy]
  | .con c vs, .tuple ts, h => by
    simp only [Val.typed, Bool.and_eq_true, beq_iff_eq] at h
    simp only [HasTy]; exact ⟨h.1, typedAll_sound vs ts h.2⟩
  | .con (.data e k n) vs, .data d args, h => by
    simp only [Val.typed] at h
    split at h
    · simp at h
    · next decl hdecl =>
      split at h
      · simp at h
      · next ts hts =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        simp only [HasTy]
        exact ⟨decl, k, ts, hdecl, mem_of_lookup' hts, rfl, typedAll_sound vs _ h⟩
  | v, .rigid _, _ | v, .fn .., _ | v, .refused, _ => by cases v <;> simp only [HasTy]
  | .con (.tuple _) _, .data .., h | .int _, .bool, h | .int _, .unit, h | .int _, .tuple _, h
  | .int _, .data .., h | .bool _, .int, h | .bool _, .unit, h | .bool _, .tuple _, h
  | .bool _, .data .., h | .unit, .int, h | .unit, .bool, h | .unit, .tuple _, h
  | .unit, .data .., h | .con .., .int, h | .con .., .bool, h | .con .., .unit, h
  | .clo .., .int, h | .clo .., .bool, h | .clo .., .unit, h | .clo .., .tuple _, h
  | .clo .., .data .., h | .fn .., .int, h | .fn .., .bool, h | .fn .., .unit, h
  | .fn .., .tuple _, h | .fn .., .data .., h => by simp [Val.typed] at h
theorem typedAll_sound {P : Program} : (vs : List Val) → (ts : List Ty) →
    Val.typedAll P vs ts = true → HasTys P vs ts
  | [], [], _ => by simp only [HasTys]
  | v :: vs, t :: ts, h => by
    simp only [Val.typedAll, Bool.and_eq_true] at h
    simp only [HasTys]; exact ⟨typed_sound v t h.1, typedAll_sound vs ts h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.typedAll] at h
end

/-- The arguments have the parameters' types, and each `require` is true of them. -/
def allowed (P : Program) (fuel : Nat) (g : Spec) (vals : List Val) : Bool :=
  let env := bindAll (g.params.map (·.1)) vals []
  Val.typedAll P vals (g.params.map (·.2)) &&
    g.requires.all fun r => (compute P fuel (.term .exact env r)).bind Val.bool? == some true

theorem allowed_sound {P : Program} {fuel : Nat} {g : Spec} {vals : List Val}
    (h : allowed P fuel g vals = true) : HasTys P vals (g.params.map (·.2)) ∧
      ∀ r ∈ g.requires, Holds P (bindAll (g.params.map (·.1)) vals []) r := by
  simp only [allowed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨typedAll_sound _ _ h.1, fun r hmem => ?_⟩
  obtain ⟨u, hu, hb⟩ := Option.bind_eq_some_iff.mp (h.2 r hmem)
  obtain rfl := bool?_eq hb
  exact compute_sound hu

/-- The arguments are ones the contract allows, and an `ensure` is false of the result. -/
def breaks (P : Program) (fuel : Nat) (g : Fn) (vals : List Val) : Bool :=
  let env := bindAll (g.params.map (·.1)) vals []
  let clause (t : Term) : Option Val := compute P fuel (.term .exact env t)
  allowed P fuel g.toSpec vals &&
    match compute P fuel (.term .wraps env g.body) with
    | none => false
    | some v => g.ensures.any fun e =>
      ((clause e).bind fun f => compute P fuel (.apply f v)).bind Val.bool? == some false

/-- **A contract with such a call is false.** -/
theorem breaks_sound {P : Program} {fuel : Nat} {g : Fn} {vals : List Val}
    (h : breaks P fuel g vals = true) : ¬ Meets P g := by
  intro hm
  simp only [breaks, Bool.and_eq_true] at h
  obtain ⟨ha, h⟩ := h
  obtain ⟨v, hrun, -, hens⟩ := hm vals (allowed_sound ha).1 (allowed_sound ha).2
  split at h
  · simp at h
  · next w hw =>
    obtain rfl := (compute_sound hw).det hrun
    simp only [List.any_eq_true, beq_iff_eq] at h
    obtain ⟨e, he, h⟩ := h
    obtain ⟨u, hu, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨f', h1, h2⟩ := hens e he
    obtain rfl := (compute_sound hf).det h1
    have := (compute_sound hu).det h2
    rw [this] at hb
    simp [Val.bool?] at hb

end Flick.Contract
