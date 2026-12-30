import Formal.Contract.Values
import Formal.Revision.Carry
import Formal.Revision.Types

/-!
# Arguments that nothing looks into

The statement about two bodies takes each type parameter as `Int`. `HasTy.marked` splits a value
of a type into what the checker can see and the rest: a context with a place for each value of a
type parameter and for each function. With the stand-ins in these places the value still has its
type, so all that is known of a function holds there too. With an `Int` in each place it is a
value of the type that the statement has (`AtInt`).

`Image.same` is the way back: two results that agree whichever `Int`s the stand-ins get were the
same before.
-/

namespace Flick.Contract

open Flick.FixedWidth

mutual
/-- The type with `Int` for each type parameter. -/
def Ty.atInt : Ty → Ty
  | .rigid _ => .int
  | .tuple ts => .tuple (Ty.atInts ts)
  | .data d ts => .data d (Ty.atInts ts)
  | t => t
def Ty.atInts : List Ty → List Ty
  | [] => []
  | t :: ts => t.atInt :: Ty.atInts ts
end

mutual
/-- The second type is the first one with `Int` for some of its type parameters. Nothing is asked
of the type of a function, for nothing is known of its values. -/
inductive AtInt : Ty → Ty → Prop
  | refl : AtInt t t
  | rigid : AtInt (.rigid a) .int
  | fn : AtInt (.fn t u) (.fn t' u')
  | tuple {ts us : List Ty} : AtInts ts us → AtInt (.tuple ts) (.tuple us)
  | data {ts us : List Ty} : AtInts ts us → AtInt (.data d ts) (.data d us)
inductive AtInts : List Ty → List Ty → Prop
  | nil : AtInts [] []
  | cons {ts us : List Ty} : AtInt t u → AtInts ts us → AtInts (t :: ts) (u :: us)
end

theorem AtInts.refl : (ts : List Ty) → AtInts ts ts
  | [] => .nil
  | _ :: ts => .cons .refl (.refl ts)

theorem AtInts.length {ts us : List Ty} : AtInts ts us → ts.length = us.length
  | .nil => rfl
  | .cons _ h => by simp [h.length]

mutual
theorem Ty.atInt_is : (t : Ty) → AtInt t t.atInt
  | .int | .bool | .unit | .fn .. | .refused => .refl
  | .rigid _ => .rigid
  | .tuple ts => .tuple (Ty.atInts_is ts)
  | .data _ ts => .data (Ty.atInts_is ts)
theorem Ty.atInts_is : (ts : List Ty) → AtInts ts (Ty.atInts ts)
  | [] => .nil
  | t :: ts => .cons t.atInt_is (Ty.atInts_is ts)
end

theorem AtInt.argOf {a : Name} : {ps : List Name} → {ts us : List Ty} → AtInts ts us →
    AtInt (argOf a ps ts) (argOf a ps us)
  | [], _, _, _ | _ :: _, _, _, .nil => .refl
  | p :: ps, _, _, .cons h hs => by
    simp only [Contract.argOf]
    split
    · exact h
    · exact AtInt.argOf hs

mutual
theorem AtInt.inst {ps : List Name} {ts us : List Ty} (h : AtInts ts us) :
    (t : Ty) → AtInt (t.inst ps ts) (t.inst ps us)
  | .int | .bool | .unit | .refused => .refl
  | .rigid _ => .argOf h
  | .tuple vs => .tuple (AtInts.insts h vs)
  | .data _ vs => .data (AtInts.insts h vs)
  | .fn _ _ => .fn
theorem AtInts.insts {ps : List Name} {ts us : List Ty} (h : AtInts ts us) :
    (vs : List Ty) → AtInts (Ty.insts ps ts vs) (Ty.insts ps us vs)
  | [] => .nil
  | v :: vs => .cons (AtInt.inst h v) (AtInts.insts h vs)
end

/-- `C` keeps the names of the constructors of the types in `T`. -/
structure Change.Keeps (C : Change) (T : Name → Prop) : Prop where
  tuple : ∀ n, C.ctor (.tuple n) = .tuple n
  data : ∀ d k n, T d → C.ctor (.data d k n) = .data d k n

/-- The types in `T` name only types in `T`, and `S` has the declarations of `P`. -/
structure Shares (P S : Program) (T : Name → Prop) : Prop where
  decl : ∀ d decl, T d → P.decl? d = some decl → S.decl? d = some decl
  fields : ∀ d decl, T d → P.decl? d = some decl → ∀ c ∈ decl.ctors, ∀ e ∈ Ty.datasAll c.2, T e

variable {P S : Program} {T : Name → Prop}

mutual
/-- A value made of numbers, `Bool`s and constructors, and of values with `A`. -/
inductive Val.Built (A : Val → Prop) : Val → Prop
  | part : A v → Val.Built A v
  | int : Val.Built A (.int n)
  | bool : Val.Built A (.bool b)
  | unit : Val.Built A .unit
  | con {vs : List Val} : Val.BuiltAll A vs → Val.Built A (.con c vs)
inductive Val.BuiltAll (A : Val → Prop) : List Val → Prop
  | nil : Val.BuiltAll A []
  | cons {vs : List Val} : Val.Built A v → Val.BuiltAll A vs → Val.BuiltAll A (v :: vs)
end

/-- A value of the type with a place for each part that the checker does not look into. -/
structure Marked (P S : Program) (T : Name → Prop) (v : Val) (ty : Ty)
    (m : (Val → Val) → Val) : Prop where
  same : m id = v
  typed : ∀ f, HasTy P (m f) ty
  image : ∀ {R : Program} {C : Change} {code : Arith}, C.Keeps T →
    Image R C code (m .standIn) (m C.stand)
  ints : ∀ {φ : Val → Int}, (∀ u, inRange 32 true (φ u)) → ∀ {ty'}, AtInt ty ty' →
    HasTy S (m fun u => .int (φ u)) ty'
  built : ∀ f, Val.Built (fun v => ∃ u, v = f u) (m f)

structure MarkedAll (P S : Program) (T : Name → Prop) (vs : List Val) (ts : List Ty)
    (m : (Val → Val) → List Val) : Prop where
  same : m id = vs
  typed : ∀ f, HasTys P (m f) ts
  image : ∀ {R : Program} {C : Change} {code : Arith}, C.Keeps T →
    Images R C code (m .standIn) (m C.stand)
  ints : ∀ {φ : Val → Int}, (∀ u, inRange 32 true (φ u)) → ∀ {ts'}, AtInts ts ts' →
    HasTys S (m fun u => .int (φ u)) ts'
  built : ∀ f, Val.BuiltAll (fun v => ∃ u, v = f u) (m f)

/-- The whole value is such a part. -/
theorem Marked.whole {v : Val} {ty : Ty} (h : ∀ P v, HasTy P v ty)
    (h' : ∀ {ty'}, AtInt ty ty' → ty' = .int ∨ ∀ P v, HasTy P v ty') :
    Marked P S T v ty fun f => f v where
  same := rfl
  typed _ := h _ _
  image _ := .stand
  ints hφ _ hg := (h' hg).elim (fun h => by subst h; exact hφ v) fun h => h _ _
  built _ := .part ⟨v, rfl⟩

mutual
theorem HasTy.marked (hS : Shares P S T) : (v : Val) → (ty : Ty) → (∀ d ∈ ty.datas, T d) →
    HasTy P v ty → ∃ m, Marked P S T v ty m
  | v, .rigid a, _, _ => ⟨_, .whole (fun _ _ => hasTy_any) fun h => by
      cases h
      · exact .inr fun _ _ => hasTy_any
      · exact .inl rfl⟩
  | v, .fn a b, _, _ => ⟨_, .whole (fun _ _ => hasTy_fn) fun h => by
      cases h <;> exact .inr fun _ _ => hasTy_fn⟩
  | v, .refused, _, _ => ⟨_, .whole (fun _ _ => hasTy_refused) fun h => by
      cases h; exact .inr fun _ _ => hasTy_refused⟩
  | .int n, .int, _, h => ⟨fun _ => .int n, rfl, fun _ => h, fun _ => .int, fun _ _ hg => by
      cases hg; exact h, fun _ => .int⟩
  | .bool b, .bool, _, h => ⟨fun _ => .bool b, rfl, fun _ => h, fun _ => .bool, fun _ _ hg => by
      cases hg; exact h, fun _ => .bool⟩
  | .unit, .unit, _, h => ⟨fun _ => .unit, rfl, fun _ => h, fun _ => .unit, fun _ _ hg => by
      cases hg; exact h, fun _ => .unit⟩
  | .con c vs, .tuple ts, hd, h => by
    simp only [HasTy, Ty.datas] at h hd
    obtain ⟨rfl, h⟩ := h
    obtain ⟨m, hm⟩ := HasTys.marked hS vs ts hd h
    refine ⟨fun f => .con (.tuple ts.length) (m f), by rw [hm.same],
      fun f => by simp only [HasTy]; exact ⟨trivial, hm.typed f⟩, fun {R C code} hC => ?_,
      fun hφ ty' hg => ?_, fun f => .con (hm.built f)⟩
    · have := Image.con (c := .tuple ts.length) (hm.image (R := R) (code := code) hC)
      rwa [hC.tuple] at this
    · cases hg with
      | refl => simp only [HasTy]; exact ⟨trivial, hm.ints hφ (.refl ts)⟩
      | tuple hg => simp only [HasTy]; exact ⟨by rw [hg.length], hm.ints hφ hg⟩
  | .con c vs, .data d args, hd, h => by
    simp only [HasTy, Ty.datas, List.mem_cons] at h hd
    obtain ⟨decl, k, ts, hdecl, hk, rfl, h⟩ := h
    have hT := hd d (.inl rfl)
    obtain ⟨m, hm⟩ := HasTys.marked hS vs _ (fun e he => (Ty.insts_datas ts he).elim
      (hS.fields d decl hT hdecl _ hk e) fun h => hd e (.inr h)) h
    refine ⟨fun f => .con (.data d k ts.length) (m f), by rw [hm.same],
      fun f => by simp only [HasTy]; exact ⟨decl, k, ts, hdecl, hk, rfl, hm.typed f⟩,
      fun {R C code} hC => ?_, fun hφ ty' hg => ?_, fun f => .con (hm.built f)⟩
    · have := Image.con (c := .data d k ts.length) (hm.image (R := R) (code := code) hC)
      rwa [hC.data d _ _ hT] at this
    · have hdecl := hS.decl d decl hT hdecl
      cases hg with
      | refl => simp only [HasTy]; exact ⟨decl, k, ts, hdecl, hk, rfl, hm.ints hφ (.refl _)⟩
      | data hg =>
        simp only [HasTy]; exact ⟨decl, k, ts, hdecl, hk, rfl, hm.ints hφ (.insts hg ts)⟩
  | .int _, .bool, _, h | .int _, .unit, _, h | .int _, .tuple _, _, h
  | .int _, .data _ _, _, h | .bool _, .int, _, h | .bool _, .unit, _, h
  | .bool _, .tuple _, _, h | .bool _, .data _ _, _, h | .unit, .int, _, h
  | .unit, .bool, _, h | .unit, .tuple _, _, h | .unit, .data _ _, _, h
  | .con _ _, .int, _, h | .con _ _, .bool, _, h | .con _ _, .unit, _, h
  | .clo .., .int, _, h | .clo .., .bool, _, h | .clo .., .unit, _, h
  | .clo .., .tuple _, _, h | .clo .., .data _ _, _, h | .fn _ _, .int, _, h
  | .fn _ _, .bool, _, h | .fn _ _, .unit, _, h | .fn _ _, .tuple _, _, h
  | .fn _ _, .data _ _, _, h => by simp [HasTy] at h
theorem HasTys.marked (hS : Shares P S T) : (vs : List Val) → (ts : List Ty) →
    (∀ d ∈ Ty.datasAll ts, T d) → HasTys P vs ts → ∃ m, MarkedAll P S T vs ts m
  | [], [], _, _ => ⟨fun _ => [], rfl, fun _ => trivial, fun _ => .nil, fun _ _ hg => by
      cases hg; trivial, fun _ => .nil⟩
  | v :: vs, t :: ts, hd, h => by
    simp only [HasTys, Ty.datasAll, List.mem_append] at h hd
    obtain ⟨m, hm⟩ := HasTy.marked hS v t (fun d h => hd d (.inl h)) h.1
    obtain ⟨ms, hms⟩ := HasTys.marked hS vs ts (fun d h => hd d (.inr h)) h.2
    refine ⟨fun f => m f :: ms f, by rw [hm.same, hms.same], fun f => ⟨hm.typed f, hms.typed f⟩,
      fun hC => .cons (hm.image hC) (hms.image hC), fun hφ _ hg => ?_,
      fun f => .cons (hm.built f) (hms.built f)⟩
    cases hg with | cons h hs => exact ⟨hm.ints hφ h, hms.ints hφ hs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [HasTys] at h
end

end Flick.Contract
