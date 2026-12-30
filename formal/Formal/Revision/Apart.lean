import Formal.Revision.SameValue

/-!
# Results that agree are the same

`Agrees.eq`: two values of a type that agree are the same value. `Image.same` says it of what they
are the images of: two results with stand-ins in them, that agree whichever `Int`s the stand-ins
get, were the same before. An `Int` cannot take the place of a stand-in by chance, and one
stand-in not that of another, for some choice tells them apart.
-/

namespace Flick.Contract

open Flick.FixedWidth

variable {P Q S : Program} {T : Name → Prop} {code code' : Arith}

mutual
theorem Agrees.eq (hS : S.Distinct) : {ty : Ty} → {v w : Val} → Agrees S ty v w → HasTy S v ty →
    HasTy S w ty → v = w
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ => rfl
  | _, v, w, .unit, h, h' => by cases v <;> cases w <;> simp [HasTy] at h h' ⊢
  | _, _, _, .tuple h, hv, hw => by
    simp only [HasTy] at hv hw
    rw [AgreesAll.eq hS h hv.2 hw.2]
  | _, _, _, .data (d := d) hdecl hk h, hv, hw => by
    simp only [HasTy] at hv hw
    obtain ⟨_, _, ts, hdecl₁, hk₁, hc₁, hv⟩ := hv
    obtain ⟨_, _, us, hdecl₂, hk₂, hc₂, hw⟩ := hw
    rw [hdecl, Option.some.injEq] at hdecl₁ hdecl₂
    subst hdecl₁ hdecl₂
    simp only [Ctor.data.injEq, true_and] at hc₁ hc₂
    obtain ⟨rfl, -⟩ := hc₁
    obtain ⟨rfl, -⟩ := hc₂
    obtain rfl := hS d _ hdecl _ _ _ hk hk₁
    obtain rfl := hS d _ hdecl _ _ _ hk hk₂
    rw [AgreesAll.eq hS h hv hw]
theorem AgreesAll.eq (hS : S.Distinct) : {ts : List Ty} → {vs ws : List Val} →
    AgreesAll S ts vs ws → HasTys S vs ts → HasTys S ws ts → vs = ws
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons h hs, hv, hw => by rw [h.eq hS hv.1 hw.1, hs.eq hS hv.2 hw.2]
end

theorem equalFields_each {eq : Ty → Nat → Nat → Option Term} : (ts : List Ty) → {o n : Nat} →
    {e : Term} → equalFields eq ts o n = some e → ∀ t ∈ ts, ∃ o n e, eq t o n = some e
  | [], _, _, _, _, _, h => by simp at h
  | [t], o, n, e, h, _, ht => by obtain rfl := List.mem_singleton.mp ht; exact ⟨o, n, e, h⟩
  | t :: t' :: ts, o, n, e, h, u, hu => by
    simp only [equalFields, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨one, h₁, rest, h₂, -⟩ := h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨o, n, one, h₁⟩
    · exact equalFields_each (t' :: ts) h₂ u hu

theorem equalArms_each {eq : Nat → Ty → Nat → Nat → Option Term} {new : Term} {several : Bool}
    {b : Nat} {d : Name} {decl : Decl} {args : List Ty} : (ctors : List (Name × List Ty)) →
    {arms : List (Pat × Term)} → equalArms eq new several b d decl args ctors = some arms →
    ∀ c ∈ ctors, ∃ arm,
      equalArm eq new several b (.data d c.1 c.2.length) (Ty.insts decl.params args c.2) = some arm
  | [], _, _, _, h => by simp at h
  | (k, ts) :: rest, arms, h, c, hc => by
    simp only [equalArms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨arm, h₁, _, h₂, -⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨arm, h₁⟩
    · exact equalArms_each rest h₂ c hc

theorem AgreesAll.self : (ts : List Ty) → (∀ t ∈ ts, ∀ v, HasTy S v t → Agrees S t v v) →
    {vs : List Val} → HasTys S vs ts → AgreesAll S ts vs vs
  | [], _, [], _ => .nil
  | t :: ts, h, v :: vs, hv =>
    .cons (h t (by simp) v hv.1) (AgreesAll.self ts (fun u hu => h u (by simp [hu])) hv.2)
  | [], _, _ :: _, h | _ :: _, _, [], h => by simp [HasTys] at h

/-- Where a type has an equality, each value of it agrees with itself. -/
theorem Agrees.self : (fuel : Nat) → {ty : Ty} → {old new e : Term} → {b : Nat} →
    equalTerm S fuel ty old new b = some e → ∀ v, HasTy S v ty → Agrees S ty v v
  | 0, _, _, _, _, _, h, _, _ => by simp [equalTerm] at h
  | fuel + 1, ty, old, new, e, b, h, v, hv => by
    cases ty with
    | int => cases v <;> simp only [HasTy] at hv; exact .int
    | bool => cases v <;> simp only [HasTy] at hv; exact .bool
    | unit => exact .unit
    | tuple ts =>
      simp only [equalTerm, equalArm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨_, h, -⟩, -⟩ := h
      cases v <;> simp only [HasTy] at hv
      obtain ⟨rfl, hv⟩ := hv
      refine .tuple (.self ts (fun t ht v hv => ?_) hv)
      obtain ⟨_, _, _, h⟩ := equalFields_each ts h t ht
      exact Agrees.self fuel h v hv
    | data d args =>
      simp only [equalTerm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨decl, hdecl, _, h, -⟩ := h
      cases v <;> simp only [HasTy] at hv
      obtain ⟨_, k, ts, hdecl', hk, rfl, hv⟩ := hv
      rw [hdecl, Option.some.injEq] at hdecl'
      subst hdecl'
      obtain ⟨_, h⟩ := equalArms_each _ h _ hk
      simp only [equalArm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, h, -⟩ := h
      refine .data hdecl hk (.self _ (fun t ht v hv => ?_) hv)
      obtain ⟨_, _, _, h⟩ := equalFields_each _ h t ht
      exact Agrees.self fuel h v hv
    | _ => simp [equalTerm] at h

/-- **The equality term is true just of the same value**, at two values of its type. -/
theorem equalTerm_same (hS : S.Distinct) {fuel b x y : Nat} {ty : Ty} {e : Term} {a : Arith}
    (h : equalTerm S fuel ty (.var x) (.var y) b = some e) (hx : x < b) (hy : y < b)
    {env : ValEnv} {v w : Val} (hv : env.lookup x = some v) (hw : env.lookup y = some w)
    (hvt : HasTy S v ty) (hwt : HasTy S w ty) :
    Run S (.term a env e) (.bool true) ↔ v = w :=
  (equalTerm_run hS fuel b h hx hy hv hw).trans
    ⟨fun h => h.eq hS hvt hwt, fun h' => h' ▸ .self fuel h v hvt⟩

/-- What has an `Int` for its image is that `Int`, or a stand-in. -/
theorem Image.int_right {C : Change} {v w : Val} {n : Int} (h : Image P C code v w)
    (hw : w = .int n) : v = .int n ∨ ∃ u, v = u.standIn ∧ C.stand u = .int n := by
  cases h with
  | int => exact .inl hw
  | stand => exact .inr ⟨_, rfl, hw⟩
  | _ => simp at hw

mutual
/-- Each function in the value is a stand-in. -/
def Val.Settled : Val → Prop
  | .int _ | .bool _ | .unit => True
  | .con _ vs => Val.SettledAll vs
  | v => ∃ u, v = Val.standIn u
def Val.SettledAll : List Val → Prop
  | [] => True
  | v :: vs => v.Settled ∧ Val.SettledAll vs
end

mutual
/-- Such a value has one image, if no code is in the arithmetic that a stand-in names. -/
theorem Image.unique {C : Change} (hC : ∀ b, ¬ C.arith .exact b) : {v w w' : Val} → v.Settled →
    Image P C code v w → Image Q C code' v w' → w = w'
  | _, _, _, _, .int, h | _, _, _, _, .bool, h | _, _, _, _, .unit, h => by cases h; rfl
  | _, _, _, hv, .con hs, h => by
    cases h with | con hs' =>
    simp only [Val.Settled] at hv
    rw [Images.unique hC hv hs hs']
  | _, _, _, _, .stand, h => by
    cases h with
    | stand => rfl
    | clo _ ha => exact (hC _ ha).elim
  | _, _, _, hv, .clo _ ha _ _ _, _ => by
    simp only [Val.Settled] at hv
    obtain ⟨u, hu⟩ := hv
    simp only [Val.standIn, Val.clo.injEq] at hu
    exact (hC _ (hu.1 ▸ ha)).elim
  | _, _, _, hv, .fn .., _ | _, _, _, hv, .code .., _ => by
    simp only [Val.Settled] at hv
    obtain ⟨u, hu⟩ := hv
    simp at hu
theorem Images.unique {C : Change} (hC : ∀ b, ¬ C.arith .exact b) : {vs ws ws' : List Val} →
    Val.SettledAll vs → Images P C code vs ws → Images Q C code' vs ws' → ws = ws'
  | _, _, _, _, .nil, h => by cases h; rfl
  | _, _, _, hv, .cons h hs, h' => by
    cases h' with | cons h' hs' =>
    simp only [Val.SettledAll] at hv
    rw [Image.unique hC hv.1 h h', Images.unique hC hv.2 hs hs']
end

/-- An `Int` for each value of a type parameter. -/
def Choice (φ : Val → Int) : Prop := ∀ u, inRange 32 true (φ u)

theorem Choice.const {n : Int} (h : inRange 32 true n) : Choice fun _ => n := fun _ => h

/-- The two sides of the statement, for each choice. -/
structure Sides (T : Name → Prop) (C C' : (Val → Int) → Change) : Prop where
  stand : ∀ φ, (C φ).stand = fun u => .int (φ u)
  stand' : ∀ φ, (C' φ).stand = fun u => .int (φ u)
  keeps : ∀ φ, (C φ).Keeps T
  keeps' : ∀ φ, (C' φ).Keeps T

variable {C C' : (Val → Int) → Change}

/-- Values that have the same `Int` for their image, whatever the choice. -/
theorem Image.same_int (hC : Sides T C C') {v v' : Val} (h : ∀ φ, Choice φ → ∃ n,
    Image P (C φ) code v (.int n) ∧ Image Q (C' φ) code' v' (.int n)) : v = v' ∧ v.Settled := by
  have h₀ : inRange 32 true 0 := by decide
  have h₁ : inRange 32 true 1 := by decide
  have key : ∀ φ, Choice φ → ∃ n, (v = .int n ∨ ∃ u, v = Val.standIn u ∧ φ u = n) ∧
      (v' = .int n ∨ ∃ u, v' = Val.standIn u ∧ φ u = n) := fun φ hφ => by
    obtain ⟨n, h, h'⟩ := h φ hφ
    have h := h.int_right rfl
    have h' := h'.int_right rfl
    simp only [hC.stand, hC.stand', Val.int.injEq] at h h'
    exact ⟨n, h, h'⟩
  obtain ⟨n, hn, hn'⟩ := key (fun _ => 0) (.const h₀)
  obtain ⟨m, hm, hm'⟩ := key (fun _ => 1) (.const h₁)
  rcases hn with rfl | ⟨u, rfl, hn⟩ <;> rcases hn' with rfl | ⟨u', rfl, hn'⟩
  · exact ⟨rfl, trivial⟩
  · simp at hm hm'; omega
  · simp at hm hm'; omega
  · refine ⟨?_, u, rfl⟩
    classical
    by_cases hu : u = u'
    · rw [hu]
    · obtain ⟨n, h, h'⟩ := key (fun x => if x = u then 1 else 0) fun x => by
        dsimp only; split
        · exact h₁
        · exact h₀
      simp at h h'
      simp [← h, Ne.symm hu] at h'

variable {R : Program}

mutual
/-- **Results that agree for every choice are the same.** `R` is any program that types both. -/
theorem Image.same (hS : Shares R S T) (hone : S.Distinct) (hC : Sides T C C') :
    (v : Val) → {v' : Val} → {ty ty' : Ty} → (∀ d ∈ ty.datas, T d) → AtInt ty ty' →
    HasTy R v ty → HasTy R v' ty → (∀ φ, Choice φ → ∃ w w', Image P (C φ) code v w ∧
      Image Q (C' φ) code' v' w' ∧ Agrees S ty' w w') → v = v' ∧ v.Settled
  | v, _, .rigid _, _, _, hg, _, _, h => Image.same_int hC fun φ hφ => by
    obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
    cases hg <;> cases h
    exact ⟨_, hw, hw'⟩
  | v, _, .fn _ _, _, _, hg, _, _, h | v, _, .refused, _, _, hg, _, _, h => by
    obtain ⟨_, _, _, _, h⟩ := h _ (.const (n := 0) (by decide))
    cases hg <;> cases h
  | v, _, .int, _, _, hg, _, _, h => Image.same_int hC fun φ hφ => by
    obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
    cases hg; cases h
    exact ⟨_, hw, hw'⟩
  | .unit, v', .unit, _, _, _, _, hv', _ => by
    cases v' <;> simp only [HasTy] at hv'
    exact ⟨rfl, trivial⟩
  | .bool b, v', .bool, _, _, hg, _, hv', h => by
    cases v' <;> simp only [HasTy] at hv'
    obtain ⟨_, _, hw, hw', h⟩ := h _ (.const (n := 0) (by decide))
    cases hg; cases h; cases hw; cases hw'
    exact ⟨rfl, trivial⟩
  | .con c vs, v', .tuple ts, ty', hd, hg, hv, hv', h => by
    cases v' <;> simp only [HasTy] at hv hv'
    obtain ⟨rfl, hv⟩ := hv
    obtain ⟨rfl, hv'⟩ := hv'
    obtain ⟨us, rfl, hgs⟩ : ∃ us, ty' = Ty.tuple us ∧ AtInts ts us := by
      cases hg with
      | refl => exact ⟨ts, rfl, .refl ts⟩
      | tuple hg => exact ⟨_, rfl, hg⟩
    refine (fun h => ⟨congrArg _ h.1, h.2⟩) (Images.same hS hone hC vs hd hgs hv hv' fun φ hφ => ?_)
    obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
    cases hw with | con hw =>
    cases hw' with | con hw' =>
    rw [(hC.keeps φ).tuple, (hC.keeps' φ).tuple, hgs.length] at h
    cases h with | tuple h =>
    exact ⟨_, _, hw, hw', h⟩
  | .con c vs, v', .data d args, ty', hd, hg, hv, hv', h => by
    cases v' <;> simp only [HasTy] at hv hv'
    next c' vs' =>
    obtain ⟨decl, k, ts, hdecl, hk, rfl, hv⟩ := hv
    obtain ⟨_, k', ts', hdecl', hk', rfl, hv'⟩ := hv'
    rw [hdecl, Option.some.injEq] at hdecl'
    subst hdecl'
    simp only [Ty.datas, List.mem_cons] at hd
    have hT := hd d (.inl rfl)
    have hdeclS := hS.decl d decl hT hdecl
    obtain ⟨us, rfl, hgs⟩ : ∃ us, ty' = Ty.data d us ∧ AtInts args us := by
      cases hg with
      | refl => exact ⟨args, rfl, .refl args⟩
      | data hg => exact ⟨_, rfl, hg⟩
    have key : ∀ φ, Choice φ → ∃ ws ws', k = k' ∧ ts = ts' ∧ Images P (C φ) code vs ws ∧
        Images Q (C' φ) code' vs' ws' ∧ AgreesAll S (Ty.insts decl.params us ts) ws ws' := by
      intro φ hφ
      obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
      generalize hc : Ctor.data d k ts.length = c at hw
      generalize hc' : Ctor.data d k' ts'.length = c' at hw'
      cases hw with | con hw =>
      cases hw' with | con hw' =>
      subst hc hc'
      rw [(hC.keeps φ).data _ _ _ hT, (hC.keeps' φ).data _ _ _ hT] at h
      generalize hc : Ctor.data d k ts.length = c at h
      generalize hc' : Ctor.data d k' ts'.length = c' at h
      cases h with | data hdecl₁ hk₁ hag =>
      rw [hdeclS, Option.some.injEq] at hdecl₁
      subst hdecl₁
      simp only [Ctor.data.injEq, true_and] at hc hc'
      obtain ⟨rfl, -⟩ := hc
      obtain ⟨rfl, -⟩ := hc'
      obtain rfl := hone d _ hdeclS _ _ _ hk hk₁
      obtain rfl := hone d _ hdeclS _ _ _ hk hk'
      exact ⟨_, _, rfl, rfl, hw, hw', hag⟩
    obtain ⟨_, _, rfl, rfl, -⟩ := key _ (.const (n := 0) (by decide))
    refine (fun h => ⟨congrArg _ h.1, h.2⟩) (Images.same hS hone hC vs (fun e he =>
      (Ty.insts_datas ts he).elim (hS.fields d decl hT hdecl _ hk e) fun h => hd e (.inr h))
      (.insts hgs ts) hv hv' fun φ hφ => ?_)
    obtain ⟨ws, ws', -, -, h⟩ := key φ hφ
    exact ⟨ws, ws', h⟩
  | .int _, _, .bool, _, _, _, h, _, _ | .int _, _, .unit, _, _, _, h, _, _
  | .int _, _, .tuple _, _, _, _, h, _, _ | .int _, _, .data _ _, _, _, _, h, _, _
  | .bool _, _, .unit, _, _, _, h, _, _ | .bool _, _, .tuple _, _, _, _, h, _, _
  | .bool _, _, .data _ _, _, _, _, h, _, _ | .unit, _, .bool, _, _, _, h, _, _
  | .unit, _, .tuple _, _, _, _, h, _, _ | .unit, _, .data _ _, _, _, _, h, _, _
  | .con _ _, _, .bool, _, _, _, h, _, _ | .con _ _, _, .unit, _, _, _, h, _, _
  | .clo .., _, .bool, _, _, _, h, _, _ | .clo .., _, .unit, _, _, _, h, _, _
  | .clo .., _, .tuple _, _, _, _, h, _, _ | .clo .., _, .data _ _, _, _, _, h, _, _
  | .fn _ _, _, .bool, _, _, _, h, _, _ | .fn _ _, _, .unit, _, _, _, h, _, _
  | .fn _ _, _, .tuple _, _, _, _, h, _, _ | .fn _ _, _, .data _ _, _, _, _, h, _, _ => by
    simp [HasTy] at h
theorem Images.same (hS : Shares R S T) (hone : S.Distinct) (hC : Sides T C C') :
    (vs : List Val) → {vs' : List Val} → {ts ts' : List Ty} → (∀ d ∈ Ty.datasAll ts, T d) →
    AtInts ts ts' → HasTys R vs ts → HasTys R vs' ts → (∀ φ, Choice φ → ∃ ws ws',
      Images P (C φ) code vs ws ∧ Images Q (C' φ) code' vs' ws' ∧ AgreesAll S ts' ws ws') →
    vs = vs' ∧ Val.SettledAll vs
  | [], vs', ts, _, _, _, hv, hv', _ => by
    cases ts <;> simp only [HasTys] at hv
    cases vs' <;> simp only [HasTys] at hv'
    exact ⟨rfl, trivial⟩
  | v :: vs, vs', ts, _, hd, hg, hv, hv', h => by
    cases ts <;> simp only [HasTys] at hv
    cases vs' <;> simp only [HasTys] at hv'
    cases hg with | cons hg hgs =>
    simp only [Ty.datasAll, List.mem_append] at hd
    have hhd := Image.same hS hone hC v (fun d h => hd d (.inl h)) hg hv.1 hv'.1 fun φ hφ => by
      obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
      cases h with | cons h _ =>
      cases hw with | cons hw _ =>
      cases hw' with | cons hw' _ =>
      exact ⟨_, _, hw, hw', h⟩
    have htl := Images.same hS hone hC vs (fun d h => hd d (.inr h)) hgs hv.2 hv'.2 fun φ hφ => by
      obtain ⟨_, _, hw, hw', h⟩ := h φ hφ
      cases h with | cons _ h =>
      cases hw with | cons _ hw =>
      cases hw' with | cons _ hw' =>
      exact ⟨_, _, hw, hw', h⟩
    exact ⟨by rw [hhd.1, htl.1], hhd.2, htl.2⟩
end

end Flick.Contract
