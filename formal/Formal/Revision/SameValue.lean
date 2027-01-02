import Formal.Revision.StandIn

/-!
# The same value, as a term

The statement about two bodies compares their results constructor by constructor, and no `Eq`
instance has a say in it (`equality.rs`). `equalTerm` is that term, for the types that have one:
`Int`, `Bool`, `Unit`, tuples and data types without recursion. `Agrees` is what it finds out
(`equalTerm_run`), and values of the type agree when they are the same (`equalTerm_same`).
-/

namespace Flick.Contract

/-! ## The term -/

/-- `m` names from `b` on, as patterns. -/
def binds (b m : Nat) : List Pat := (List.range' b m).map .bind

/-- `eq` of each pair of fields: those of the one value have the names from `o` on, those of the
other the names from `n` on. -/
def equalFields (eq : Ty → Nat → Nat → Option Term) : List Ty → Nat → Nat → Option Term
  | [], _, _ => some (.bool true)
  | [t], o, n => eq t o n
  | t :: ts, o, n => do
    let one ← eq t o n
    let rest ← equalFields eq ts (o + 1) (n + 1)
    some (.and one rest)

/-- The arm for one constructor. Where there are more, `new` may have another one. -/
def equalArm (eq : Nat → Ty → Nat → Nat → Option Term) (new : Term) (several : Bool) (b : Nat)
    (c : Ctor) (ts : List Ty) : Option (Pat × Term) := do
  let m := ts.length
  let all ← equalFields (eq (b + m + m)) ts b (b + m)
  some (.con c (binds b m), .case new ((.con c (binds (b + m) m), all) ::
    if several then [(.wild, .bool false)] else []))

def equalArms (eq : Nat → Ty → Nat → Nat → Option Term) (new : Term) (several : Bool) (b : Nat)
    (d : Name) (decl : Decl) (args : List Ty) : List (Name × List Ty) → Option (List (Pat × Term))
  | [] => some []
  | (k, ts) :: rest => do
    let arm ← equalArm eq new several b (.data d k ts.length) (Ty.insts decl.params args ts)
    let arms ← equalArms eq new several b d decl args rest
    some (arm :: arms)

/-- `old == new` at the type, or `none` where it has no equality. The names from `b` on are free
for the fields. A data type with recursion runs out of `fuel`. -/
def equalTerm (S : Program) : (fuel : Nat) → Ty → (old new : Term) → (b : Nat) → Option Term
  | 0, _, _, _, _ => none
  | fuel + 1, ty, old, new, b =>
    let eq := fun b t o n => equalTerm S fuel t (.var o) (.var n) b
    match ty with
    | .int => some (.cmp .eq old new)
    | .bool => some (.boolEq true old new)
    | .unit => some (.bool true)
    | .tuple ts => do
      let arm ← equalArm eq new false b (.tuple ts.length) ts
      some (.case old [arm])
    | .data d args => do
      let decl ← S.decl? d
      let arms ← equalArms eq new (decide (1 < decl.ctors.length)) b d decl args decl.ctors
      some (.case old arms)
    | _ => none

/-! ## What it finds out -/

mutual
/-- The values have the same constructors and the same numbers. -/
inductive Agrees (S : Program) : Ty → Val → Val → Prop
  | int : Agrees S .int (.int n) (.int n)
  | bool : Agrees S .bool (.bool b) (.bool b)
  | unit : Agrees S .unit v w
  | tuple {ts : List Ty} {vs ws : List Val} : AgreesAll S ts vs ws →
      Agrees S (.tuple ts) (.con (.tuple ts.length) vs) (.con (.tuple ts.length) ws)
  | data {decl : Decl} {ts args : List Ty} {vs ws : List Val} :
      S.decl? d = some decl → (k, ts) ∈ decl.ctors →
      AgreesAll S (Ty.insts decl.params args ts) vs ws →
      Agrees S (.data d args) (.con (.data d k ts.length) vs) (.con (.data d k ts.length) ws)
inductive AgreesAll (S : Program) : List Ty → List Val → List Val → Prop
  | nil : AgreesAll S [] [] []
  | cons {ts : List Ty} {vs ws : List Val} : Agrees S t v w → AgreesAll S ts vs ws →
      AgreesAll S (t :: ts) (v :: vs) (w :: ws)
end

variable {P Q S : Program} {a : Arith}

theorem AgreesAll.length {ts : List Ty} {vs ws : List Val} : AgreesAll S ts vs ws →
    vs.length = ts.length ∧ ws.length = ts.length
  | .nil => ⟨rfl, rfl⟩
  | .cons _ h => by simp [h.length]

/-- The names from `o` on hold the values. -/
def Fields (env : ValEnv) : Nat → List Val → Prop
  | _, [] => True
  | o, v :: vs => env.lookup o = some v ∧ Fields env (o + 1) vs

theorem Fields.mono {env env' : ValEnv} : {vs : List Val} → {o : Nat} → Fields env o vs →
    (∀ x : Nat, x < o + vs.length → env'.lookup x = env.lookup x) → Fields env' o vs
  | [], _, _, _ => trivial
  | v :: vs, o, h, he => ⟨(he o (by simp)).trans h.1,
      Fields.mono h.2 fun x hx => he x (by simp only [List.length_cons] at hx ⊢; omega)⟩

theorem fields_bound : (vs : List Val) → (b : Nat) → (env : ValEnv) →
    let env' := ((List.range' b vs.length).zip vs).reverse ++ env
    Fields env' b vs ∧ ∀ x : Nat, x < b → env'.lookup x = env.lookup x
  | [], _, _ => ⟨trivial, fun _ _ => rfl⟩
  | v :: vs, b, env => by
    obtain ⟨h, h'⟩ := fields_bound vs (b + 1) ((b, v) :: env)
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    refine ⟨⟨(h' b (by omega)).trans (by simp), h⟩, fun x hx => (h' x (by omega)).trans ?_⟩
    rw [List.lookup_cons, show (x == b) = false by simp; omega]

theorem runs_binds : (vs : List Val) → (b m : Nat) → Pat.runs (binds b m) vs =
    if vs.length = m then some (some ((List.range' b m).zip vs)) else none
  | [], b, 0 => rfl
  | [], b, m + 1 => by simp [binds, List.range'_succ, Pat.runs]
  | v :: vs, b, 0 => by simp [binds, Pat.runs]
  | v :: vs, b, m + 1 => by
    have ih := runs_binds vs (b + 1) m
    simp only [binds] at ih
    simp only [binds, List.range'_succ, List.map_cons, Pat.runs, Pat.run, ih, List.length_cons,
      Nat.add_right_cancel_iff]
    by_cases h : vs.length = m <;> simp [h]

theorem run_binds {c d : Ctor} {vs : List Val} {b m : Nat} :
    (Pat.con c (binds b m)).run (.con d vs) = if d = c then
      if vs.length = m then some (some ((List.range' b m).zip vs)) else none else some none := by
  simp only [Pat.run, runs_binds]

/-- What is asked of a term for the equality at a type: it is about the variables `x` and `y`, and
the names from `b` on are its own. -/
def Decides (S : Program) (a : Arith) (eq : Ty → Nat → Nat → Option Term) (b : Nat) : Prop :=
  ∀ {t e env v w} {x y : Nat}, eq t x y = some e → x < b → y < b → env.lookup x = some v →
    env.lookup y = some w → (Run S (.term a env e) (.bool true) ↔ Agrees S t v w)

theorem equalFields_run {eq : Ty → Nat → Nat → Option Term} {b : Nat}
    (heq : Decides S a eq b) : (ts : List Ty) → {o n : Nat} → {e : Term} → {env : ValEnv} →
    {vs ws : List Val} → equalFields eq ts o n = some e → o + ts.length ≤ b → n + ts.length ≤ b →
    vs.length = ts.length → ws.length = ts.length → Fields env o vs → Fields env n ws →
    (Run S (.term a env e) (.bool true) ↔ AgreesAll S ts vs ws)
  | [], o, n, e, env, vs, ws, h, _, _, hv, hw, _, _ => by
    cases vs <;> cases ws <;> simp at hv hw
    simp only [equalFields, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => .nil, fun _ => .bool⟩
  | [t], o, n, e, env, vs, ws, h, ho, hn, hv, hw, hvs, hws => by
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hv
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hw
    simp only [List.length_singleton] at ho hn
    exact (heq h (by omega) (by omega) hvs.1 hws.1).trans
      ⟨fun h => .cons h .nil, fun h => by cases h; assumption⟩
  | t :: t' :: ts, o, n, e, env, vs, ws, h, ho, hn, hv, hw, hvs, hws => by
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    simp only [equalFields, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨one, h₁, rest, h₂, rfl⟩ := h
    simp only [List.length_cons] at ho hn hv hw
    have h₁ := heq h₁ (by omega) (by omega) hvs.1 hws.1
    have h₂ := equalFields_run heq (t' :: ts) h₂ (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) hvs.2 hws.2
    constructor
    · intro h
      cases h with | and h => cases h with | ite hc h =>
      next c =>
      cases c
      · cases h
      · exact .cons (h₁.mp hc) (h₂.mp h)
    · intro h
      cases h with | cons h hs => exact .and (.ite (h₁.mpr h) (h₂.mpr hs))

/-- The arms of one constructor: where the pattern takes the old value, the arm is true just if the
new one has the same constructor and fields that agree. -/
theorem equalArm_run {eq : Nat → Ty → Nat → Nat → Option Term}
    (heq : ∀ b, Decides S a (eq b) b) {several : Bool} {y b : Nat} {c : Ctor} {ts : List Ty}
    {p : Pat} {t : Term} (h : equalArm eq (.var y) several b c ts = some (p, t)) (hy : y < b)
    {env : ValEnv} {w : Val} (hw : env.lookup y = some w) : p = .con c (binds b ts.length) ∧
      ∀ vs : List Val, vs.length = ts.length →
        (Run S (.term a (extend ((List.range' b ts.length).zip vs) env) t) (.bool true) ↔
          ∃ ws, w = .con c ws ∧ AgreesAll S ts vs ws) := by
  simp only [equalArm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨all, hall, rfl, rfl⟩ := h
  refine ⟨rfl, fun vs hvs => ?_⟩
  obtain ⟨hold, houter⟩ := fields_bound vs b env
  rw [hvs] at hold houter
  have hrun : ∀ ws : List Val, ws.length = ts.length → (Run S (.term a (extend
      ((List.range' (b + ts.length) ts.length).zip ws) (extend
        ((List.range' b ts.length).zip vs) env)) all) (.bool true) ↔ AgreesAll S ts vs ws) := by
    intro ws hws
    obtain ⟨hnew, hinner⟩ := fields_bound ws (b + ts.length)
      (extend ((List.range' b ts.length).zip vs) env)
    rw [hws] at hnew hinner
    exact equalFields_run (heq _) ts hall (by omega) (by omega) hvs hws
      (hold.mono fun x hx => hinner x (by omega)) hnew
  have hvar : Run S (.term a (extend ((List.range' b ts.length).zip vs) env) (.var y)) w :=
    .var ((houter y hy).trans hw)
  constructor
  · intro h
    cases h with | case hu h =>
    obtain rfl := hvar.det hu
    cases h with
    | hit hp h =>
      cases w <;> simp only [Pat.run, reduceCtorEq] at hp
      next d ws =>
      rw [← Pat.run, run_binds] at hp
      split at hp
      · next hd =>
        split at hp
        · next hws =>
          simp only [Option.some.injEq] at hp
          subst hp hd
          exact ⟨ws, rfl, (hrun ws hws).mp h⟩
        · simp at hp
      · simp at hp
    | miss hp h =>
      cases several
      · cases h
      · cases h with
        | hit hp h => cases h
        | miss hp => simp [Pat.run] at hp
  · rintro ⟨ws, rfl, h⟩
    have hws : ws.length = ts.length := h.length.2
    exact .case hvar
      (.hit (by rw [run_binds, ite_eq_left rfl, ite_eq_left hws]) ((hrun ws hws).mpr h))

/-- No declaration has two constructors of one name. The compiler refuses one that has. -/
def Program.Distinct (P : Program) : Prop := ∀ d decl, P.decl? d = some decl →
  ∀ k ts us, (k, ts) ∈ decl.ctors → (k, us) ∈ decl.ctors → ts = us

theorem equalArms_run {eq : Nat → Ty → Nat → Nat → Option Term}
    (heq : ∀ b, Decides S a (eq b) b) {several : Bool} {y b : Nat} {d : Name} {decl : Decl}
    {args : List Ty} (hy : y < b) {env : ValEnv} {v w : Val} (hw : env.lookup y = some w) :
    (ctors : List (Name × List Ty)) → {arms : List (Pat × Term)} →
    (∀ k ts us, (k, ts) ∈ ctors → (k, us) ∈ ctors → ts = us) →
    equalArms eq (.var y) several b d decl args ctors = some arms →
    (Run S (.arms a env v arms) (.bool true) ↔ ∃ k ts vs ws, (k, ts) ∈ ctors ∧
      v = .con (.data d k ts.length) vs ∧ w = .con (.data d k ts.length) ws ∧
      AgreesAll S (Ty.insts decl.params args ts) vs ws)
  | [], arms, _, h => by
    simp only [equalArms, Option.some.injEq] at h
    subst h
    exact ⟨fun h => (by cases h), by simp⟩
  | (k, ts) :: rest, arms, hone, h => by
    simp only [equalArms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨p, t⟩, harm, arms, harms, rfl⟩ := h
    have ih := equalArms_run (v := v) heq hy hw rest (fun k ts us h h' =>
      hone k ts us (.tail _ h) (.tail _ h')) harms
    obtain ⟨rfl, hrun⟩ := equalArm_run heq harm hy hw
    rw [Ty.insts_length] at hrun ⊢
    constructor
    · intro h
      cases h with
      | hit hp h =>
        cases v <;> simp only [Pat.run, reduceCtorEq] at hp
        next c vs =>
        rw [← Pat.run, run_binds] at hp
        split at hp
        · next hc =>
          split at hp
          · next hvs =>
            simp only [Option.some.injEq] at hp
            subst hp hc
            obtain ⟨ws, hw, h⟩ := (hrun vs hvs).mp h
            exact ⟨k, ts, vs, ws, .head _, rfl, hw, h⟩
          · simp at hp
        · simp at hp
      | miss hp h =>
        obtain ⟨k, ts, vs, ws, hk, h⟩ := ih.mp h
        exact ⟨k, ts, vs, ws, .tail _ hk, h⟩
    · rintro ⟨k', ts', vs, ws, hk, rfl, hw', h⟩
      by_cases hc : Ctor.data d k' ts'.length = .data d k ts.length
      · have hkk : k' = k := by simp_all
        subst hkk
        obtain rfl := hone k' ts' ts hk (.head _)
        have hvs := h.length.1.trans (Ty.insts_length _ _ _)
        exact .hit (by rw [run_binds, ite_eq_left rfl, ite_eq_left hvs])
          ((hrun vs hvs).mpr ⟨ws, hw', h⟩)
      · refine .miss (by rw [run_binds, ite_eq_right hc])
          (ih.mpr ⟨k', ts', vs, ws, ?_, rfl, hw', h⟩)
        rcases List.mem_cons.mp hk with h | h
        · simp only [Prod.mk.injEq] at h
          exact absurd (by rw [h.1, h.2]) hc
        · exact h

/-- **The term is true just of values that agree.** -/
theorem equalTerm_run (hS : S.Distinct) : (fuel : Nat) → (b : Nat) →
    Decides S a (fun t x y => equalTerm S fuel t (.var x) (.var y) b) b
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [equalTerm] at h
  | fuel + 1, b, t, e, env, v, w, x, y, h, hx, hy, hv, hw => by
    have heq := equalTerm_run hS fuel
    cases t with
    | int =>
      simp only [equalTerm, Option.some.injEq] at h
      subst h
      constructor
      · intro h
        generalize hb : Val.bool true = r at h
        cases h with | cmp h₁ h₂ =>
        obtain rfl := h₁.det (.var hv)
        obtain rfl := h₂.det (.var hw)
        simp only [Cmp.eval, Val.bool.injEq, Bool.true_eq, decide_eq_true_eq] at hb
        exact hb ▸ .int
      · intro h
        cases h with | @int n =>
        simpa [Cmp.eval] using
          RunWith.cmp (ρ := .program) (P := S) (a := a) (op := .eq) (.var hv) (.var hw)
    | bool =>
      simp only [equalTerm, Option.some.injEq] at h
      subst h
      constructor
      · intro h
        generalize hb : Val.bool true = r at h
        cases h with | boolEq h₁ h₂ =>
        obtain rfl := h₁.det (.var hv)
        obtain rfl := h₂.det (.var hw)
        simp only [Val.bool.injEq, Bool.true_eq, beq_true, beq_iff_eq] at hb
        exact hb ▸ .bool
      · intro h
        cases h with | @bool b =>
        simpa using RunWith.boolEq (ρ := .program) (P := S) (a := a) (e := true) (.var hv) (.var hw)
    | unit =>
      simp only [equalTerm, Option.some.injEq] at h
      subst h
      exact ⟨fun _ => .unit, fun _ => .bool⟩
    | tuple ts =>
      simp only [equalTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨p, t⟩, harm, rfl⟩ := h
      obtain ⟨rfl, hrun⟩ := equalArm_run heq harm hy hw
      constructor
      · intro h
        cases h with | case hu h =>
        obtain rfl := (RunWith.var hv).det hu
        cases h with
        | hit hp h =>
          cases v <;> simp only [Pat.run, reduceCtorEq] at hp
          next c vs =>
          rw [← Pat.run, run_binds] at hp
          split at hp
          · next hc =>
            split at hp
            · next hvs =>
              simp only [Option.some.injEq] at hp
              subst hp hc
              obtain ⟨ws, rfl, h⟩ := (hrun vs hvs).mp h
              exact .tuple h
            · simp at hp
          · simp at hp
        | miss hp h => cases h
      · intro h
        cases h with | tuple h =>
        have hvs := h.length.1
        exact .case (.var hv) (.hit (by rw [run_binds, ite_eq_left rfl, ite_eq_left hvs])
          ((hrun _ hvs).mpr ⟨_, rfl, h⟩))
    | data d args =>
      simp only [equalTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨decl, hdecl, arms, harms, rfl⟩ := h
      have harms := equalArms_run (v := v) heq hy hw decl.ctors (hS d decl hdecl) harms
      constructor
      · intro h
        cases h with | case hu h =>
        obtain rfl := hu.det (.var hv)
        obtain ⟨k, ts, vs, ws, hk, rfl, rfl, h⟩ := harms.mp h
        exact .data hdecl hk h
      · intro h
        cases h with | data hdecl' hk h =>
        rw [hdecl, Option.some.injEq] at hdecl'
        subst hdecl'
        exact .case (.var hv) (harms.mpr ⟨_, _, _, _, hk, rfl, rfl, h⟩)
    | _ => simp [equalTerm] at h

end Flick.Contract
