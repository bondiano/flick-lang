import Formal.Revision.Matches

/-!
# A run, carried to other code

One statement about two bodies has no room for the definitions of two programs. So each body is
closed: every name has its code put in place, and a data type of one revision alone gets a name
of its own (`closed.rs`). `Closes` relates a term to a closed one, and `Image` a value to what it
is on the other side. `Formal/Revision/Carry.lean` shows that a run is carried over.

The same relation carries a run to other arguments. The checker looks into no value of a type
parameter and into no function that is an argument. A stand-in (`Val.standIn`) is a value that
nothing can look into, and a run on one is carried to a run on whatever it stands for.
-/

namespace Flick.Contract

/-- What a run is carried over to. -/
structure Change where
  /-- The names of the constructors there. -/
  ctor : Ctor → Ctor
  /-- What was computed in the first arithmetic is computed in the second. -/
  arith : Arith → Arith → Prop
  /-- What stands there for the stand-in of a value. -/
  stand : Val → Val
  /-- The names of definitions stay; else each has its code put in place. -/
  keep : Bool

/-- A function that has no value at any argument, whatever computes it. It carries `v`. -/
abbrev Val.standIn (v : Val) : Val := .clo .exact [(0, v)] 1 (.var 2)

mutual
/-- The pattern with other names for the constructors. -/
def Pat.ren (κ : Ctor → Ctor) : Pat → Pat
  | .con c ps => .con (κ c) (Pat.rens κ ps)
  | p => p
def Pat.rens (κ : Ctor → Ctor) : List Pat → List Pat
  | [] => []
  | p :: ps => p.ren κ :: Pat.rens κ ps
end

mutual
/-- The names that a term looks up, bound in it or not. -/
def Term.vars : Term → List Name
  | .var x => [x]
  | .int _ | .bool _ | .unit | .con _ | .ref _ => []
  | .neg a | .not a | .lam _ a => a.vars
  | .add a b | .sub a b | .cmp _ a b | .boolEq _ a b | .tagEq _ a b | .and a b | .or a b
  | .app a b _ | .bind _ a b => a.vars ++ b.vars
  | .ite c t e => c.vars ++ (t.vars ++ e.vars)
  | .case s arms => s.vars ++ Term.varsArms arms
def Term.varsArms : List (Pat × Term) → List Name
  | [] => []
  | (_, t) :: rest => t.vars ++ Term.varsArms rest
end

variable (P : Program) (C : Change)

mutual
/-- The second term is the first one closed. -/
inductive Closes : Term → Term → Prop
  | var : Closes (.var x) (.var x)
  | int : Closes (.int n) (.int n)
  | bool : Closes (.bool b) (.bool b)
  | unit : Closes .unit .unit
  | con : Closes (.con c) (.con (C.ctor c))
  | add : Closes s s' → Closes t t' → Closes (.add s t) (.add s' t')
  | sub : Closes s s' → Closes t t' → Closes (.sub s t) (.sub s' t')
  | neg : Closes s s' → Closes (.neg s) (.neg s')
  | cmp {op : Cmp} : Closes s s' → Closes t t' → Closes (.cmp op s t) (.cmp op s' t')
  | boolEq : Closes s s' → Closes t t' → Closes (.boolEq e s t) (.boolEq e s' t')
  | tagEq : Closes s s' → Closes t t' → Closes (.tagEq e s t) (.tagEq e s' t')
  | and : Closes s s' → Closes t t' → Closes (.and s t) (.and s' t')
  | or : Closes s s' → Closes t t' → Closes (.or s t) (.or s' t')
  | not : Closes s s' → Closes (.not s) (.not s')
  | ite : Closes c c' → Closes s s' → Closes t t' → Closes (.ite c s t) (.ite c' s' t')
  | lam : Closes t t' → Closes (.lam x t) (.lam x t')
  | app {first : Bool} : Closes s s' → Closes t t' → Closes (.app s t first) (.app s' t' first)
  | case {cases cases' : List (Pat × Term)} : Closes s s' → ClosesArms cases cases' →
      Closes (.case s cases) (.case s' cases')
  | bind : Closes s s' → Closes t t' → Closes (.bind x s t) (.bind x s' t')
  | keep : C.keep = true → Closes (.ref d) (.ref d)
  | unfold : C.keep = false → P.code? d = some t → Closes t u → Closes (.ref d) u
inductive ClosesArms : List (Pat × Term) → List (Pat × Term) → Prop
  | nil : ClosesArms [] []
  | cons {rest rest' : List (Pat × Term)} : Closes t t' → ClosesArms rest rest' →
      ClosesArms ((p, t) :: rest) ((p.ren C.ctor, t') :: rest')
end

mutual
/-- The second value is the first one on the other side. `code` is the arithmetic of a function
with a contract. -/
inductive Image (code : Arith) : Val → Val → Prop
  | int : Image code (.int n) (.int n)
  | bool : Image code (.bool b) (.bool b)
  | unit : Image code .unit .unit
  | con {vs ws : List Val} : Images code vs ws → Image code (.con c vs) (.con (C.ctor c) ws)
  | stand : Image code v.standIn (C.stand v)
  | clo {env env' : ValEnv} (f : Name → Val) : C.arith a b → Closes P C t u →
      (∀ x ∈ t.vars, ∀ v, env.lookup x = some v → env'.lookup x = some (f x)) →
      (∀ x ∈ t.vars, ∀ v, env.lookup x = some v → Image code v (f x)) →
      Image code (.clo a env x t) (.clo b env' x u)
  | fn {vs ws : List Val} : C.keep = true → Images code vs ws → Image code (.fn g vs) (.fn g ws)
  /-- A function with a contract is the lambda of its code. -/
  | code {vs : List Val} {env env' : ValEnv} (f : Name → Val) : C.keep = false → C.arith code b →
      (Val.fn h vs).view P = some (.wraps, env, x, t) → Closes P C t u →
      (∀ x ∈ t.vars, ∀ v, env.lookup x = some v → env'.lookup x = some (f x)) →
      (∀ x ∈ t.vars, ∀ v, env.lookup x = some v → Image code v (f x)) →
      Image code (.fn h vs) (.clo b env' x u)
inductive Images (code : Arith) : List Val → List Val → Prop
  | nil : Images code [] []
  | cons {vs ws : List Val} : Image code v w → Images code vs ws →
      Images code (v :: vs) (w :: ws)
end

/-- What one of the names `xs` holds on the one side, its image holds on the other. -/
def EnvImage (code : Arith) (xs : List Name) (env env' : ValEnv) : Prop :=
  ∀ x ∈ xs, ∀ v, env.lookup x = some v → ∃ w, env'.lookup x = some w ∧ Image P C code v w

inductive JobImage (code : Arith) : Job → Job → Prop
  | term {env env' : ValEnv} : C.arith a b → EnvImage P C code t.vars env env' → Closes P C t u →
      JobImage code (.term a env t) (.term b env' u)
  | apply : Image P C code f g → Image P C code v w → JobImage code (.apply f v) (.apply g w)
  | arms {env env' : ValEnv} {cases cases' : List (Pat × Term)} :
      C.arith a b → EnvImage P C code (Term.varsArms cases) env env' → Image P C code v w →
      ClosesArms P C cases cases' → JobImage code (.arms a env v cases) (.arms b env' w cases')

variable {P C} {code : Arith} {xs : List Name}

/-! ## Names -/

namespace EnvImage

theorem nil {env : ValEnv} : EnvImage P C code xs [] env := fun _ _ _ h => by simp at h

theorem mono {ys : List Name} {env env' : ValEnv} (h : EnvImage P C code ys env env')
    (hs : ∀ x ∈ xs, x ∈ ys) : EnvImage P C code xs env env' := fun x hx => h x (hs x hx)

theorem left {ys : List Name} {env env' : ValEnv} (h : EnvImage P C code (xs ++ ys) env env') :
    EnvImage P C code xs env env' := h.mono fun _ => List.mem_append_left _

theorem right {ys : List Name} {env env' : ValEnv} (h : EnvImage P C code (xs ++ ys) env env') :
    EnvImage P C code ys env env' := h.mono fun _ => List.mem_append_right _

/-- The image of every name at once. -/
theorem choose {env env' : ValEnv} (h : EnvImage P C code xs env env') : ∃ f : Name → Val,
    (∀ x ∈ xs, ∀ v, env.lookup x = some v → env'.lookup x = some (f x)) ∧
      ∀ x ∈ xs, ∀ v, env.lookup x = some v → Image P C code v (f x) := by
  refine ⟨fun x => (env'.lookup x).getD .unit, fun x hx v hv => ?_, fun x hx v hv => ?_⟩ <;>
    obtain ⟨w, hw, hi⟩ := h x hx v hv
  · simp [hw]
  · simpa [hw] using hi

theorem of {env env' : ValEnv} {f : Name → Val}
    (h : ∀ x ∈ xs, ∀ v, env.lookup x = some v → env'.lookup x = some (f x))
    (h' : ∀ x ∈ xs, ∀ v, env.lookup x = some v → Image P C code v (f x)) :
    EnvImage P C code xs env env' :=
  fun x hx v hv => ⟨f x, h x hx v hv, h' x hx v hv⟩

theorem cons {env env' : ValEnv} {x : Name} {v w : Val} (hv : Image P C code v w)
    (h : EnvImage P C code xs env env') :
    EnvImage P C code xs ((x, v) :: env) ((x, w) :: env') := by
  intro y hy u hu
  simp only [List.lookup_cons] at hu ⊢
  split at hu
  · cases hu; exact ⟨w, rfl, hv⟩
  · exact h y hy u hu

theorem append {env env' : ValEnv} (h : EnvImage P C code xs env env') : {bs cs : ValEnv} →
    bs.map (·.1) = cs.map (·.1) → Images P C code (bs.map (·.2)) (cs.map (·.2)) →
    EnvImage P C code xs (bs ++ env) (cs ++ env')
  | [], [], _, _ => h
  | (x, v) :: bs, (y, w) :: cs, hn, .cons hv hs => by
    simp only [List.map_cons, List.cons.injEq] at hn
    obtain ⟨rfl, hn⟩ := hn
    exact cons hv (h.append hn hs)
  | [], _ :: _, hn, _ | _ :: _, [], hn, _ => by simp at hn

end EnvImage

namespace Images

theorem length {vs ws : List Val} : Images P C code vs ws → vs.length = ws.length
  | .nil => rfl
  | .cons _ h => by simp [h.length]

theorem append {us vs us' vs' : List Val} : Images P C code us us' → Images P C code vs vs' →
    Images P C code (us ++ vs) (us' ++ vs')
  | .nil, h' => h'
  | .cons h hs, h' => .cons h (hs.append h')

theorem snoc {vs ws : List Val} {v w : Val} (h : Images P C code vs ws)
    (h' : Image P C code v w) : Images P C code (vs ++ [v]) (ws ++ [w]) := h.append (.cons h' .nil)

theorem reverse {vs ws : List Val} : Images P C code vs ws →
    Images P C code vs.reverse ws.reverse
  | .nil => .nil
  | .cons h hs => by simpa using hs.reverse.snoc h

end Images

theorem map_zip {α : Type} : (xs : List Name) → (vs : List α) →
    (xs.zip vs).map (·.1) = xs.take vs.length ∧ (xs.zip vs).map (·.2) = vs.take xs.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, v :: vs => by simp [map_zip xs vs]

theorem Images.take {vs ws : List Val} : (n : Nat) → Images P C code vs ws →
    Images P C code (vs.take n) (ws.take n)
  | 0, _ => by simpa using .nil
  | _ + 1, .nil => .nil
  | n + 1, .cons h hs => .cons h (hs.take n)

/-- The parameters at arguments and at their images. -/
theorem EnvImage.bindAll {env env' : ValEnv} {vs ws : List Val} (ys : List Name)
    (h : Images P C code vs ws) (henv : EnvImage P C code xs env env') :
    EnvImage P C code xs (bindAll ys vs env) (bindAll ys ws env') := by
  refine henv.append ?_ ?_
  · simp only [List.map_reverse, (map_zip ys vs).1, (map_zip ys ws).1, h.length]
  · simp only [List.map_reverse, (map_zip ys vs).2, (map_zip ys ws).2]
    exact (h.take _).reverse

/-! ## Patterns -/

/-- What a pattern makes of a value, and the same pattern of its image. -/
inductive Taken (P : Program) (C : Change) (code : Arith) :
    Option (Option ValEnv) → Option (Option ValEnv) → Prop
  | stuck : Taken P C code none o
  | miss : Taken P C code (some none) (some none)
  | hit {bs cs : ValEnv} : bs.map (·.1) = cs.map (·.1) →
      Images P C code (bs.map (·.2)) (cs.map (·.2)) →
      Taken P C code (some (some bs)) (some (some cs))

mutual
theorem Pat.run_image (hκ : ∀ c d, C.ctor c = C.ctor d → c = d) : (p : Pat) → {v w : Val} →
    Image P C code v w → Taken P C code (p.run v) ((p.ren C.ctor).run w)
  | .wild, v, w, _ => by simpa [Pat.run, Pat.ren] using .hit rfl .nil
  | .bind x, v, w, h => by simpa [Pat.run, Pat.ren] using .hit rfl (.cons h .nil)
  | .int k, _, _, h => by
    cases h with
    | int =>
      simp only [Pat.run, Pat.ren]
      split
      · exact .hit rfl .nil
      · exact .miss
    | _ => exact .stuck
  | .bool k, _, _, h => by
    cases h with
    | bool =>
      simp only [Pat.run, Pat.ren]
      split
      · exact .hit rfl .nil
      · exact .miss
    | _ => exact .stuck
  | .unit, _, _, h => by
    cases h with
    | unit => exact .hit rfl .nil
    | _ => exact .stuck
  | .con c ps, _, _, h => by
    cases h with
    | @con d vs ws hs =>
      simp only [Pat.run, Pat.ren]
      by_cases hc : d = c
      · simp only [hc, ite_true]; exact Pat.runs_image hκ ps hs
      · rw [ite_eq_right hc, ite_eq_right fun h => hc (hκ d c h)]; exact .miss
    | _ => exact .stuck
theorem Pat.runs_image (hκ : ∀ c d, C.ctor c = C.ctor d → c = d) : (ps : List Pat) →
    {vs ws : List Val} → Images P C code vs ws →
    Taken P C code (Pat.runs ps vs) (Pat.runs (Pat.rens C.ctor ps) ws)
  | [], _, _, .nil => .hit rfl .nil
  | [], _, _, .cons .. | _ :: _, _, _, .nil => .stuck
  | p :: ps, v :: vs, w :: ws, .cons hv hvs => by
    simp only [Pat.runs, Pat.rens]
    generalize p.run v = o, (p.ren C.ctor).run w = o', Pat.run_image hκ p hv = hhd
    generalize Pat.runs ps vs = os, Pat.runs (Pat.rens C.ctor ps) ws = os',
      Pat.runs_image hκ ps hvs = htl
    cases hhd with
    | stuck => exact .stuck
    | miss => exact .miss
    | hit hn hs =>
      cases htl with
      | stuck => exact .stuck
      | miss => exact .miss
      | hit hn' hs' => exact .hit (by simp [hn, hn']) (by simpa using hs.append hs')
end

theorem Pat.hit_image (hκ : ∀ c d, C.ctor c = C.ctor d → c = d) {p : Pat} {v w : Val}
    {bs : ValEnv} (hp : p.run v = some (some bs)) (h : Image P C code v w) :
    ∃ cs, (p.ren C.ctor).run w = some (some cs) ∧ bs.map (·.1) = cs.map (·.1) ∧
      Images P C code (bs.map (·.2)) (cs.map (·.2)) := by
  have ht := Pat.run_image hκ p h
  rw [hp] at ht
  generalize (p.ren C.ctor).run w = o at ht
  cases ht with | hit hn hs => exact ⟨_, rfl, hn, hs⟩

theorem Pat.miss_image (hκ : ∀ c d, C.ctor c = C.ctor d → c = d) {p : Pat} {v w : Val}
    (hp : p.run v = some none) (h : Image P C code v w) : (p.ren C.ctor).run w = some none := by
  have ht := Pat.run_image hκ p h
  rw [hp] at ht
  generalize (p.ren C.ctor).run w = o at ht
  cases ht; rfl

/-! ## The same code -/

mutual
theorem Pat.ren_id : (p : Pat) → p.ren id = p
  | .wild | .bind _ | .int _ | .bool _ | .unit => rfl
  | .con c ps => by simp only [Pat.ren, Pat.rens_id ps, id]
theorem Pat.rens_id : (ps : List Pat) → Pat.rens id ps = ps
  | [] => rfl
  | p :: ps => by simp only [Pat.rens, p.ren_id, Pat.rens_id ps]
end

mutual
/-- Where names stay, a term is closed as it is. -/
theorem Closes.refl (hk : C.keep = true) (hκ : C.ctor = id) : (t : Term) → Closes P C t t
  | .var _ => .var
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit
  | .con c => by simpa [hκ] using Closes.con (P := P) (C := C) (c := c)
  | .add a b => .add (refl hk hκ a) (refl hk hκ b)
  | .sub a b => .sub (refl hk hκ a) (refl hk hκ b)
  | .neg a => .neg (refl hk hκ a)
  | .cmp _ a b => .cmp (refl hk hκ a) (refl hk hκ b)
  | .boolEq _ a b => .boolEq (refl hk hκ a) (refl hk hκ b)
  | .tagEq _ a b => .tagEq (refl hk hκ a) (refl hk hκ b)
  | .and a b => .and (refl hk hκ a) (refl hk hκ b)
  | .or a b => .or (refl hk hκ a) (refl hk hκ b)
  | .not a => .not (refl hk hκ a)
  | .ite a b c => .ite (refl hk hκ a) (refl hk hκ b) (refl hk hκ c)
  | .lam _ a => .lam (refl hk hκ a)
  | .app a b _ => .app (refl hk hκ a) (refl hk hκ b)
  | .case a arms => .case (refl hk hκ a) (reflArms hk hκ arms)
  | .bind _ a b => .bind (refl hk hκ a) (refl hk hκ b)
  | .ref _ => .keep hk
theorem Closes.reflArms (hk : C.keep = true) (hκ : C.ctor = id) :
    (arms : List (Pat × Term)) → ClosesArms P C arms arms
  | [] => .nil
  | (p, t) :: rest => by
    simpa [hκ, Pat.ren_id] using
      ClosesArms.cons (p := p) (Closes.refl hk hκ t) (Closes.reflArms hk hκ rest)
end

mutual
/-- A value is its own image where names stay and each arithmetic does. -/
theorem Image.refl (hk : C.keep = true) (hκ : C.ctor = id) (ha : ∀ a, C.arith a a) :
    (v : Val) → Image P C code v v
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit
  | .con c vs => by simpa [hκ] using Image.con (c := c) (Images.refl hk hκ ha vs)
  | .fn _ vs => .fn hk (Images.refl hk hκ ha vs)
  | .clo a env x t => by
    obtain ⟨f, h, h'⟩ := (EnvImage.refl hk hκ ha t.vars env).choose
    exact .clo f (ha a) (.refl hk hκ t) h h'
theorem Images.refl (hk : C.keep = true) (hκ : C.ctor = id) (ha : ∀ a, C.arith a a) :
    (vs : List Val) → Images P C code vs vs
  | [] => .nil
  | v :: vs => .cons (Image.refl hk hκ ha v) (Images.refl hk hκ ha vs)
theorem EnvImage.refl (hk : C.keep = true) (hκ : C.ctor = id) (ha : ∀ a, C.arith a a)
    (ys : List Name) : (env : List (Name × Val)) → EnvImage P C code ys env env
  | [] => .nil
  | (_, v) :: env => .cons (Image.refl hk hκ ha v) (EnvImage.refl hk hκ ha ys env)
end

end Flick.Contract
