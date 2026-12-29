import Formal.Revision.Within

/-!
# The obligations of a pair of functions

`docs/formal/revision-comparison.md` §3: `P` is the old program and `g` a function in it, `Q` the
new one and `g'` the function of the same name. Each program is its own, and neither gives the
other a fact.

A clause is read in an arithmetic `a` that every statement here leaves open: over the integers,
or with a value only where each result is an `Int`. Nothing here depends on the choice. With no
clauses there is nothing to choose (`allows_free`).
-/

namespace Flick.Contract

/-- What the parameters hold at the arguments. -/
def Spec.env (g : Spec) (vals : List Val) : ValEnv := bindAll (g.params.map (·.1)) vals []

theorem Spec.env_names {g : Spec} {vals : List Val} (h : vals.length = g.params.length) :
    (g.env vals).map (·.1) = (g.params.map (·.1)).reverse := by
  simp [Spec.env, bindAll, List.map_reverse, List.map_fst_zip, h]

theorem Spec.env_values {g : Spec} {vals : List Val} (h : vals.length = g.params.length) :
    (g.env vals).map (·.2) = vals.reverse := by
  simp [Spec.env, bindAll, List.map_reverse, List.map_snd_zip, h]

theorem HasTys.length : {vs : List Val} → {ts : List Ty} → HasTys P vs ts → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [HasTys] at h; simp [HasTys.length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [HasTys] at h

/-- The contract allows the arguments: they have the parameters' types, and each `require` is
true of them. -/
def Allows (a : Arith) (P : Program) (g : Spec) (vals : List Val) : Prop :=
  HasTys P vals (g.params.map (·.2)) ∧ ∀ r ∈ g.requires, Run P (.term a (g.env vals) r) (.bool true)

/-- Each `ensure` is true of the result `v`. -/
def Promises (a : Arith) (P : Program) (g : Spec) (vals : List Val) (v : Val) : Prop :=
  ∀ e ∈ g.ensures, ∃ f, Run P (.term a (g.env vals) e) f ∧ Run P (.apply f v) (.bool true)

/-- `v` is the value of the body, computed as the program does. -/
def Yields (P : Program) (g : Fn) (vals : List Val) (v : Val) : Prop :=
  Run P (.term .wraps (g.env vals) g.body) v

/-- **own**: at all arguments its contract allows, the function has a value of the result's type,
and it keeps its promises. The checker also shows that each result on the way is an `Int`; that
is not said here, since the value is the program's in either case (`Examples.hidden_range`). -/
def Own (a : Arith) (P : Program) (g : Fn) : Prop :=
  ∀ vals, Allows a P g.toSpec vals →
    ∃ v, Yields P g vals v ∧ HasTy P v g.result ∧ Promises a P g.toSpec vals v

/-- The rest of **own**: some arguments are allowed. Without them the other obligations hold and
say nothing. -/
def Inhabited (a : Arith) (P : Program) (g : Spec) : Prop := ∃ vals, Allows a P g vals

/-- **domain**: what was allowed still is. -/
def Domain (a : Arith) (P Q : Program) (g g' : Spec) : Prop :=
  ∀ vals, Allows a P g vals → Allows a Q g' vals

/-- **guarantee**: of every value of the result's type, not only of one that a body returns, the
new contract promises all that the old one did. -/
def Guarantee (a : Arith) (P Q : Program) (g g' : Spec) : Prop :=
  ∀ vals v, Allows a P g vals → HasTy P v g.result → Promises a Q g' vals v → Promises a P g vals v

/-- **body**: where the old contract allows the arguments, the value of the old body is that of
the new one. -/
def SameBody (a : Arith) (P Q : Program) (g g' : Fn) : Prop :=
  ∀ vals v, Allows a P g.toSpec vals → Yields P g vals v → Yields Q g' vals v

variable {a : Arith} {P Q : Program} {g g' : Fn}

/-- Of one function and clauses over the integers this is what `flick prove` shows. -/
theorem own_exact : Own .exact P g ↔ Meets P g :=
  ⟨fun h vals ht hr => h vals ⟨ht, hr⟩, fun h vals hv => h vals hv.1 hv.2⟩

/-- **own**, **domain** and **body** together: at all arguments the old contract allows, both
bodies have one and the same value, and it keeps the promises of both contracts. The old promise
is kept by equality, so **guarantee** is not needed for it. -/
theorem preserved (hold : Own a P g) (hnew : Own a Q g') (hdomain : Domain a P Q g.toSpec g'.toSpec)
    (hbody : SameBody a P Q g g') {vals : List Val} (h : Allows a P g.toSpec vals) :
    ∃ v, Yields P g vals v ∧ Yields Q g' vals v ∧ HasTy P v g.result ∧
      Promises a P g.toSpec vals v ∧ Promises a Q g'.toSpec vals v := by
  obtain ⟨v, hv, hty, hp⟩ := hold vals h
  obtain ⟨w, hw, -, hq⟩ := hnew vals (hdomain vals h)
  obtain rfl := (hbody vals v h hv).det hw
  exact ⟨v, hv, hw, hty, hp, hq⟩

/-- **domain** and **guarantee** without **body**: whatever the new body returns, it keeps the old
promise. So a caller that was proved from the old contract stays right. -/
theorem still_promised (hnew : Own a Q g') (hdomain : Domain a P Q g.toSpec g'.toSpec)
    (hguarantee : Guarantee a P Q g.toSpec g'.toSpec)
    (hresult : ∀ v, HasTy Q v g'.result → HasTy P v g.result) {vals : List Val}
    (h : Allows a P g.toSpec vals) :
    ∃ v, Yields Q g' vals v ∧ HasTy P v g.result ∧ Promises a P g.toSpec vals v := by
  obtain ⟨v, hv, hty, hq⟩ := hnew vals (hdomain vals h)
  exact ⟨v, hv, hresult v hty, hguarantee vals v h (hresult v hty) hq⟩

/-! ## No contract -/

/-- Without `require` clauses the types alone say what is allowed. -/
theorem allows_free {g : Spec} (h : g.requires = []) {vals : List Val} :
    Allows a P g vals ↔ HasTys P vals (g.params.map (·.2)) := by simp [Allows, h]

theorem promises_free {g : Spec} (h : g.ensures = []) {vals : List Val} {v : Val} :
    Promises a P g vals v := by simp [Promises, h]

/-- **Two functions without `require` clauses**: `own` of each and `body` are all there is to show, and
the same value at all arguments of the parameters' types is what they say. -/
theorem preserved_free (hreq : g.requires = []) (hreq' : g'.requires = [])
    (htys : ∀ vals, HasTys P vals (g.params.map (·.2)) → HasTys Q vals (g'.params.map (·.2)))
    (hold : Meets P g) (hnew : Meets Q g')
    (hbody : ∀ vals v, HasTys P vals (g.params.map (·.2)) → Yields P g vals v → Yields Q g' vals v)
    {vals : List Val} (h : HasTys P vals (g.params.map (·.2))) :
    ∃ v, Yields P g vals v ∧ Yields Q g' vals v ∧ HasTy P v g.result := by
  obtain ⟨v, hv, hv', hty, -⟩ := preserved (own_exact.mpr hold) (own_exact.mpr hnew)
    (fun _ h => (allows_free hreq').mpr (htys _ ((allows_free hreq).mp h)))
    (fun vals v h => hbody vals v ((allows_free hreq).mp h)) ((allows_free hreq).mpr h)
  exact ⟨v, hv, hv', hty⟩

end Flick.Contract
