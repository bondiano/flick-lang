import Formal.Contract.Term

/-!
# Equality of terms and types, decided

`Term.beq` and `Ty.beq` answer `true` for equal ones only. That is all the comparison of two
revisions needs of them.
-/

namespace Flick.Contract

mutual
def Ty.beq : Ty → Ty → Bool
  | .int, .int | .bool, .bool | .unit, .unit | .refused, .refused => true
  | .rigid a, .rigid b => a == b
  | .tuple ts, .tuple us => Ty.beqs ts us
  | .data d ts, .data e us => d == e && Ty.beqs ts us
  | .fn a b, .fn c d => a.beq c && b.beq d
  | _, _ => false
def Ty.beqs : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => t.beq u && Ty.beqs ts us
  | _, _ => false
end

mutual
theorem Ty.beq_sound : (t : Ty) → {u : Ty} → t.beq u = true → t = u
  | .int, u, h | .bool, u, h | .unit, u, h | .refused, u, h | .rigid _, u, h => by
    cases u <;> simp_all [Ty.beq]
  | .tuple ts, u, h => by
    cases u <;> simp only [Ty.beq, Bool.false_eq_true] at h
    rw [Ty.beqs_sound ts h]
  | .data _ ts, u, h => by
    cases u <;> simp only [Ty.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Ty.beqs_sound ts h.2]
  | .fn a b, u, h => by
    cases u <;> simp only [Ty.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [a.beq_sound h.1, b.beq_sound h.2]
theorem Ty.beqs_sound : (ts : List Ty) → {us : List Ty} → Ty.beqs ts us = true → ts = us
  | [], us, h => by cases us <;> simp_all [Ty.beqs]
  | t :: ts, us, h => by
    cases us <;> simp only [Ty.beqs, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [t.beq_sound h.1, Ty.beqs_sound ts h.2]
end

mutual
def Pat.beq : Pat → Pat → Bool
  | .wild, .wild | .unit, .unit => true
  | .bind x, .bind y => x == y
  | .int m, .int n => m == n
  | .bool b, .bool c => b == c
  | .con c ps, .con d qs => c == d && Pat.beqs ps qs
  | _, _ => false
def Pat.beqs : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.beq q && Pat.beqs ps qs
  | _, _ => false
end

mutual
theorem Pat.beq_sound : (p : Pat) → {q : Pat} → p.beq q = true → p = q
  | .wild, q, h | .unit, q, h | .bind _, q, h | .int _, q, h | .bool _, q, h => by
    cases q <;> simp_all [Pat.beq]
  | .con _ ps, q, h => by
    cases q <;> simp only [Pat.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Pat.beqs_sound ps h.2]
theorem Pat.beqs_sound : (ps : List Pat) → {qs : List Pat} → Pat.beqs ps qs = true → ps = qs
  | [], qs, h => by cases qs <;> simp_all [Pat.beqs]
  | p :: ps, qs, h => by
    cases qs <;> simp only [Pat.beqs, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [p.beq_sound h.1, Pat.beqs_sound ps h.2]
end

mutual
def Term.beq : Term → Term → Bool
  | .var x, .var y => x == y
  | .int m, .int n => m == n
  | .bool b, .bool c => b == c
  | .unit, .unit => true
  | .con c, .con d => c == d
  | .ref d, .ref e => d == e
  | .neg a, .neg b | .not a, .not b => a.beq b
  | .add a b, .add c d | .sub a b, .sub c d | .and a b, .and c d | .or a b, .or c d =>
    a.beq c && b.beq d
  | .cmp o a b, .cmp p c d => o == p && a.beq c && b.beq d
  | .boolEq e a b, .boolEq f c d | .tagEq e a b, .tagEq f c d => e == f && a.beq c && b.beq d
  | .ite a b c, .ite d e f => a.beq d && b.beq e && c.beq f
  | .lam x a, .lam y b => x == y && a.beq b
  | .app a b e, .app c d f => e == f && a.beq c && b.beq d
  | .bind x a b, .bind y c d => x == y && a.beq c && b.beq d
  | .case s arms, .case t arms' => s.beq t && Term.beqArms arms arms'
  | _, _ => false
def Term.beqArms : List (Pat × Term) → List (Pat × Term) → Bool
  | [], [] => true
  | (p, t) :: rest, (q, u) :: rest' => p.beq q && t.beq u && Term.beqArms rest rest'
  | _, _ => false
end

mutual
theorem Term.beq_sound : (t : Term) → {u : Term} → t.beq u = true → t = u
  | .var _, u, h | .int _, u, h | .bool _, u, h | .unit, u, h | .con _, u, h | .ref _, u, h => by
    cases u <;> simp_all [Term.beq]
  | .neg a, u, h | .not a, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true] at h
    rw [a.beq_sound h]
  | .add a b, u, h | .sub a b, u, h | .and a b, u, h | .or a b, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [a.beq_sound h.1, b.beq_sound h.2]
  | .cmp _ a b, u, h | .boolEq _ a b, u, h | .tagEq _ a b, u, h | .app a b _, u, h
  | .bind _ a b, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, a.beq_sound h.1.2, b.beq_sound h.2]
  | .ite a b c, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [a.beq_sound h.1.1, b.beq_sound h.1.2, c.beq_sound h.2]
  | .lam _ a, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, a.beq_sound h.2]
  | .case s arms, u, h => by
    cases u <;> simp only [Term.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [s.beq_sound h.1, Term.beqArms_sound arms h.2]
theorem Term.beqArms_sound : (arms : List (Pat × Term)) → {arms' : List (Pat × Term)} →
    Term.beqArms arms arms' = true → arms = arms'
  | [], arms', h => by cases arms' <;> simp_all [Term.beqArms]
  | (p, t) :: rest, arms', h => by
    rcases arms' with _ | ⟨⟨q, u⟩, rest'⟩ <;>
      simp only [Term.beqArms, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [p.beq_sound h.1.1, t.beq_sound h.1.2, Term.beqArms_sound rest h.2]
end

/-- Lists whose members are equal pair by pair. -/
def beqAll {α : Type} (beq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqAll beq as bs
  | _, _ => false

theorem beqAll_sound {α : Type} {beq : α → α → Bool} (h : ∀ a b, beq a b = true → a = b) :
    (as : List α) → {bs : List α} → beqAll beq as bs = true → as = bs
  | [], bs, he => by cases bs <;> simp_all [beqAll]
  | a :: as, bs, he => by
    cases bs <;> simp only [beqAll, Bool.false_eq_true, Bool.and_eq_true] at he
    rw [h _ _ he.1, beqAll_sound h as he.2]

end Flick.Contract
