/-!
# Bags over three letters

The control of `cubical/src/Flick/Bags.agda`. Lists stand for bags, and two
lists are one bag when they have the same letters. Lean has such a quotient
too, so here are three ways to a law: with a relation alone, in the quotient,
and along an equality of the quotient with the counts that is no equality.
-/

namespace Flick.Representation.Bags

inductive Letter where
  | a | b | c
  deriving DecidableEq

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

namespace Counts

def add : Letter → Counts → Counts
  | .a, v => { v with a := v.a + 1 }
  | .b, v => { v with b := v.b + 1 }
  | .c, v => { v with c := v.c + 1 }

def plus (v w : Counts) : Counts := ⟨v.a + w.a, v.b + w.b, v.c + w.c⟩

def of : Letter → Counts → Nat
  | .a, v => v.a
  | .b, v => v.b
  | .c, v => v.c

theorem plus_comm (v w : Counts) : plus v w = plus w v := by
  simp [plus, Nat.add_comm]

theorem add_plus (x : Letter) (v w : Counts) : add x (plus v w) = plus (add x v) w := by
  cases x <;> simp [add, plus, Nat.add_right_comm]

theorem of_plus (x : Letter) (v w : Counts) : of x (plus v w) = of x v + of x w := by
  cases x <;> rfl

end Counts

def tally : List Letter → Counts
  | [] => ⟨0, 0, 0⟩
  | x :: xs => (tally xs).add x

theorem tally_append (xs ys : List Letter) : tally (xs ++ ys) = (tally xs).plus (tally ys) := by
  induction xs with
  | nil => simp [tally, Counts.plus]
  | cons x xs ih => simp [tally, ih, Counts.add_plus]

/-! ## A relation alone

The laws are of lists, and say that two of them have the same letters. That
operations respect it is a lemma for each. -/

def Same (xs ys : List Letter) : Prop := tally xs = tally ys

variable {xs ys xs' ys' : List Letter}

theorem insert_same (x : Letter) (h : Same xs ys) : Same (x :: xs) (x :: ys) := congrArg (Counts.add x) h

theorem union_same (h : Same xs xs') (k : Same ys ys') :
    Same (xs ++ ys) (xs' ++ ys') := by
  simp only [Same, tally_append] at *; rw [h, k]

theorem count_same (x : Letter) (h : Same xs ys) : (tally xs).of x = (tally ys).of x := congrArg (Counts.of x) h

theorem union_commutes (xs ys : List Letter) : Same (xs ++ ys) (ys ++ xs) := by
  simp only [Same, tally_append]; exact Counts.plus_comm ..

theorem union_is_one_by_one (x : Letter) (xs ys : List Letter) : Same (x :: (xs ++ ys)) ((x :: xs) ++ ys) := rfl

theorem count_adds (x : Letter) (xs ys : List Letter) :
    (tally (xs ++ ys)).of x = (tally xs).of x + (tally ys).of x := by
  rw [tally_append, Counts.of_plus]

/-! ## In the quotient

Here a law is an equality, and may be used to rewrite. -/

instance same : Setoid (List Letter) := ⟨Same, fun _ => rfl, Eq.symm, Eq.trans⟩

def Mixed := Quotient same

def bag : List Letter → Mixed := Quotient.mk same

theorem bag_eq (h : Same xs ys) : bag xs = bag ys := Quotient.sound h

def Mixed.insert (x : Letter) : Mixed → Mixed :=
  Quotient.lift (fun xs => bag (x :: xs)) fun _ _ h => bag_eq (insert_same x h)

def Mixed.union : Mixed → Mixed → Mixed :=
  Quotient.lift₂ (fun xs ys => bag (xs ++ ys)) fun _ _ _ _ h k => bag_eq (union_same h k)

def Mixed.counts : Mixed → Counts := Quotient.lift tally fun _ _ h => h

theorem Mixed.union_commutes (s t : Mixed) : s.union t = t.union s :=
  Quotient.inductionOn₂ s t fun xs ys => bag_eq (Bags.union_commutes xs ys)

theorem Mixed.union_is_one_by_one (x : Letter) (s t : Mixed) : (s.union t).insert x = (s.insert x).union t :=
  Quotient.inductionOn₂ s t fun _ _ => rfl

/-! ## By a map that tells bags apart

`counts` keeps the operations and is one to one, so an equality of counts is one
of bags. This is the transfer without a path. -/

theorem Mixed.counts_injective (h : counts s = counts t) : s = t :=
  Quotient.inductionOn₂ s t (fun _ _ => bag_eq) h

@[simp] theorem Mixed.counts_insert (x : Letter) (s : Mixed) : (s.insert x).counts = s.counts.add x :=
  Quotient.inductionOn s fun _ => rfl

@[simp] theorem Mixed.counts_union (s t : Mixed) : (s.union t).counts = s.counts.plus t.counts :=
  Quotient.inductionOn₂ s t tally_append

theorem Mixed.union_commutes_by_counts (s t : Mixed) : s.union t = t.union s :=
  counts_injective (by simp [Counts.plus_comm])

theorem Mixed.union_is_one_by_one_by_counts (x : Letter) (s t : Mixed) :
    (s.union t).insert x = (s.insert x).union t :=
  counts_injective (by simp [Counts.add_plus])

/-! ## What is no matter of a bag -/

theorem bags_equal : bag [.a, .b, .a] = bag [.b, .a, .a] := bag_eq rfl

theorem no_first : ¬ ∃ f : Mixed → Option Letter, ∀ xs, f (bag xs) = xs.head? := fun ⟨f, h⟩ => by
  have := (h [.a, .b, .a]).symm.trans ((congrArg f bags_equal).trans (h [.b, .a, .a]))
  simp at this

/-- A representation that forgets how many there are. -/
theorem no_count_of_seen :
    ¬ ∃ f : (Letter → Bool) → Nat, ∀ xs, f (fun x => xs.contains x) = (tally xs).of .a := fun ⟨f, h⟩ => by
  have one := h [.a]
  have two := h [.a, .a]
  have alike : (fun x => [Letter.a].contains x) = fun x => [Letter.a, .a].contains x := by
    funext x; cases x <;> rfl
  rw [alike, two] at one
  simp [tally, Counts.of, Counts.add] at one

end Flick.Representation.Bags
