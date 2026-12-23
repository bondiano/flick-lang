import Formal.Refine.Numbers

/-!
# Reads at a proven index (refinements.md §8)

`get_proven i xs` is accepted where the facts of its path prove `i >= 0` and `i < length xs`.
This file adds the one atom that needs, `a < b` of two subjects, to the knowledge of atoms and
numbers, proves the result sound, and concludes that a read whose two bounds are proved finds
an element. A key of a map needs no more than an atom (`proven_member`).
-/

namespace Flick.Refine

variable {α σ V : Type} {w : World α}

namespace Num

variable (N : Num V)

/-- `x < y` of two numbers, each maybe NaN. -/
def less : Option V → Option V → Bool
  | some x, some y => !N.le y x
  | _, _ => false

/-- What `x < y` gives for every `x` of `I` and `y` of `J` (`Interval::before`): decided where
the two intervals are apart. -/
def before (I J : Interval V) : Option Bool :=
  if I.nan || J.nan || N.empty I || N.empty J then none
  else
    match I.hi, J.lo with
    | some (h, _), some (l, _) =>
      if !N.le l h then some true
      else
        match I.lo, J.hi with
        | some (l', _), some (h', _) => if N.le h' l' then some false else none
        | _, _ => none
    | _, _ => none

theorem above_le {l x : V} {o : Bool} (h : N.above (some (l, o)) x = true) : N.le l x = true := by
  cases o with
  | true => simp [above] at h; exact N.flip h
  | false => simpa [above] using h

theorem below_le {u x : V} {o : Bool} (h : N.below (some (u, o)) x = true) : N.le x u = true := by
  cases o with
  | true => simp [below] at h; exact N.flip h
  | false => simpa [below] using h

theorem before_sound {I J : Interval V} {x y : Option V} {b : Bool}
    (hx : N.mem I x = true) (hy : N.mem J y = true) (h : N.before I J = some b) :
    N.less x y = b := by
  unfold before at h
  split at h
  · simp at h
  rename_i hn
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
  obtain ⟨⟨⟨hI, hJ⟩, _⟩, _⟩ := hn
  cases x with
  | none => simp [mem, hI] at hx
  | some x =>
  cases y with
  | none => simp [mem, hJ] at hy
  | some y =>
  simp only [mem, Bool.and_eq_true] at hx hy
  split at h
  · rename_i u ou l ol hu hl
    rw [hu] at hx
    rw [hl] at hy
    have hxu := N.below_le hx.2
    have hly := N.above_le hy.1
    split at h
    · rename_i hlt
      simp at h; subst h
      simp only [Bool.not_eq_true'] at hlt
      simp only [less, Bool.not_eq_true']
      cases hyx : N.le y x with
      | false => rfl
      | true => have := N.trans (N.trans hly hyx) hxu; simp_all
    · split at h
      · rename_i l' ol' u' ou' hl' hu'
        rw [hl'] at hx
        rw [hu'] at hy
        split at h
        · rename_i hle
          simp at h; subst h
          simp only [less, Bool.not_eq_false']
          exact N.trans (N.trans (N.below_le hy.2) hle) (N.above_le hx.1)
        · simp at h
      · simp at h
  · simp at h

end Num

/-- The atoms that compare two subjects, beside those that compare one with a constant. -/
structure Orders (α σ V : Type) extends Numbers α σ V where
  ordOf : α → Option (σ × σ)

/-- `Knowledge` with atoms `a < b`: such an atom gives the result it gave, or what the
intervals of its subjects decide. -/
def ordered [DecidableEq α] [DecidableEq σ] (P : Orders α σ V) :
    Theory α (List (α × Bool) × List (σ × Interval V)) where
  known k a :=
    match (numbers P.toNumbers).known k a with
    | some b => some b
    | none =>
      match P.ordOf a with
      | some (l, r) => P.N.before (P.interval k.2 l) (P.interval k.2 r)
      | none => none
  add := (numbers P.toNumbers).add

/-- **Soundness with order.** Where an atom `a < b` gives the comparison of the values of its
subjects, the checker's knowledge holds, so `sound` applies to it. -/
theorem ordered_sound [DecidableEq α] [DecidableEq σ] (P : Orders α σ V) {val : σ → Option V}
    (hfull : ∀ s, P.N.mem (P.full s) (val s) = true)
    (hcmp : ∀ a s op c, P.cmpOf a = some (s, op, c) → w.atom a = some (P.N.cmp op (val s) c))
    (hord : ∀ a l r, P.ordOf a = some (l, r) → w.atom a = some (P.N.less (val l) (val r))) :
    (ordered P).Sound w (fun k => (∀ a b, (a, b) ∈ k.1 → w.atom a = some b) ∧
      ∀ s I, (s, I) ∈ k.2 → P.N.mem I (val s) = true) where
  known k a b hk h := by
    have hN := numbers_sound (w := w) P.toNumbers hfull hcmp
    simp only [ordered] at h
    cases hn : (numbers P.toNumbers).known k a with
    | some c => rw [hn] at h; simp at h; subst h; exact hN.known k a c hk hn
    | none =>
      rw [hn] at h
      cases ho : P.ordOf a with
      | none => rw [ho] at h; simp at h
      | some t =>
        obtain ⟨l, r⟩ := t
        rw [ho] at h
        rw [hord a l r ho]
        congr 1
        exact P.N.before_sound (P.interval_sound hfull hk.2 l) (P.interval_sound hfull hk.2 r) h
  add := (numbers_sound (w := w) P.toNumbers hfull hcmp).add

/-- **A proven key is found.** A lookup is a function of the key and the map, so where the atom
`has k m` gives `true`, the lookup of that key in that map gives a value. Nothing is said of
another map, such as one with the key removed. -/
theorem proven_member {κ μ β : Type} (find : κ → μ → Option β) (k : κ) (m : μ) {has : α}
    (h : w.atom has = some (find k m).isSome) (p : w.atom has = some true) :
    ∃ x, find k m = some x := by
  rw [h] at p
  exact Option.isSome_iff_exists.mp (by simpa using p)

/-- **A proven read finds an element.** Where the atoms `i >= 0` and `i < length xs` both give
`true`, `xs` has an element at `i`: the branch of `get_proven` without one never runs. -/
theorem proven_read {β : Type} (xs : List β) (i : Int) {from0 within : α}
    (h0 : w.atom from0 = some (intNum.cmp .ge (some i) 0))
    (hn : w.atom within = some (intNum.less (some i) (some (xs.length : Int))))
    (p0 : w.atom from0 = some true) (pn : w.atom within = some true) :
    ∃ x, xs[i.toNat]? = some x := by
  rw [h0] at p0
  rw [hn] at pn
  have h1 : 0 ≤ i := by simpa [Num.cmp, intNum] using p0
  have h2 : i < xs.length := by simpa [Num.less, intNum] using pn
  exact ⟨xs[i.toNat]'(by omega), List.getElem?_eq_getElem (by omega)⟩

end Flick.Refine
