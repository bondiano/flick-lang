import Formal.Omega.Check

/-!
# The value of each checked operation

Where an operation of the certificate checker gives a result, that result has the value the
operation names, at any integer values of the variables, and names no new variable.
-/

namespace Flick.Omega

/-- The value of the terms where variable `x` is `ρ x`. -/
def sum (ρ : Nat → Int) : Terms → Int
  | [] => 0
  | (x, a) :: rest => a * ρ x + sum ρ rest

def Linear.eval (ρ : Nat → Int) (f : Linear) : Int := sum ρ f.coeffs + f.constant

/-- The values `ρ` satisfy every fact. -/
def Sat (ρ : Nat → Int) (facts : List Linear) : Prop := ∀ f ∈ facts, 0 ≤ f.eval ρ

/-! ## Checked operations -/

theorem i128_eq {n m : Int} (h : i128 n = some m) : m = n := by
  unfold i128 at h
  split at h <;> simp_all

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h, failure]

theorem mem_mapM {α β : Type} {f : α → Option β} {l : List α} {l' : List β}
    (h : l.mapM f = some l') : ∀ b ∈ l', ∃ a ∈ l, f a = some b := by
  induction l generalizing l' with
  | nil =>
    obtain rfl : [] = l' := by simpa using h
    simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, by simp, hb⟩
    · obtain ⟨d, hd, h⟩ := ih hr c hc
      exact ⟨d, by simp [hd], h⟩

/-- Division by a positive number, which Rust does unchecked, stays inside. -/
theorem i128_ediv {a d : Int} (hd : 0 < d) (h : i128 a = some a) : i128 (a / d) = some (a / d) := by
  have hr : i128Min ≤ a ∧ a ≤ i128Max := by
    unfold i128 at h
    split at h <;> simp_all
  have hmin : i128Min < 0 := by decide
  have hmax : 0 < i128Max := by decide
  have h1 : i128Min ≤ a / d := by
    rw [Int.le_ediv_iff_mul_le hd]
    have := Int.mul_le_mul_of_nonpos_left (a := i128Min) (b := d) (c := 1) (by omega) (by omega)
    omega
  have h2 : a / d ≤ i128Max := by
    by_cases ha : 0 ≤ a
    · have := Int.ediv_le_self d ha
      omega
    · have := Int.ediv_neg_of_neg_of_pos (a := a) (by omega) hd
      omega
  simp [i128, h1, h2]

/-! ## The value of the terms of each operation -/

theorem sum_append (ρ : Nat → Int) (s t : Terms) : sum ρ (s ++ t) = sum ρ s + sum ρ t := by
  induction s with
  | nil => simp [sum]
  | cons t s ih => simp only [List.cons_append, sum, ih]; omega

theorem sum_congr {ρ σ : Nat → Int} {vars : Nat} (hag : ∀ x < vars, σ x = ρ x) {t : Terms}
    (ht : below vars t = true) : sum σ t = sum ρ t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    simp only [below, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [sum, hag _ ht.1, ih ht.2]

theorem addTerm_sum {ρ : Nat → Int} {s s' : Terms} {t : Nat × Int} (h : addTerm s t = some s') :
    sum ρ s' = sum ρ s + t.2 * ρ t.1 := by
  induction s generalizing s' with
  | nil =>
    obtain rfl : [t] = s' := by simpa [addTerm] using h
    simp [sum]
  | cons p s ih =>
    simp only [addTerm] at h
    split at h
    · next hx =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b, hb, rfl⟩ := h
      simp only [sum, i128_eq hb, hx, Int.add_mul]
      omega
    · split at h
      · obtain rfl := Option.some.inj h
        simp only [sum]; omega
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨r, hr, rfl⟩ := h
        simp only [sum, ih hr]; omega

theorem addTerm_below {vars : Nat} {s s' : Terms} {t : Nat × Int} (h : addTerm s t = some s')
    (hs : below vars s = true) (ht : t.1 < vars) : below vars s' = true := by
  induction s generalizing s' with
  | nil =>
    obtain rfl : [t] = s' := by simpa [addTerm] using h
    simpa [below] using ht
  | cons p s ih =>
    simp only [below, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [addTerm] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b, -, rfl⟩ := h
      simpa [below] using hs
    · split at h
      · obtain rfl := Option.some.inj h
        simpa only [below, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using ⟨ht, hs⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨r, hr, rfl⟩ := h
        simpa [below] using ⟨hs.1, by simpa [below] using ih hr hs.2⟩

theorem addTerms_spec {ρ : Nat → Int} {t s s' : Terms} (h : t.foldlM addTerm s = some s') :
    sum ρ s' = sum ρ s + sum ρ t ∧
      ∀ vars, below vars s = true → below vars t = true → below vars s' = true := by
  induction t generalizing s with
  | nil =>
    obtain rfl : s = s' := by simpa using h
    exact ⟨by simp [sum], fun _ hs _ => hs⟩
  | cons p t ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    obtain ⟨hsum, hbelow⟩ := ih h
    refine ⟨by rw [hsum, addTerm_sum hm]; simp only [sum]; omega, fun vars hs ht => ?_⟩
    simp only [below, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact hbelow vars (addTerm_below hm hs ht.1) ht.2

theorem sum_filter (ρ : Nat → Int) (t : Terms) :
    sum ρ (t.filter fun t => decide (t.2 ≠ 0)) = sum ρ t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    by_cases hp : p.2 = 0
    · rw [List.filter_cons_of_neg (by simp [hp]), ih]; simp [sum, hp]
    · rw [List.filter_cons_of_pos (by simp [hp])]; simp only [sum, ih]

theorem new_spec {ρ : Nat → Int} {t : Terms} {c : Int} {f : Linear} (h : Linear.new t c = some f) :
    f.eval ρ = sum ρ t + c ∧ ∀ vars, below vars t = true → below vars f.coeffs = true := by
  simp only [Linear.new, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨hsum, hbelow⟩ := addTerms_spec (ρ := ρ) hs
  refine ⟨by simp only [Linear.eval, sum_filter, hsum]; simp [sum], fun vars ht => ?_⟩
  have := hbelow vars (by simp [below]) ht
  simp only [below, List.all_eq_true] at this ⊢
  exact fun p hp => this p (List.mem_filter.mp hp).1

theorem mapCoeffs_spec {ρ : Nat → Int} {g : Int → Option Int} {k : Int}
    (hg : ∀ a b, g a = some b → b = a * k) {t t' : Terms} (h : mapCoeffs g t = some t') :
    sum ρ t' = sum ρ t * k ∧ ∀ vars, below vars t' = below vars t := by
  induction t generalizing t' with
  | nil =>
    obtain rfl : [] = t' := by simpa [mapCoeffs] using h
    exact ⟨by simp [sum], fun _ => rfl⟩
  | cons p t ih =>
    simp only [mapCoeffs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    obtain ⟨hsum, hbelow⟩ := ih hr
    refine ⟨?_, fun vars => ?_⟩
    · simp only [sum, hsum, hg _ _ hb, Int.add_mul, Int.mul_right_comm]
    · simpa only [below, List.all_cons] using congrArg (_ && ·) (hbelow vars)

theorem neg_spec {ρ : Nat → Int} {f n : Linear} (h : f.neg = some n) :
    n.eval ρ = -f.eval ρ ∧ ∀ vars, below vars n.coeffs = below vars f.coeffs := by
  simp only [Linear.neg, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨t, ht, c, hc, rfl⟩ := h
  obtain ⟨hsum, hbelow⟩ := mapCoeffs_spec (ρ := ρ) (k := -1)
    (fun a b hb => by have := i128_eq hb; omega) ht
  exact ⟨by simp only [Linear.eval, hsum, i128_eq hc]; omega, hbelow⟩

end Flick.Omega
