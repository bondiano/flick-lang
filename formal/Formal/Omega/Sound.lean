import Formal.Omega.Terms

/-!
# An accepted certificate refutes its facts over the integers

`check_sound`: where `check` accepts a certificate, no integer values of the variables
satisfy every hypothesis. Nothing is assumed of the hypotheses, the certificate, the number
of variables or the host: a fact with repeated or zero terms, a coefficient outside `i128`
and an index past the last fact are covered, since `check` refuses what it cannot use.

The proof keeps two facts of a run. Every variable of a fact is below the count, so a fresh
variable is in none of them and may take any value. The values so far, extended by one for
each fresh variable, satisfy every fact derived so far.
-/

namespace Flick.Omega

/-! ## The rules -/

theorem addParts_sound {ρ : Nat → Int} {vars : Nat} {parts : List (Linear × Int)}
    {acc out : Terms × Int} (h : parts.foldlM Linear.addPart acc = some out)
    (hfacts : ∀ p ∈ parts, 0 ≤ p.1.eval ρ ∧ below vars p.1.coeffs = true)
    (hacc : 0 ≤ sum ρ acc.1 + acc.2) (hbelow : below vars acc.1 = true) :
    0 ≤ sum ρ out.1 + out.2 ∧ below vars out.1 = true := by
  induction parts generalizing acc with
  | nil =>
    obtain rfl : acc = out := by simpa using h
    exact ⟨hacc, hbelow⟩
  | cons p parts ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hmid, h⟩ := h
    simp only [Linear.addPart, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some,
      Option.some.injEq] at hmid
    obtain ⟨-, hpos, t, ht, k, hk, c, hc, rfl⟩ := hmid
    obtain ⟨hp, hpb⟩ := hfacts p (by simp)
    obtain ⟨hsum, htb⟩ := mapCoeffs_spec (ρ := ρ) (k := p.2) (fun a b hb => i128_eq hb) ht
    refine ih h (fun q hq => hfacts q (by simp [hq])) ?_ ?_
    · have hscaled : 0 ≤ p.1.eval ρ * p.2 := Int.mul_nonneg hp (by omega)
      simp only [Linear.eval, Int.add_mul] at hscaled
      simp only [sum_append, hsum, i128_eq hc, i128_eq hk]
      omega
    · have := htb vars
      simp only [below, List.all_append, Bool.and_eq_true] at hbelow this hpb ⊢
      exact ⟨hbelow, this.trans hpb⟩

theorem combine_sound {ρ : Nat → Int} {vars : Nat} {parts : List (Linear × Int)} {f : Linear}
    (h : Linear.combine parts = some f)
    (hfacts : ∀ p ∈ parts, 0 ≤ p.1.eval ρ ∧ below vars p.1.coeffs = true) :
    0 ≤ f.eval ρ ∧ below vars f.coeffs = true := by
  simp only [Linear.combine, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨out, hout, h⟩ := h
  obtain ⟨hpos, hb⟩ := addParts_sound hout hfacts (by simp [sum]) (by simp [below])
  obtain ⟨heval, hbelow⟩ := new_spec (ρ := ρ) h
  exact ⟨by omega, hbelow vars hb⟩

/-- One form with coefficient one is the form, its terms in order. -/
theorem combine_one {ρ : Nat → Int} {form f : Linear}
    (h : Linear.combine [(form, 1)] = some f) :
    f.eval ρ = form.eval ρ := by
  simp only [Linear.combine, List.foldlM_cons, List.foldlM_nil, Linear.addPart,
    Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.some.injEq,
    Option.pure_def] at h
  obtain ⟨out, ⟨mid, ⟨-, -, t, ht, k, hk, c, hc, rfl⟩, rfl⟩, h⟩ := h
  obtain ⟨hsum, -⟩ := mapCoeffs_spec (ρ := ρ) (k := 1) (fun a b hb => i128_eq hb) ht
  rw [(new_spec (ρ := ρ) h).1]
  simp only [List.nil_append, hsum, i128_eq hc, i128_eq hk, Linear.eval]
  omega

theorem sum_ediv {ρ : Nat → Int} {d : Int} {t : Terms} (h : ∀ p ∈ t, p.2 % d = 0) :
    sum ρ t = d * sum ρ (t.map fun p => (p.1, p.2 / d)) := by
  induction t with
  | nil => simp [sum]
  | cons p t ih =>
    have hp := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (h p (by simp)))
    simp only [List.map_cons, sum, Int.mul_add, ← ih fun q hq => h q (by simp [hq])]
    rw [← Int.mul_assoc, hp]

theorem tighten_sound {ρ : Nat → Int} {vars : Nat} {f g : Linear} {d : Int}
    (h : f.tighten d = some g) (hf : 0 ≤ f.eval ρ) (hb : below vars f.coeffs = true) :
    0 ≤ g.eval ρ ∧ below vars g.coeffs = true := by
  simp only [Linear.tighten, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some,
    Option.some.injEq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨hd, hdvd⟩, rfl⟩ := h
  refine ⟨?_, by simpa [below, Function.comp_def] using hb⟩
  -- `0 <= d * s + c` gives `0 <= s + c / d`
  have hsum := sum_ediv (ρ := ρ) hdvd
  simp only [Linear.eval] at hf ⊢
  rw [hsum] at hf
  have := Int.ediv_nonneg hf (Int.le_of_lt hd)
  rwa [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.add_comm] at this

/-- A form whose coefficients and constant `m` divides is `m` times an integer. -/
theorem eval_multiple {ρ : Nat → Int} {f : Linear} {m : Int} (hc : f.constant % m = 0)
    (ht : ∀ p ∈ f.coeffs, p.2 % m = 0) : ∃ s, f.eval ρ = m * s := by
  refine ⟨sum ρ (f.coeffs.map fun p => (p.1, p.2 / m)) + f.constant / m, ?_⟩
  rw [Int.mul_add, ← sum_ediv ht, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hc), Linear.eval]

theorem other_eval {ρ : Nat → Int} {form other : Linear} (h : form.other = some other) :
    other.eval ρ = -form.eval ρ - 1 ∧
      ∀ vars, below vars form.coeffs = true → below vars other.coeffs = true := by
  simp only [Linear.other, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, c, hc, h⟩ := h
  obtain ⟨hneg, hnb⟩ := neg_spec (ρ := ρ) hn
  obtain ⟨heval, hbelow⟩ := new_spec (ρ := ρ) h
  refine ⟨by rw [heval, i128_eq hc]; simp only [Linear.eval] at hneg ⊢; omega, fun vars hb => ?_⟩
  exact hbelow vars (by rw [hnb]; exact hb)

/-! ## A run of the checker -/

/-- What a run keeps: the values satisfy the facts, and no fact names a variable past `vars`. -/
def Inv (ρ : Nat → Int) (facts : List Linear) (vars : Nat) : Prop :=
  ∀ f ∈ facts, 0 ≤ f.eval ρ ∧ below vars f.coeffs = true

theorem below_mono {m n : Nat} (hmn : m ≤ n) {t : Terms} (h : below m t = true) :
    below n t = true := by
  simp only [below, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun p hp => Nat.lt_of_lt_of_le (h p hp) hmn

theorem Inv.append {ρ : Nat → Int} {facts new : List Linear} {vars : Nat}
    (h : Inv ρ facts vars) (hn : Inv ρ new vars) : Inv ρ (facts ++ new) vars := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (hn f)

theorem Inv.one {ρ : Nat → Int} {f : Linear} {vars : Nat} (hf : 0 ≤ f.eval ρ)
    (hb : below vars f.coeffs = true) : Inv ρ [f] vars := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨hf, hb⟩

/-- The fresh variable of a step takes the value `form / m`, an integer where `e = 0`. -/
theorem fresh_sound {ρ : Nat → Int} {facts out : List Linear} {vars vars' maxIndex : Nat}
    {eq neg : Nat} {m : Int} {form : Linear} (hinv : Inv ρ facts vars)
    (h : derive maxIndex facts vars (.fresh eq neg m form) = some (out, vars')) :
    ∃ σ, Inv σ (facts ++ out) vars' := by
  simp only [derive, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some,
    Option.some.injEq, Prod.mk.injEq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, n, hn, back, hback, -, ⟨hm, rfl, hform⟩, f, hf, k, hk, diff, hdiff,
    -, ⟨hdc, hdt⟩, -, -, opposite, hopp, k', hk', up, hup, m', hm', down, hdown, rfl, rfl⟩ := h
  have hzero : e.eval ρ = 0 := by
    have h1 := (hinv e (List.mem_of_getElem? he)).1
    have h2 := (hinv back (List.mem_of_getElem? hn)).1
    rw [(neg_spec (ρ := ρ) hback).1] at h2
    omega
  obtain ⟨s, hs⟩ : ∃ s, form.eval ρ = m * s := by
    obtain ⟨s, hs⟩ := eval_multiple (ρ := ρ) hdc hdt
    refine ⟨s, ?_⟩
    rw [← hs, (new_spec (ρ := ρ) hdiff).1, sum_append, i128_eq hk]
    have h1 := combine_one (ρ := ρ) hf
    have h2 := (neg_spec (ρ := ρ) hback).1
    simp only [Linear.eval] at h1 h2 hzero ⊢
    omega
  let σ : Nat → Int := fun x => if x = vars then s else ρ x
  have hag : ∀ x < vars, σ x = ρ x := fun x hx => by simp [σ, Nat.ne_of_lt hx]
  have hold : ∀ g : Linear, below vars g.coeffs = true → g.eval σ = g.eval ρ := fun g hg => by
    simp only [Linear.eval, sum_congr hag hg]
  have hσ : σ vars = s := by simp [σ]
  have hlast : ∀ a : Int, sum σ [(vars, a)] = a * s := fun a => by simp [sum, hσ]
  have hnext : ∀ (t : Terms) (a : Int), below vars t = true →
      below (vars + 1) (t ++ [(vars, a)]) = true := fun t a ht => by
    have := below_mono (Nat.le_succ vars) ht
    simp only [below, List.all_append, Bool.and_eq_true] at this ⊢
    exact ⟨this, by simp⟩
  have hoppb : below vars opposite.coeffs = true := by rw [(neg_spec (ρ := ρ) hopp).2]; exact hform
  have hσform : form.eval σ = m * s := by rw [hold _ hform, hs]
  refine ⟨σ, ?_⟩
  apply Inv.append
  · intro g hg
    obtain ⟨hg1, hg2⟩ := hinv g hg
    exact ⟨by rw [hold g hg2]; exact hg1, below_mono (Nat.le_succ vars) hg2⟩
  · intro g hg
    have hcases : g = up ∨ g = down := by simpa using hg
    rcases hcases with rfl | rfl
    · obtain ⟨heval, hb⟩ := new_spec (ρ := σ) hup
      refine ⟨?_, hb _ (hnext _ _ hoppb)⟩
      have h1 := (neg_spec (ρ := σ) hopp).1
      have h2 : opposite.constant = -form.constant := by
        simp only [Linear.neg, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at hopp
        obtain ⟨_, -, c, hc, rfl⟩ := hopp
        exact i128_eq hc
      rw [heval, sum_append, hlast, i128_eq hk']
      simp only [Linear.eval] at h1 hσform
      omega
    · obtain ⟨heval, hb⟩ := new_spec (ρ := σ) hdown
      refine ⟨?_, hb _ (hnext _ _ hform)⟩
      rw [heval, sum_append, hlast, i128_eq hm', Int.neg_mul]
      simp only [Linear.eval] at hσform
      omega

theorem derive_sound {ρ : Nat → Int} {facts out : List Linear} {vars vars' maxIndex : Nat}
    {step : Step} (hinv : Inv ρ facts vars)
    (h : derive maxIndex facts vars step = some (out, vars')) :
    ∃ σ, Inv σ (facts ++ out) vars' := by
  cases step with
  | fresh => exact fresh_sound hinv h
  | comb parts =>
    simp only [derive, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨ps, hps, f, hf, rfl, rfl⟩ := h
    have hfacts : ∀ p ∈ ps, 0 ≤ p.1.eval ρ ∧ below vars p.1.coeffs = true := by
      intro p hp
      obtain ⟨q, -, hq⟩ := mem_mapM hps p hp
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      exact hinv g (List.mem_of_getElem? hg)
    obtain ⟨h1, h2⟩ := combine_sound hf hfacts
    exact ⟨ρ, hinv.append (.one h1 h2)⟩
  | tighten i d =>
    simp only [derive, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨f, hf, g, hg, rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hinv f (List.mem_of_getElem? hf)
    obtain ⟨h3, h4⟩ := tighten_sound hg h1 h2
    exact ⟨ρ, hinv.append (.one h3 h4)⟩

theorem deriveAll_sound {ρ : Nat → Int} {facts out : List Linear} {vars vars' maxIndex : Nat}
    {steps : List Step} (hinv : Inv ρ facts vars)
    (h : deriveAll maxIndex facts vars steps = some (out, vars')) : ∃ σ, Inv σ out vars' := by
  induction steps generalizing ρ facts vars with
  | nil =>
    simp only [deriveAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ρ, hinv⟩
  | cons step steps ih =>
    simp only [deriveAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨new, mid, hstep, h⟩ := h
    obtain ⟨σ, hσ⟩ := derive_sound hinv hstep
    exact ih hσ h

theorem refutes_sound {maxIndex : Nat} {proof : Proof} {ρ : Nat → Int} {facts : List Linear}
    {vars : Nat} (h : refutes maxIndex facts vars proof = true) : ¬ Inv ρ facts vars := by
  induction proof generalizing ρ facts vars with
  | absurd i =>
    intro hinv
    simp only [refutes] at h
    split at h
    · next f hf =>
      simp only [Linear.absurd, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
      have := (hinv f (List.mem_of_getElem? hf)).1
      simp only [Linear.eval, h.1, sum] at this
      omega
    · exact absurd h (by simp)
  | derive steps rest ih =>
    intro hinv
    simp only [refutes] at h
    split at h
    · next hsteps =>
      obtain ⟨σ, hσ⟩ := deriveAll_sound hinv hsteps
      exact ih h hσ
    · exact absurd h (by simp)
  | split form left right ihl ihr =>
    intro hinv
    simp only [refutes, Bool.and_eq_true] at h
    obtain ⟨hform, h⟩ := h
    split at h
    · next other hother =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨heval, hb⟩ := other_eval (ρ := ρ) hother
      by_cases hge : 0 ≤ form.eval ρ
      · exact ihl hl (hinv.append (.one hge hform))
      · exact ihr hr (hinv.append (.one (by omega) (hb vars hform)))
    · exact absurd h (by simp)

/-- **Soundness.** Facts with an accepted certificate have no integer point. -/
theorem check_sound {maxIndex vars : Nat} {hyps : List Linear} {proof : Proof}
    (h : check maxIndex hyps vars proof = true) (ρ : Nat → Int) : ¬ Sat ρ hyps := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  exact fun hsat => refutes_sound h.2 fun f hf => ⟨hsat f hf, h.1 f hf⟩

end Flick.Omega
