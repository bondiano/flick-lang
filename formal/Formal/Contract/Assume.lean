import Formal.Contract.Values

/-!
# What a path knows is true

`Hits p Q`: where no path of `p` fails, one of them reaches a point at which `Q` holds. This is
how the certificate covers every case: the paths are many, the arguments of a run are on one.
`Paths.Sound` is the other form, for a goal: where no path fails, the claim holds.

- `assume_sound`: a true condition leaves one of the paths open that `assume` gives, and what
  that path then knows is true.
- `goal_sound`: an accepted goal is true.
- `takeRange_sound`: an accepted range certificate bounds its form.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth

/-! ## Paths -/

namespace Paths
variable {α β : Type}

instance : Membership (Except Failure α) (Paths α) := ⟨fun p x => List.Mem x p⟩

def Ok (p : Paths α) : Prop := ∀ x ∈ p, ∃ a, x = .ok a

def Hits (p : Paths α) (Q : α → Prop) : Prop :=
  p.Ok → ∃ a, .ok a ∈ p ∧ Q a

theorem ok_of_verdict : {p : Paths α} → p.verdict = .ok () → p.Ok
  | [], _ => fun _ h => nomatch h
  | .ok a :: p, h => by
    have := ok_of_verdict (p := p) h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, rfl⟩
    · exact this x hx
  | .error _ :: _, h => by simp [verdict] at h

theorem ok_bind {p : Paths α} {k : α → Paths β} (h : (p >>= k).Ok) :
    p.Ok ∧ ∀ a, .ok a ∈ p → (k a).Ok := by
  refine ⟨fun x hx => ?_, fun a ha y hy => h y (List.mem_flatMap.mpr ⟨_, ha, hy⟩)⟩
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e =>
    obtain ⟨b, hb⟩ := h (.error e) (List.mem_flatMap.mpr ⟨_, hx, by simp⟩)
    cases hb

theorem mem_bind {p : Paths α} {k : α → Paths β} {a : α} {b : β}
    (ha : .ok a ∈ p) (hb : .ok b ∈ (k a)) :
    .ok b ∈ (p >>= k) := List.mem_flatMap.mpr ⟨_, ha, hb⟩

theorem Hits.bind {p : Paths α} {k : α → Paths β} {Q : α → Prop} {R : β → Prop}
    (h : p.Hits Q) (hk : ∀ a, Q a → (k a).Hits R) : (p >>= k).Hits R := fun hok => by
  obtain ⟨hp, hall⟩ := ok_bind hok
  obtain ⟨a, ha, hq⟩ := h hp
  obtain ⟨b, hb, hr⟩ := hk a hq (hall a ha)
  exact ⟨b, mem_bind ha hb, hr⟩

theorem Hits.pure {a : α} {Q : α → Prop} (h : Q a) : (Pure.pure a : Paths α).Hits Q :=
  fun _ => ⟨a, List.mem_singleton.mpr rfl, h⟩

theorem Hits.fail {e : Failure} {Q : α → Prop} : (Paths.fail e : Paths α).Hits Q := fun h => by
  obtain ⟨a, ha⟩ := h (.error e) (List.mem_singleton.mpr rfl)
  cases ha

theorem Hits.of {x : Except Failure α} {Q : α → Prop} (h : ∀ a, x = .ok a → Q a) :
    (Paths.of x).Hits Q := by
  cases x with
  | ok a => exact .pure (h a rfl)
  | error e => exact .fail

theorem Hits.imp {p : Paths α} {Q R : α → Prop} (h : p.Hits Q) (hqr : ∀ a, Q a → R a) :
    p.Hits R := fun hok => let ⟨a, ha, hq⟩ := h hok; ⟨a, ha, hqr a hq⟩

theorem Hits.left {p q : Paths α} {Q : α → Prop} (h : p.Hits Q) : (Paths.both p q).Hits Q :=
  fun hok => by
    obtain ⟨a, ha, hq⟩ := h fun x hx => hok x (List.mem_append_left _ hx)
    exact ⟨a, List.mem_append_left _ ha, hq⟩

theorem Hits.right {p q : Paths α} {Q : α → Prop} (h : q.Hits Q) : (Paths.both p q).Hits Q :=
  fun hok => by
    obtain ⟨a, ha, hq⟩ := h fun x hx => hok x (List.mem_append_right _ hx)
    exact ⟨a, List.mem_append_right _ ha, hq⟩

theorem ok_each {xs : List α} {f : α → Paths β} (h : (Paths.each xs f).Ok) {x : α}
    (hx : x ∈ xs) : (f x).Ok := fun y hy => h y (List.mem_flatMap.mpr ⟨x, hx, hy⟩)

theorem Hits.each {xs : List α} {f : α → Paths β} {x : α} {Q : β → Prop} (hx : x ∈ xs)
    (h : (f x).Hits Q) : (Paths.each xs f).Hits Q := fun hok => by
  obtain ⟨a, ha, hq⟩ := h (ok_each hok hx)
  exact ⟨a, List.mem_flatMap.mpr ⟨x, hx, ha⟩, hq⟩

theorem not_ok_fail {e : Failure} : ¬ (Paths.fail e : Paths α).Ok := fun h =>
  let ⟨_, _, h⟩ := Hits.fail (Q := fun _ => False) h; h

theorem of_ok {x : Except Failure α} (h : (Paths.of x).Ok) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => exact (not_ok_fail h).elim

/-- A bind on what cannot fail. -/
theorem ok_of_bind {x : Except Failure α} {k : α → Paths β} (h : (Paths.of x >>= k).Ok) :
    ∃ a, x = .ok a ∧ (k a).Ok := by
  obtain ⟨h1, h2⟩ := ok_bind h
  obtain ⟨a, rfl⟩ := of_ok h1
  exact ⟨a, rfl, h2 a (List.mem_singleton.mpr rfl)⟩

end Paths

open Paths

/-! ## The state of a path -/

variable {P : Program}

/-- What the state knows is true in the world, and stays so. -/
structure Knows (P : Program) (W : World) (st : State) : Prop where
  facts : ∀ f ∈ st.path.facts, 0 ≤ f.eval W.int ∧ W.Fix f
  bools : ∀ b ∈ st.path.bools, W.bool b.1 = b.2 ∧ b.1 < W.syms
  refined : ∀ r ∈ st.refined, r.1 < W.syms ∧
    ∃ vs, W.val r.1 = .con r.2.1 vs ∧ Dens P W .data r.2.2 vs

/-- The world is one of the state: its unknowns are those the state counts. -/
structure At (P : Program) (W : World) (st : State) : Prop extends Knows P W st where
  vars : st.path.vars = W.vars
  syms : st.syms = W.syms

variable {W V : World} {st : State}

theorem Knows.grow (h : Knows P W st) (hle : W.le V) : Knows P V st where
  facts f hf := ⟨(h.facts f hf).2 V hle ▸ (h.facts f hf).1, (h.facts f hf).2.mono hle⟩
  bools b hb := by
    obtain ⟨h1, h2⟩ := h.bools b hb
    exact ⟨by rw [← h1]; simp only [World.bool, hle.val _ h2], Nat.lt_of_lt_of_le h2 hle.syms⟩
  refined r hr := by
    obtain ⟨h1, vs, h2, h3⟩ := h.refined r hr
    exact ⟨Nat.lt_of_lt_of_le h1 hle.syms, vs, (hle.val _ h1).trans h2, h3.grow hle⟩

theorem Knows.holds (h : Knows P W st) : st.path.Holds W.int W.bool :=
  ⟨fun f hf => (h.facts f hf).1, fun b hb => (h.bools b hb).1⟩

theorem At.assume {f : Linear} (h : At P W st) (hf : 0 ≤ f.eval W.int) (hfix : W.Fix f) :
    At P W (st.assume f) where
  facts g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact h.facts g hg
    · exact List.mem_singleton.mp hg ▸ ⟨hf, hfix⟩
  bools := h.bools
  refined := h.refined
  vars := h.vars
  syms := h.syms

theorem At.setBool {id : Nat} (h : At P W st) (hid : id < W.syms) :
    At P W (st.setBool id (W.bool id)) where
  facts := h.facts
  bools b hb := by
    rcases List.mem_append.mp hb with hb | hb
    · exact h.bools b hb
    · exact List.mem_singleton.mp hb ▸ ⟨rfl, hid⟩
  refined := h.refined
  vars := h.vars
  syms := h.syms

theorem Knows.bool? {id : Nat} {b : Bool} (h : Knows P W st) (hb : st.bool? id = some b) :
    W.bool id = b := by
  simp only [State.bool?, Option.map_eq_some_iff] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hp)
  have hid := List.find?_some hp
  simp only [beq_iff_eq] at hid
  exact hid ▸ (h.bools p hmem).1

/-- No world is on a path that the certificate shows impossible. -/
theorem refuted_sound {n : Nat} {l : Leaf} (h : st.refuted n l = true) : ¬ Knows P W st := by
  intro hk
  cases l with
  | trivial =>
    simp only [State.refuted, Path.absurd, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨f, hf, h⟩ | h
    · have := (hk.facts f hf).1
      have := absurd_sound (ρ := W.int) h
      omega
    · exact twice_sound h hk.holds.2
  | omega proof => exact check_sound h W.int hk.holds.1

theorem checked_ok {α : Type} {x : Option α} {a : α} (h : checked x = .ok a) : x = some a := by
  cases x <;> simp_all [checked]

theorem Fix.of_eval {f g : Linear} {k : Int → Int} (h : ∀ ρ, g.eval ρ = k (f.eval ρ))
    (hf : W.Fix f) : W.Fix g := fun V hV => by rw [h, h, hf V hV]

theorem neg_eval {f g : Linear} (h : f.neg = some g) (ρ : Nat → Int) : g.eval ρ = -f.eval ρ :=
  (neg_spec h).1

theorem notGe_eval {f g : Linear} (h : notGe f = some g) (ρ : Nat → Int) :
    g.eval ρ = -f.eval ρ - 1 := by
  simp only [notGe, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, hg⟩ := h
  rw [addConst_eval hg, neg_eval hn]; omega

theorem eval_const {f : Linear} (h : f.coeffs = []) (ρ : Nat → Int) : f.eval ρ = f.constant := by
  simp [Linear.eval, h, sum]

theorem fix_const {f : Linear} (h : f.coeffs = []) : W.Fix f := fun V _ => by
  rw [eval_const h, eval_const h]

/-! ## Assumptions -/

variable (K : Known)

theorem step_sound (h : At P W st) (cert : Cert) :
    (step K st cert).Hits fun n => At P W n.1 := by
  unfold step
  split
  · split
    · next hr => exact (refuted_sound hr h.toKnows).elim
    · exact .pure h
  · exact .pure h

theorem assumeGe_sound {f : Linear} (h : At P W st) (hf : 0 ≤ f.eval W.int) (hfix : W.Fix f)
    (cert : Cert) : (assumeGe K f st cert).Hits fun n => At P W n.1 := by
  unfold assumeGe
  split
  · next hc => rw [eval_const hc] at hf; rw [ite_eq_left hf]; exact .pure h
  · exact step_sound K (h.assume hf hfix) cert

theorem assumeEq_sound {f : Linear} {b : Bool} (h : At P W st)
    (hf : decide (f.eval W.int = 0) = b) (hfix : W.Fix f) (cert : Cert) :
    (assumeEq K f b st cert).Hits fun n => At P W n.1 := by
  unfold assumeEq
  split
  · next hc => rw [eval_const hc] at hf; rw [ite_eq_left hf]; exact .pure h
  · split
    · next hb =>
      subst hb
      simp only [decide_eq_true_eq] at hf
      refine .bind (.of fun a ha => checked_ok ha) fun n hn => ?_
      have hne := neg_eval hn
      exact step_sound K ((h.assume (by omega) hfix).assume (by rw [hne]; omega)
        (Fix.of_eval hne hfix)) cert
    · next hb =>
      simp only [Bool.not_eq_true] at hb
      subst hb
      simp only [decide_eq_false_iff_not] at hf
      split
      · next yes no =>
        refine .bind (.of fun a ha => checked_ok ha) fun gt hgt => ?_
        refine .bind (.of fun a ha => checked_ok ha) fun lt hlt => ?_
        have h1 : ∀ ρ, gt.eval ρ = f.eval ρ + -1 := fun ρ => addConst_eval hgt
        have h2 := notGe_eval hlt
        rcases Int.lt_or_gt_of_ne hf with hf | hf
        · exact .right (assumeGe_sound K h (by rw [h2]; omega)
            (Fix.of_eval (k := fun n => -n - 1) h2 hfix) no)
        · exact .left (assumeGe_sound K h (by rw [h1]; omega)
            (Fix.of_eval (k := fun n => n + -1) h1 hfix) yes)
      · exact .fail

/-- One of the paths on which a condition has its value is that of the world. -/
theorem assume_sound : (f : Formula) → {b : Bool} → {st : State} → At P W st → f.Is W b →
    (cert : Cert) → (assume K f b st cert).Hits fun n => At P W n.1
  | .tt, b, st, h, hf, cert => by
    obtain ⟨rfl, -⟩ := hf; simp only [assume, Formula.eval, ite_true]; exact .pure h
  | .ff, b, st, h, hf, cert => by
    obtain ⟨rfl, -⟩ := hf; simp only [assume, Formula.eval]; exact .pure h
  | .not f, b, st, h, hf, cert => by
    simp only [assume]
    exact assume_sound f h ⟨by rw [← hf.1]; simp [Formula.eval], hf.2⟩ cert
  | .atom id, b, st, h, hf, cert => by
    obtain ⟨rfl, hid⟩ := hf
    simp only [assume]
    split
    · next c hc => rw [ite_eq_left (show c = Formula.eval W (.atom id) from (h.bool? hc).symm)]; exact .pure h
    · exact .pure (h.setBool hid)
  | .ge f, true, st, h, hf, cert => by
    simp only [assume]
    exact assumeGe_sound K h (by simpa [Formula.eval] using hf.1) hf.2 cert
  | .ge f, false, st, h, hf, cert => by
    simp only [assume]
    refine .bind (.of fun a ha => checked_ok ha) fun g hg => ?_
    have he := notGe_eval hg
    have := hf.1
    simp only [Formula.eval, decide_eq_false_iff_not] at this
    exact assumeGe_sound K h (by rw [he]; omega) (Fix.of_eval (k := fun n => -n - 1) he hf.2) cert
  | .eq f, b, st, h, hf, cert => by
    simp only [assume]; exact assumeEq_sound K h hf.1 hf.2 cert
  | .and f g, true, st, h, hf, cert => by
    have := hf.1
    simp only [Formula.eval, Bool.and_eq_true] at this
    simp only [assume]
    exact .bind (assume_sound f h ⟨this.1, hf.2.1⟩ cert) fun n hn =>
      assume_sound g hn ⟨this.2, hf.2.2⟩ n.2
  | .or f g, false, st, h, hf, cert => by
    have := hf.1
    simp only [Formula.eval, Bool.or_eq_false_iff] at this
    simp only [assume]
    exact .bind (assume_sound f h ⟨this.1, hf.2.1⟩ cert) fun n hn =>
      assume_sound g hn ⟨this.2, hf.2.2⟩ n.2
  | .or f g, true, st, h, hf, cert => by
    simp only [assume]
    split
    · next yes no =>
      cases hv : f.eval W with
      | true => exact .left (assume_sound f h ⟨hv, hf.2.1⟩ yes)
      | false =>
        have := hf.1
        simp only [Formula.eval, hv, Bool.false_or] at this
        exact .right (.bind (assume_sound f h ⟨hv, hf.2.1⟩ no) fun n hn =>
          assume_sound g hn ⟨this, hf.2.2⟩ n.2)
    · exact .fail
  | .and f g, false, st, h, hf, cert => by
    simp only [assume]
    split
    · next yes no =>
      cases hv : f.eval W with
      | false => exact .left (assume_sound f h ⟨hv, hf.2.1⟩ yes)
      | true =>
        have := hf.1
        simp only [Formula.eval, hv, Bool.true_and] at this
        exact .right (.bind (assume_sound f h ⟨hv, hf.2.1⟩ no) fun n hn =>
          assume_sound g hn ⟨this, hf.2.2⟩ n.2)
    · exact .fail

/-! ## Goals -/

theorem impossible_sound {cert : Cert} (h : (impossible K st cert).Ok) : ¬ Knows P W st := by
  unfold impossible at h
  split at h
  · split at h
    · next hr => exact refuted_sound hr
    · exact (not_ok_fail h).elim
  · exact (not_ok_fail h).elim

theorem goalGe_sound {f : Linear} {cert : Cert} (h : Knows P W st)
    (hok : (goalGe K f st cert).Ok) : 0 ≤ f.eval W.int := by
  unfold goalGe at hok
  split at hok
  · obtain ⟨g, hg, hok⟩ := ok_of_bind hok
    split at hok
    · next hr =>
      have := Path.refutes_sound hr h.holds
      rw [notGe_eval (checked_ok hg)] at this
      omega
    · exact (not_ok_fail hok).elim
  · exact (not_ok_fail hok).elim

theorem goalEq_sound {f : Linear} {b : Bool} {cert : Cert} (h : At P W st) (hfix : W.Fix f)
    (hok : (goalEq K f b st cert).Ok) : decide (f.eval W.int = 0) = b := by
  unfold goalEq at hok
  split at hok
  · next hc =>
    rw [eval_const hc]
    split at hok
    · assumption
    · exact (impossible_sound K hok h.toKnows).elim
  · obtain ⟨n, hn, hok'⟩ := ok_of_bind hok
    clear hok
    have hok := hok'
    clear hok'
    have hne := neg_eval (checked_ok hn)
    split at hok
    · next hb =>
      subst hb
      split at hok
      · obtain ⟨_, h1, h2⟩ := ok_of_bind hok
        have h1 := goalGe_sound K h.toKnows (ok_of_verdict h1)
        have h2 := goalGe_sound K h.toKnows h2
        rw [hne] at h2
        simp only [decide_eq_true_eq]; omega
      · exact (not_ok_fail hok).elim
    · next hb =>
      simp only [Bool.not_eq_true] at hb
      subst hb
      split at hok
      · split at hok
        · next hr =>
          simp only [decide_eq_false_iff_not]
          intro hz
          exact refuted_sound hr ((h.assume (by omega) hfix).assume (by rw [hne]; omega)
            (Fix.of_eval hne hfix)).toKnows
        · exact (not_ok_fail hok).elim
      · exact (not_ok_fail hok).elim

/-- An accepted goal is true in each world of the path. -/
theorem goal_sound : (f : Formula) → {b : Bool} → {st : State} → {cert : Cert} → At P W st →
    f.Fix W → (goal K f b st cert).Ok → f.eval W = b
  | .tt, b, st, cert, h, _, hok => by
    simp only [goal] at hok
    split at hok
    · next hb => exact hb.symm
    · exact (impossible_sound K hok h.toKnows).elim
  | .ff, b, st, cert, h, _, hok => by
    simp only [goal] at hok
    split at hok
    · exact (impossible_sound K hok h.toKnows).elim
    · next hb => simpa [Formula.eval] using hb
  | .not f, b, st, cert, h, hf, hok => by
    simp only [goal] at hok
    simp [Formula.eval, goal_sound f h hf hok]
  | .atom id, b, st, cert, h, _, hok => by
    simp only [goal] at hok
    split at hok
    · next hb => exact h.bool? hb
    · exact (impossible_sound K hok h.toKnows).elim
  | .ge f, true, st, cert, h, _, hok => by
    simp only [goal] at hok
    simpa [Formula.eval] using goalGe_sound K h.toKnows hok
  | .ge f, false, st, cert, h, _, hok => by
    simp only [goal] at hok
    obtain ⟨g, hg, hok⟩ := ok_of_bind hok
    have := goalGe_sound K h.toKnows hok
    rw [notGe_eval (checked_ok hg)] at this
    simp only [Formula.eval, decide_eq_false_iff_not]; omega
  | .eq f, b, st, cert, h, hf, hok => by
    simp only [goal] at hok
    exact goalEq_sound K h hf hok
  | .and f g, true, st, cert, h, hf, hok => by
    simp only [goal] at hok
    split at hok
    · obtain ⟨_, h1, h2⟩ := ok_of_bind hok
      simp [Formula.eval, goal_sound f h hf.1 (ok_of_verdict h1), goal_sound g h hf.2 h2]
    · exact (not_ok_fail hok).elim
  | .or f g, false, st, cert, h, hf, hok => by
    simp only [goal] at hok
    split at hok
    · obtain ⟨_, h1, h2⟩ := ok_of_bind hok
      simp [Formula.eval, goal_sound f h hf.1 (ok_of_verdict h1), goal_sound g h hf.2 h2]
    · exact (not_ok_fail hok).elim
  | .or f g, true, st, cert, h, hf, hok => by
    simp only [goal] at hok
    cases hv : f.eval W with
    | true => simp [Formula.eval, hv]
    | false =>
      obtain ⟨h1, h2⟩ := ok_bind hok
      obtain ⟨n, hn, hat⟩ := assume_sound K f h ⟨hv, hf.1⟩ cert h1
      simp [Formula.eval, goal_sound g hat hf.2 (h2 n hn)]
  | .and f g, false, st, cert, h, hf, hok => by
    simp only [goal] at hok
    cases hv : f.eval W with
    | false => simp [Formula.eval, hv]
    | true =>
      obtain ⟨h1, h2⟩ := ok_bind hok
      obtain ⟨n, hn, hat⟩ := assume_sound K f h ⟨hv, hf.1⟩ cert h1
      simp [Formula.eval, goal_sound g hat hf.2 (h2 n hn)]

/-! ## Ranges -/

/-- An accepted range certificate: the form is an `Int` in each world of the path. -/
theorem takeRange_sound {what : Obligation} {f : Linear} {cert next : Cert} (h : Knows P W st)
    (hok : takeRange K what f st cert = .ok next) : inRange 32 true (f.eval W.int) := by
  unfold takeRange at hok
  split at hok
  · split at hok
    · simp at hok
    · next low high hout =>
      split at hok
      · next h1 =>
        split at hok
        · next h2 =>
          simp only [outside, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at hout
          obtain ⟨n, hn, l, hl, u, hu, rfl, rfl⟩ := hout
          have h1 := Path.refutes_sound h1 h.holds
          have h2 := Path.refutes_sound h2 h.holds
          rw [addConst_eval hl, neg_eval hn] at h1
          rw [addConst_eval hu] at h2
          exact inRange_iff.mpr (by omega)
        · simp at hok
      · simp at hok
  · simp at hok

theorem takeRanges_sound (h : Knows P W st) : {fs : List Linear} → {cert next : Cert} →
    takeRanges K st fs cert = .ok next → ∀ f ∈ fs, inRange 32 true (f.eval W.int)
  | [], _, _, _ => by simp
  | f :: fs, cert, next, hok => by
    simp only [takeRanges] at hok
    obtain ⟨mid, h1, h2⟩ := bind_ok hok
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact takeRange_sound K h h1
    · exact takeRanges_sound h h2 g hg

end Flick.Contract
