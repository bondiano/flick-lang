import Formal.Contract.Unknown

/-!
# A pattern on a symbolic value

`symRun_sound`: what the checker reads off a pattern, the pattern does to the value of the run.
It takes the value just where every condition is true, and gives its names what the checker
gives them. Where the checker has to know more first, `Split` names an unknown of the path.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth

variable {P : Program} {W : World} {st : State} {k : Kind}

/-- Whether every condition is true. -/
def allTrue (W : World) (conds : List Formula) : Bool := conds.all (·.eval W)

/-- What `m` says of a pattern that does `run`. -/
def Match.Of (P : Program) (W : World) (k : Kind) (m : Match) (run : Option (Option ValEnv)) :
    Prop :=
  match m with
  | .no => run = some none
  | .yes names conds => (∀ f ∈ conds, f.Fix W) ∧
      (allTrue W conds = true → ∃ bs, run = some (some bs) ∧ DenEnv P W k names bs) ∧
      (allTrue W conds = false → run = some none)
  | .split (.data id d args) => id < W.syms ∧ HasTy P (W.val id) (.data d args)
  | .split (.tuple id args) => id < W.syms ∧ HasTy P (W.val id) (.tuple args)
  | .split (.bool id) => id < W.syms

theorem Match.Of.yes {names : Env} {bs : ValEnv} (h : DenEnv P W k names bs) :
    Match.Of P W k (.yes names []) (some (some bs)) :=
  ⟨by simp, fun _ => ⟨bs, rfl, h⟩, by simp [allTrue]⟩

theorem DenEnv.nil : DenEnv P W k [] [] := by simp only [DenEnv]

theorem bool_of {b c : Bool} : Match.Of P W k (if c = b then .yes [] [] else .no)
    (some (if c = b then some [] else none)) := by
  split
  · exact .yes .nil
  · rfl

/-- The check of an unknown `Bool`: known on the path, or the reason to branch. -/
theorem atom_of {id : Nat} {b : Bool} {m : Match} (h : Knows P W st) (hid : id < W.syms)
    (hm : (match st.bool? id with
      | some c => .ok (if c = b then .yes [] [] else .no)
      | none => .ok (.split (.bool id)) : Except Failure Match) = .ok m) :
    Match.Of P W k m (some (if W.bool id = b then some [] else none)) := by
  split at hm
  · next c hc =>
    simp only [Except.ok.injEq] at hm
    rw [h.bool? hc, ← hm]; exact bool_of
  · simp only [Except.ok.injEq] at hm
    rw [← hm]; exact hid

theorem one_of {f : Formula} {c b : Bool} (hf : f.Is W c) :
    Match.Of P W k (.yes [] [if b then f else f.mkNot]) (some (if c = b then some [] else none)) := by
  have hf' : (if b then f else f.mkNot).Is W (c == b) := by
    cases b
    · simpa using hf.mkNot
    · simpa using hf
  refine ⟨by simpa using hf'.2, ?_, ?_⟩
  · simp only [allTrue, List.all_cons, List.all_nil, Bool.and_true, hf'.1, beq_iff_eq]
    rintro rfl; exact ⟨[], by simp, .nil⟩
  · simp only [allTrue, List.all_cons, List.all_nil, Bool.and_true, hf'.1, beq_eq_false_iff_ne]
    intro h; simp [h]

theorem allTrue_append {a b : List Formula} : allTrue W (a ++ b) = (allTrue W a && allTrue W b) := by
  simp [allTrue]

mutual
theorem symRun_sound : (p : Pat) → {s : Sym} → {v : Val} → {m : Match} → Knows P W st →
    Den P W k s v → p.symRun st s = .ok m → m.Of P W k (p.run v)
  | .wild, _, _, m, _, _, hm => by
    simp only [Pat.symRun, Except.ok.injEq] at hm
    subst hm; exact .yes .nil
  | .bind x, s, v, m, h, hd, hm => by
    simp only [Pat.symRun, Except.ok.injEq] at hm
    subst hm
    exact .yes (by simp only [DenEnv]; exact ⟨trivial, h.head hd, trivial⟩)
  | .unit, s, v, m, h, hd, hm => by
    have hd := h.head hd
    simp only [Pat.symRun] at hm
    split at hm
    · next hs =>
      rw [hs] at hd
      simp only [Except.ok.injEq] at hm
      subst hm
      cases v <;> simp only [Den] at hd
      exact .yes .nil
    · simp at hm
  | .int n, s, v, m, h, hd, hm => by
    have hd := h.head hd
    simp only [Pat.symRun] at hm
    split at hm
    · split at hm
      · next f hs =>
        rw [hs] at hd
        obtain ⟨g, hg, hm'⟩ := bind_ok hm
        clear hm
        cases v <;> simp only [Den] at hd
        next i =>
        obtain ⟨rfl, hfix, -⟩ := hd
        have he : ∀ ρ, g.eval ρ = f.eval ρ + -n := fun ρ => addConst_eval (checked_ok hg)
        have hgf : W.Fix g := Fix.of_eval (k := fun i => i + -n) he hfix
        simp only [Except.ok.injEq] at hm'
        subst hm'
        simp only [Pat.run]
        split
        · next hc =>
          have hz : g.constant = 0 ↔ f.eval W.int = n := by
            rw [← eval_const hc W.int, he]; omega
          simp only [hz]
          split
          · exact .yes .nil
          · rfl
        · have hz : decide (g.eval W.int = 0) = decide (f.eval W.int = n) := by
            rw [he]; exact decide_eq_decide.mpr (by omega)
          refine ⟨by simpa [Formula.Fix] using hgf, ?_, ?_⟩
          · simp only [allTrue, List.all_cons, List.all_nil, Bool.and_true, Formula.eval, hz,
              decide_eq_true_eq]
            intro h; exact ⟨[], by simp [h], .nil⟩
          · simp only [allTrue, List.all_cons, List.all_nil, Bool.and_true, Formula.eval, hz,
              decide_eq_false_iff_not]
            intro h; simp [h]
      · simp at hm
    · simp at hm
  | .bool b, s, v, m, h, hd, hm => by
    have hd := h.head hd
    simp only [Pat.symRun] at hm
    split at hm
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      subst hm; subst hd; exact bool_of
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      obtain ⟨rfl, -⟩ := hd
      subst hm; exact bool_of (c := true)
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      obtain ⟨rfl, -⟩ := hd
      subst hm; exact bool_of (c := false)
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      obtain ⟨rfl, hid⟩ := hd
      exact atom_of h hid hm
    · next hs =>
      rw [hs] at hd
      simp only [Den] at hd
      obtain ⟨hid, hv, ht⟩ := hd
      cases v <;> simp only [HasTy] at ht
      have := atom_of (P := P) (k := k) h hid hm
      simp only [Pat.run]
      simpa [World.bool, hv] using this
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      subst hm; exact one_of hd
    · simp at hm
  | .con c ps, s, v, m, h, hd, hm => by
    have hd := h.head hd
    simp only [Pat.symRun] at hm
    split at hm
    · next hs =>
      rw [hs] at hd
      cases v <;> simp only [Den] at hd
      next vs _ us =>
      obtain ⟨rfl, hd⟩ := hd
      simp only [Pat.run]
      split at hm
      · split at hm
        · next hc =>
          rw [ite_eq_left hc]
          split at hm
          · exact symRuns_sound ps h hd hm
          · simp at hm
        · next hc =>
          rw [ite_eq_right hc]
          simp only [Except.ok.injEq] at hm
          subst hm; rfl
      · simp at hm
    · next hs =>
      rw [hs] at hd
      simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      subst hm; exact ⟨hd.1, hd.2.1 ▸ hd.2.2⟩
    · next hs =>
      rw [hs] at hd
      simp only [Den] at hd
      simp only [Except.ok.injEq] at hm
      subst hm; exact ⟨hd.1, hd.2.1 ▸ hd.2.2⟩
    · simp at hm
theorem symRuns_sound : (ps : List Pat) → {ss : List Sym} → {vs : List Val} → {m : Match} →
    Knows P W st → Dens P W k ss vs → Pat.symRuns st ps ss = .ok m →
    m.Of P W k (Pat.runs ps vs)
  | [], [], vs, m, _, hd, hm => by
    simp only [Pat.symRuns, Except.ok.injEq] at hm
    subst hm
    cases vs <;> simp only [Dens] at hd
    exact .yes .nil
  | p :: ps, s :: ss, vs, m, h, hd, hm => by
    cases vs <;> simp only [Dens] at hd
    simp only [Pat.symRuns] at hm
    obtain ⟨m₁, h1, hm'⟩ := bind_ok hm
    clear hm
    have h1 := symRun_sound p h hd.1 h1
    cases m₁ with
    | no =>
      simp only [Except.ok.injEq] at hm'
      subst hm'
      simp only [Match.Of] at h1 ⊢
      simp only [Pat.runs, h1]
    | split on =>
      simp only [Except.ok.injEq] at hm'
      subst hm'
      cases on <;> exact h1
    | yes xs cs =>
      obtain ⟨m₂, h2, hm⟩ := bind_ok hm'
      clear hm'
      have h2 := symRuns_sound ps h hd.2 h2
      obtain ⟨hfix, hyes, hno⟩ := h1
      cases m₂ with
      | no =>
        simp only [Except.ok.injEq] at hm
        subst hm
        simp only [Match.Of] at h2 ⊢
        cases hc : allTrue W cs with
        | true => obtain ⟨bs, hbs, -⟩ := hyes hc; simp only [Pat.runs, hbs, h2]
        | false => simp only [Pat.runs, hno hc]
      | split on =>
        simp only [Except.ok.injEq] at hm
        subst hm
        cases on <;> exact h2
      | yes ys ds =>
        simp only [Except.ok.injEq] at hm
        subst hm
        obtain ⟨hfix', hyes', hno'⟩ := h2
        refine ⟨fun f hf => (List.mem_append.mp hf).elim (hfix f) (hfix' f), ?_, ?_⟩
        · rw [allTrue_append, Bool.and_eq_true]
          rintro ⟨hc, hc'⟩
          obtain ⟨bs, hbs, hd1⟩ := hyes hc
          obtain ⟨bs', hbs', hd2⟩ := hyes' hc'
          exact ⟨bs ++ bs', by simp only [Pat.runs, hbs, hbs'], hd1.append hd2⟩
        · rw [allTrue_append]
          intro hc
          cases hc1 : allTrue W cs with
          | false => simp only [Pat.runs, hno hc1]
          | true =>
            obtain ⟨bs, hbs, -⟩ := hyes hc1
            simp only [hc1, Bool.true_and] at hc
            simp only [Pat.runs, hbs, hno' hc]
  | [], _ :: _, _, _, _, _, hm | _ :: _, [], _, _, _, _, hm => by simp [Pat.symRuns] at hm
end

theorem foldl_and : {conds : List Formula} → {f : Formula} → {b : Bool} → f.Is W b →
    (∀ c ∈ conds, c.Fix W) → (conds.foldl Formula.mkAnd f).Is W (b && allTrue W conds)
  | [], _, _, h, _ => by simpa [allTrue] using h
  | c :: cs, f, b, h, hall => by
    have := foldl_and (conds := cs) (h.mkAnd ⟨rfl, hall c (by simp)⟩)
      fun d hd => hall d (by simp [hd])
    simpa [allTrue, Bool.and_assoc] using this

theorem conj_sound {conds : List Formula} (hall : ∀ c ∈ conds, c.Fix W) :
    match conj conds with
    | none => allTrue W conds = true
    | some f => f.Is W (allTrue W conds) := by
  cases conds with
  | nil => rfl
  | cons c cs =>
    have := foldl_and (conds := cs) (f := c) (W := W) ⟨rfl, hall c (by simp)⟩
      fun d hd => hall d (by simp [hd])
    simpa [conj, allTrue] using this

end Flick.Contract
