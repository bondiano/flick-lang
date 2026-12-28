import Formal.LocalControl
import Formal.FixedWidth
import Formal.Refine.Bounds
import Formal.Refine.Arith
import Formal.Refine.Store

/-!
# Inductive Loop Invariants and Proven List Reads (`docs/formal/refinements.md` §10, `#2762`)

Formalizes the abstract loop-invariant proof rule for `List.get_proven` inside structured
loops over signed 32-bit `Int` locals and immutable lists:

- `BackEdge` and `ReachableHeader`: models only normal completion and matching `continue_`
  as header back-edges; `break_`, outer exits, and `raised` contribute no back-edge.
- `reachable_header_preserves` and `reachable_proven_read`: entry establishment + back-edge
  preservation imply that every guarded read at every reachable iteration stays in bounds.
- `binary_search_reads_proven` and `binary_search_never_out_of_reach`: applies the rule to
  Binary Search (`0 ≤ low ≤ high ≤ xs.length ≤ 2147483647`, `low + (high - low) / 2`) for
  any list and any element decision oracle (independent of sortedness or target).
- `non_strict_guard_counterexample` and `broken_continue_counterexample`: witnesses that
  weakening `low ≥ high` to `low > high` or writing `low = -1; continue` breaks the proof.

Scope boundary: these theorems prove the abstract loop and fixed-width arithmetic model
under the length assumption `(xs.length : Int) ≤ maxVal 32 true` (`#2622`); they do not
certify the Rust compiler (`flick-core`) or the JS, Go, or VM runtimes.
-/

namespace Flick.Refine

open Flick.LocalControl
open Flick.FixedWidth

/-- A single back-edge from header state `s` to next header state `s'`: normal completion
of the loop body or `continue_` targeting `lbl`. Exiting via `break_`, an outer `continue_`,
or `raised` does not re-enter the header. -/
def BackEdge {ι σ β ε : Type} (lbl : ι) (body : σ → LabeledCompletion ι σ Unit β ε)
    (s s' : σ) : Prop :=
  (∃ u, body s = .normal u s') ∨ body s = .continue_ lbl s'

/-- Header states reachable after `k` iterations starting from `s₀`. -/
inductive ReachableHeader {ι σ β ε : Type} (lbl : ι)
    (body : σ → LabeledCompletion ι σ Unit β ε) (s₀ : σ) : Nat → σ → Prop where
  | zero : ReachableHeader lbl body s₀ 0 s₀
  | step {k s s'} :
      ReachableHeader lbl body s₀ k s →
      BackEdge lbl body s s' →
      ReachableHeader lbl body s₀ (k + 1) s'

/-- **Inductive loop-header preservation.** An invariant established at entry and preserved
by every back-edge (`normal` fallthrough or matching `continue_`) holds at every reachable
header state, regardless of what exiting `break_` or `raised` paths do. -/
theorem reachable_header_preserves {ι σ β ε : Type} (lbl : ι)
    (body : σ → LabeledCompletion ι σ Unit β ε) (I : σ → Prop) (s₀ : σ)
    (hEntry : I s₀)
    (hBack : ∀ s s', I s → BackEdge lbl body s s' → I s') :
    ∀ k s, ReachableHeader lbl body s₀ k s → I s := by
  intro k s hReach
  induction hReach with
  | zero => exact hEntry
  | step _ hEdge ih => exact hBack _ _ ih hEdge

/-- **Proven read inside a loop.** When an inductive invariant `I` together with a path guard
`G` establishes `0 ≤ idx s < xs.length`, every reachable iteration where `G` holds finds an
element in `xs`. -/
theorem reachable_proven_read {ι σ β γ ε : Type} (lbl : ι)
    (body : σ → LabeledCompletion ι σ Unit β ε) (I G : σ → Prop) (s₀ : σ)
    (xs : List γ) (idx : σ → Int)
    (hEntry : I s₀)
    (hBack : ∀ s s', I s → BackEdge lbl body s s' → I s')
    (hRead : ∀ s, I s → G s → 0 ≤ idx s ∧ idx s < (xs.length : Int)) :
    ∀ k s, ReachableHeader lbl body s₀ k s → G s → ∃ x, xs[(idx s).toNat]? = some x := by
  intro k s hReach hG
  have hI : I s := reachable_header_preserves lbl body I s₀ hEntry hBack k s hReach
  have ⟨h0, hlt⟩ := hRead s hI hG
  exact ⟨xs[(idx s).toNat]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-! ## Binary Search Invariant and Proven Midpoint Read -/

/-- Mutable `(low, high)` loop state of Binary Search. -/
abbrev BSState := Int × Int

/-- Binary Search loop-header invariant for a collection of length `n`. -/
def BSInv (n : Int) : BSState → Prop
  | (low, high) => 0 ≤ low ∧ low ≤ high ∧ high ≤ n

/-- One iteration of Binary Search parameterized by an arbitrary element oracle `decide`
(`none` = found, `some true` = search right `low = middle + 1`, `some false` = search left
`high = middle`) and `useCont` (whether updates return via `continue_ lbl` or normal
fallthrough). Does not depend on list ordering or the search target. -/
def bsBody {ι β : Type} (lbl : ι) (xs : List β) (cmp : β → Option Bool) (useCont : Bool)
    (s : BSState) : LabeledCompletion ι BSState Unit (Option Int) Unit :=
  let (low, high) := s
  (if low ≥ high then
    (.break_ lbl none s : LabeledCompletion ι BSState Unit (Option Int) Unit)
  else
    .normal () s).bind fun _ _ =>
    let mid := safeMidpoint low high
    match xs[mid.toNat]? with
    | none => .raised () s
    | some v =>
      match cmp v with
      | none => .break_ lbl (some mid) s
      | some true =>
        let s' := (int32Add mid 1, high)
        if useCont then .continue_ lbl s' else .normal () s'
      | some false =>
        let s' := (low, mid)
        if useCont then .continue_ lbl s' else .normal () s'

/-- Entry obligation: `low = 0, high = n` satisfies `BSInv n` for any `0 ≤ n`. -/
theorem bsInit_inv {n : Int} (hn : 0 ≤ n) : BSInv n (0, n) :=
  ⟨by omega, hn, by omega⟩

/-- Back-edge obligation: every `normal` fallthrough or `continue_ lbl` back-edge of `bsBody`
preserves `BSInv n` under the signed 32-bit length bound `n ≤ maxVal 32 true`. -/
theorem bsBody_backEdge_preserves {ι β : Type} (lbl : ι) (xs : List β)
    (cmp : β → Option Bool) (useCont : Bool) {n : Int}
    (hlen : (xs.length : Int) = n) (hn : n ≤ maxVal 32 true) :
    ∀ s s', BSInv n s → BackEdge lbl (bsBody lbl xs cmp useCont) s s' → BSInv n s' := by
  intro ⟨low, high⟩ s' ⟨hlow0, hle, hhigh⟩ hEdge
  by_cases hge : low ≥ high
  · simp only [bsBody, hge, ↓reduceIte, LabeledCompletion.bind_break, BackEdge] at hEdge
    rcases hEdge with ⟨_, h⟩ | h <;> cases h
  · have hlt : low < high := by omega
    have hmid := safeMidpoint_bounds hlow0 hlt hhigh hn
    obtain ⟨_, _, _, _, hlow_mid, hmid_high, _, _, hnext0, hnext_high⟩ := hmid
    have hget : xs[(safeMidpoint low high).toNat]? = some (xs[(safeMidpoint low high).toNat]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    simp only [BackEdge, bsBody, hge, ↓reduceIte, LabeledCompletion.bind_normal, hget] at hEdge
    cases hcmp : cmp (xs[(safeMidpoint low high).toNat]'(by omega)) with
    | none =>
      simp only [hcmp] at hEdge
      rcases hEdge with ⟨_, h⟩ | h <;> cases h
    | some goRight =>
      cases goRight with
      | true =>
        simp only [hcmp] at hEdge
        cases useCont <;> simp only [↓reduceIte, Bool.false_eq_true] at hEdge
        · rcases hEdge with ⟨_, h⟩ | h
          · cases h; exact ⟨hnext0, hnext_high, hhigh⟩
          · cases h
        · rcases hEdge with ⟨_, h⟩ | h
          · cases h
          · cases h; exact ⟨hnext0, hnext_high, hhigh⟩
      | false =>
        simp only [hcmp] at hEdge
        cases useCont <;> simp only [↓reduceIte, Bool.false_eq_true] at hEdge
        · rcases hEdge with ⟨_, h⟩ | h
          · cases h; exact ⟨hlow0, hlow_mid, by omega⟩
          · cases h
        · rcases hEdge with ⟨_, h⟩ | h
          · cases h
          · cases h; exact ⟨hlow0, hlow_mid, by omega⟩

/-- **Binary Search proven reads.** Starting from `(0, xs.length)`, at every reachable header
state where `¬(low ≥ high)`, `safeMidpoint low high` is a valid index of `xs`. -/
theorem binary_search_reads_proven {ι β : Type} (lbl : ι) (xs : List β)
    (cmp : β → Option Bool) (useCont : Bool)
    (hn : (xs.length : Int) ≤ maxVal 32 true) :
    ∀ k s, ReachableHeader lbl (bsBody lbl xs cmp useCont) (0, (xs.length : Int)) k s →
      ¬(s.1 ≥ s.2) →
      ∃ x, xs[(safeMidpoint s.1 s.2).toNat]? = some x := by
  refine reachable_proven_read lbl (bsBody lbl xs cmp useCont) (BSInv (xs.length : Int))
    (fun s => ¬(s.1 ≥ s.2)) (0, (xs.length : Int)) xs (fun s => safeMidpoint s.1 s.2)
    (bsInit_inv (Int.natCast_nonneg xs.length))
    (bsBody_backEdge_preserves lbl xs cmp useCont rfl hn) ?_
  intro ⟨low, high⟩ ⟨hlow0, _, hhigh⟩ hnotge
  dsimp only at hnotge ⊢
  have hlt : low < high := by omega
  have hmid := safeMidpoint_bounds hlow0 hlt hhigh hn
  obtain ⟨_, _, _, _, hlow_mid, hmid_high, _, _, _, _⟩ := hmid
  exact ⟨by omega, by omega⟩

/-- **Absence of out-of-reach failures.** At every reachable header state of Binary Search,
`bsBody` never raises the out-of-bounds error (`.raised () _`). -/
theorem binary_search_never_out_of_reach {ι β : Type} (lbl : ι) (xs : List β)
    (cmp : β → Option Bool) (useCont : Bool)
    (hn : (xs.length : Int) ≤ maxVal 32 true) :
    ∀ k s s', ReachableHeader lbl (bsBody lbl xs cmp useCont) (0, (xs.length : Int)) k s →
      bsBody lbl xs cmp useCont s ≠ .raised () s' := by
  intro k ⟨low, high⟩ s' hReach hRaised
  by_cases hge : low ≥ high
  · simp [bsBody, hge] at hRaised
  · obtain ⟨x, hx⟩ := binary_search_reads_proven lbl xs cmp useCont hn k (low, high) hReach hge
    dsimp only at hx
    simp only [bsBody, hge, ↓reduceIte, LabeledCompletion.bind_normal, hx] at hRaised
    cases hcmp : cmp x with
    | none => simp [hcmp] at hRaised
    | some goRight =>
      cases goRight <;> cases useCont <;> simp [hcmp] at hRaised

/-! ## Counterexamples -/

/-- Counterexample: replacing `low ≥ high` with non-strict `low > high` lets the valid entry
state `(0, 0)` on `xs = []` reach `xs[safeMidpoint 0 0]? = none`. -/
theorem non_strict_guard_counterexample :
    let xs : List Int := []
    BSInv (xs.length : Int) (0, 0) ∧
    ¬((0 : Int) > 0) ∧
    xs[(safeMidpoint 0 0).toNat]? = none := by
  refine ⟨⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  decide

/-- Counterexample: an unchecked `low = -1; continue` back-edge breaks `BSInv` on iteration 1. -/
theorem broken_continue_counterexample (lbl : Nat) (n : Int) (hn : 0 ≤ n) :
    let badBody : BSState → LabeledCompletion Nat BSState Unit (Option Int) Unit :=
      fun (_, high) => .continue_ lbl (-1, high)
    BSInv n (0, n) ∧
    ReachableHeader lbl badBody (0, n) 1 (-1, n) ∧
    ¬BSInv n (-1, n) := by
  refine ⟨bsInit_inv hn, ?_, ?_⟩
  · exact ReachableHeader.step ReachableHeader.zero (Or.inr rfl)
  · intro ⟨h0, _, _⟩
    omega

end Flick.Refine
