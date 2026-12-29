/-!
# The search for what a function reaches

A comparison of two revisions collects what a function reaches in a work list and stops at the
first name that differs (`Identity::same` in `flick-core/src/project/comparison/identity.rs`). A
name it has met is not looked at again, so a definition that reaches itself ends the search, and
is compared with itself taken as the same.
-/

namespace Flick.Contract

/-- `compare k` is what `k` reads where both revisions have the same under it, and `none` where
they differ. `pending` is still to be compared, `seen` was met. -/
def sameFrom {κ : Type} [DecidableEq κ] (compare : κ → Option (List κ)) :
    Nat → List κ → List κ → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | fuel + 1, k :: pending, seen =>
    match compare k with
    | none => false
    | some reads =>
      let new := reads.filter (· ∉ seen)
      sameFrom compare fuel (new ++ pending) (new ++ seen)

/-- **What the search accepts is closed**: it holds `k`, each member of it is the same in both
revisions, and it has all that a member reads. -/
theorem sameFrom_closed {κ : Type} [DecidableEq κ] {compare : κ → Option (List κ)} {k : κ}
    {fuel : Nat} (h : sameFrom compare fuel [k] [k] = true) :
    ∃ S : κ → Prop, S k ∧ ∀ e, S e → ∃ reads, compare e = some reads ∧ ∀ r ∈ reads, S r := by
  suffices ∀ fuel pending seen, sameFrom compare fuel pending seen = true →
      (∀ e ∈ pending, e ∈ seen) →
      (∀ e ∈ seen, e ∈ pending ∨ ∃ reads, compare e = some reads ∧ ∀ r ∈ reads, r ∈ seen) →
      ∃ S : κ → Prop, (∀ e ∈ seen, S e) ∧
        ∀ e, S e → ∃ reads, compare e = some reads ∧ ∀ r ∈ reads, S r by
    obtain ⟨S, hk, hS⟩ := this fuel [k] [k] h (by simp) (by simp)
    exact ⟨S, hk k (by simp), hS⟩
  intro fuel
  induction fuel with
  | zero =>
    intro pending seen h _ hseen
    cases pending with
    | nil => exact ⟨(· ∈ seen), fun _ h => h, fun e he => (hseen e he).resolve_left (by simp)⟩
    | cons => simp [sameFrom] at h
  | succ fuel ih =>
    intro pending seen h hpend hseen
    cases pending with
    | nil => exact ⟨(· ∈ seen), fun _ h => h, fun e he => (hseen e he).resolve_left (by simp)⟩
    | cons k pending =>
      simp only [sameFrom] at h
      split at h
      · simp at h
      · next reads hk =>
        have hnew : ∀ r ∈ reads, r ∈ reads.filter (· ∉ seen) ++ seen := fun r hr => by
          by_cases h : r ∈ seen <;> simp [h, hr]
        obtain ⟨S, hS, hclosed⟩ := ih _ _ h
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact List.mem_append_left _ he
            · exact List.mem_append_right _ (hpend e (.tail _ he)))
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact .inl (List.mem_append_left _ he)
            · rcases hseen e he with he | ⟨rs, hrs, hr⟩
              · rcases List.mem_cons.mp he with rfl | he
                · exact .inr ⟨reads, hk, hnew⟩
                · exact .inl (List.mem_append_right _ he)
              · exact .inr ⟨rs, hrs, fun r h => List.mem_append_right _ (hr r h)⟩)
        exact ⟨S, fun e he => hS e (List.mem_append_right _ he), hclosed⟩

end Flick.Contract
