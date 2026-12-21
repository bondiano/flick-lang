import Formal.Lemma3

/-!
# Regions not yet created

A typing derivation may name a run-time region before it exists: the type of a
hole is chosen by the derivation. `kill n` sends every region `≥ n` to `Unit`, so a
derivation renamed by it names only regions that exist (`Young`-free). A term
writes only regions that exist (`Tm.Below`), so `kill n` fits it, and L3 carries
the renaming through the whole derivation (`Refill`). A new scope then gets a region
no type of the derivation mentions, a new cell a type without regions created
later (L6), and the facts of a scope hold of the order of creation (`Facts.age`).
-/

namespace Flick

variable {S : Sig}

/-- Age facts depend only on reachability, which congruence preserves. -/
@[simp] theorem Facts.age_close {C : Caps} {s : Ty} :
    Facts.age.close C s ↔ Facts.age C s := by
  constructor
  · rintro ⟨s₀, hs, he⟩ q p hq hp
    rw [← he.reach] at hp
    exact hs q p hq hp
  · intro h; exact ⟨s, h, .refl⟩

/-- Send every run-time region `≥ n` to `Unit`; `o` stays. -/
def kill (n : Nat) : Atom → Ty
  | .v i => .tvar i
  | .r p => if p < n then .rg p else .base .unit
  | .o => Atom.o.ty

theorem substTy_kill (n : Nat) (b : Atom) : b.substTy (kill n) = kill n b := by
  cases b <;> rfl

/-- A type that names no run-time region `≥ n`. -/
def Ty.YF (n : Nat) (t : Ty) : Prop := t.substT (kill n) = t

/-- A term writes only regions `< n`. -/
def Tm.Below (n : Nat) (e : Tm) : Prop := ∀ p, e.Has (.rgn p) → p < n

theorem kill_reach {n : Nat} {b a : Atom} (h : (b.substTy (kill n)).reach a) :
    a = b ∧ ∀ p, a = .r p → p < n := by
  rw [substTy_kill] at h
  cases b with
  | v i => simp [kill] at h; subst h; simp
  | r q =>
    simp only [kill] at h
    split at h
    · simp at h; subst h; exact ⟨rfl, fun p hp => by cases hp; assumption⟩
    · simp [Ty.reach, Caps.none] at h
  | o => simp [kill] at h; subst h; exact ⟨rfl, fun p hp => by cases hp⟩

theorem kill_atom (n : Nat) (b a : Atom) (h : (b.substTy (kill n)).reach a) :
    b.substTy (kill n) = a.ty := by
  obtain ⟨rfl, -⟩ := kill_reach h
  rw [substTy_kill] at h ⊢
  cases a with
  | v i => rfl
  | r q =>
    by_cases hq : q < n
    · simp [kill, hq, Atom.ty]
    · simp [kill, hq, Ty.reach, Caps.none] at h
  | o => rfl

theorem kill_noNames (n : Nat) : NoNames (kill n) := by
  intro b N c hb
  cases b with
  | v i => simp [Atom.substRow, kill, Ty.asRow_tvar] at hb
  | r q =>
    simp only [Atom.substRow, kill] at hb
    split at hb <;> simp [Ty.asRow, Row.ofCaps] at hb
  | o => simp [Atom.substRow] at hb

/-- `kill n` sends a row variable to itself or to nothing. -/
theorem kill_asRow {n : Nat} {b : Atom} {x : Elem} (h : b.substRow (kill n) x) :
    x = .rv b fun _ => False := by
  cases b with
  | v i => simpa [Atom.substRow, kill, Ty.asRow_tvar] using h
  | r q =>
    simp only [Atom.substRow, kill] at h
    split at h
    · simpa [Ty.asRow_rg] using h
    · cases x <;> simp [Ty.asRow, Row.ofCaps, Ty.reach, Caps.none] at h
  | o => simpa [Atom.substRow] using h

theorem Fits.kill {n : Nat} {e : Tm} (h : e.Below n) : Fits (kill n) e :=
  ⟨fun p hp => by simp [Flick.kill, h p hp], fun _ b _ hb => (kill_reach hb).1.symm,
    fun _ b a hb => kill_atom n b a hb, fun _ => kill_noNames n⟩

theorem Ty.reach_kill {n : Nat} {t : Ty} {p : Nat} (h : (t.substT (kill n)).reach (.r p)) : p < n := by
  obtain ⟨b, _, hb⟩ := (Ty.reach_substT _ _ _).mp h
  exact (kill_reach hb).2 p rfl

theorem kill_kill (n : Nat) (a : Atom) : (kill n a).substT (kill n) = kill n a := by
  cases a with
  | v i => rfl
  | r p => by_cases h : p < n <;> simp [kill, h, Ty.substT]
  | o => simp [kill]

theorem Ty.yf_kill (n : Nat) (t : Ty) : (t.substT (kill n)).YF n := by
  simp only [Ty.YF, Ty.substT_comp]; exact Ty.substT_congr (kill_kill n)

theorem Ty.YF.reach {n : Nat} {t : Ty} {p : Nat} (h : t.YF n) (ht : t.reach (.r p)) : p < n := by
  rw [← h] at ht; exact Ty.reach_kill ht

theorem Facts.age_kill (n : Nat) : Entails (Facts.age.substT (kill n)) Facts.age := by
  apply Entails.of_facts
  rintro C s ⟨C₀, s₀, h₀, rfl, rfl⟩
  apply Outl.fact
  intro q p hq hp
  obtain ⟨b, hb, hb'⟩ := hq
  obtain ⟨b', hb'', hp'⟩ := (Ty.reach_substT _ _ _).mp hp
  obtain ⟨rfl, _⟩ := kill_reach hb'
  obtain ⟨rfl, _⟩ := kill_reach hp'
  exact h₀ q p hb hb''

theorem Facts.age_up (k : Nat) : Entails (Facts.age.substT (shiftV k)) Facts.age := by
  apply Entails.of_facts
  rintro C s ⟨C₀, s₀, h₀, rfl, rfl⟩
  apply Outl.fact
  intro q p hq hp
  obtain ⟨b, hb, hb'⟩ := hq
  obtain ⟨b', hb'', hp'⟩ := (Ty.reach_substT _ _ _).mp hp
  cases b <;> simp [Atom.substTy, shiftV] at hb'
  cases b' <;> simp [Atom.substTy, shiftV] at hp'
  subst hb' hp'; exact h₀ _ _ hb hb''

end Flick
