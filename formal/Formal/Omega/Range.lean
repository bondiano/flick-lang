import Formal.Omega.Sound
import Formal.Refine.Arith

/-!
# Range obligations make Flick's `Int` the integers

A contract reasons over the integers; the program computes in signed 32 bits and wraps. The
bridge is one obligation per operation: each `+`, `-` and negation the body evaluates must
give a result in `[-2^31, 2^31 - 1]`, on its path. `verify` is that part of the contract
checker (`flick-core/src/logic/contract/verify/ops.rs`, body mode): it computes the linear
form of an expression in the order of evaluation, takes one range certificate per operation,
and answers with the failure Rust reports.

- `range_sound`: an accepted range certificate bounds the operation's result at every point
  of the path.
- `verify_sound`: every intermediate result of an accepted expression is in range, and the
  form has its value.
- `verify_wrapped`: so the wrapping arithmetic of `Formal/NumericPolicy.lean` computes it.
- `body_wrapped`: the same of a function's body, for all `Int` arguments that satisfy the
  facts its contract assumes. `never_accepted`: where one of them takes an intermediate
  result out of range, no certificate gets the body accepted.

`looks_right` shows why a check of the last result is not enough: `x + 1 - 1` wraps back to
`x` at every `x`, though `x + 1` is out of range at the largest one.

`let`, branches, calls and the budgets of steps and depth of the contract checker are not
here. A budget only refuses more.
-/

namespace Flick.Omega

open Flick.FixedWidth Flick.Refine

/-- What refuses an expression, as `ContractFailure` names it. -/
inductive Failure where
  /-- A form outside the domain (`FLICK-T082`). -/
  | refused
  /-- A certificate that is missing or does not check (`FLICK-T083`). -/
  | invalid
  /-- A coefficient outside `i128` (`FLICK-T084`). -/
  | exhausted
  deriving DecidableEq, Repr

inductive Leaf where
  /-- The denied fact or the path contradicts itself as written. -/
  | trivial
  | omega (proof : Proof)
  deriving DecidableEq, Repr

structure RangeCert where
  lower : Leaf
  upper : Leaf
  deriving DecidableEq, Repr

/-- What a path knows: linear facts over its integer variables, and values of its unknown
booleans. -/
structure Path where
  vars : Nat
  facts : List Linear
  bools : List (Nat × Bool) := []
  deriving DecidableEq, Repr

def Path.Holds (ρ : Nat → Int) (β : Nat → Bool) (path : Path) : Prop :=
  Sat ρ path.facts ∧ ∀ b ∈ path.bools, β b.1 = b.2

/-- One boolean with both values. -/
def twice : List (Nat × Bool) → Bool
  | [] => false
  | b :: rest => rest.any (fun c => c.1 == b.1 && c.2 != b.2) || twice rest

/-- A contradiction the path has as written. -/
def Path.absurd (path : Path) : Bool := path.facts.any Linear.absurd || twice path.bools

/-- Whether `leaf` shows that `denied` holds nowhere on the path. -/
def Path.refutes (maxIndex : Nat) (path : Path) (denied : Linear) : Leaf → Bool
  | .trivial => denied.absurd || path.absurd
  | .omega proof => check maxIndex (path.facts ++ [denied]) path.vars proof

/-- `f + k`, the terms as they are. -/
def Linear.addConst (f : Linear) (k : Int) : Option Linear := do
  some ⟨f.coeffs, ← i128 (f.constant + k)⟩

/-- `res < -2^31` and `res > 2^31 - 1`, as facts. -/
def outside (res : Linear) : Option (Linear × Linear) := do
  let n ← res.neg
  some (← n.addConst (-2147483648 - 1), ← res.addConst (-(2147483647 + 1)))

def Path.checkRange (maxIndex : Nat) (path : Path) (res : Linear) (cert : RangeCert) :
    Except Failure Unit :=
  match outside res with
  | none => .error .exhausted
  | some (low, high) =>
    if path.refutes maxIndex low cert.lower && path.refutes maxIndex high cert.upper then .ok ()
    else .error .invalid

/-- The `Int` expressions of the domain; `var x` is the `x`-th name in scope. -/
inductive Exp where
  | lit (n : Int)
  | var (x : Nat)
  | add (a b : Exp)
  | sub (a b : Exp)
  | neg (a : Exp)
  deriving DecidableEq, Repr

/-- The form of an operation's result, once `certs` starts with a proof of its range. -/
def Path.operation (maxIndex : Nat) (path : Path) :
    Option Linear → List RangeCert → Except Failure (Linear × List RangeCert)
  | none, _ => .error .exhausted
  | some _, [] => .error .invalid
  | some f, cert :: rest => do
    path.checkRange maxIndex f cert
    .ok (f, rest)

/-- The form of `e` where the names in scope have the forms `env`, and the certificates it
leaves to what is evaluated next. -/
def Path.verify (maxIndex : Nat) (path : Path) (env : List Linear) :
    Exp → List RangeCert → Except Failure (Linear × List RangeCert)
  | .lit n, certs =>
    if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (⟨[], n⟩, certs) else .error .refused
  | .var x, certs => match env[x]? with
    | some f => .ok (f, certs)
    | none => .error .refused
  | .add a b, certs => do
    let (f, certs) ← path.verify maxIndex env a certs
    let (g, certs) ← path.verify maxIndex env b certs
    path.operation maxIndex (Linear.combine [(f, 1), (g, 1)]) certs
  | .sub a b, certs => do
    let (f, certs) ← path.verify maxIndex env a certs
    let (g, certs) ← path.verify maxIndex env b certs
    path.operation maxIndex (do Linear.combine [(f, 1), (← g.neg, 1)]) certs
  | .neg a, certs => do
    let (f, certs) ← path.verify maxIndex env a certs
    path.operation maxIndex f.neg certs

/-- The value over the integers. -/
def Exp.exact (σ : Nat → Int) : Exp → Int
  | .lit n => n
  | .var x => σ x
  | .add a b => a.exact σ + b.exact σ
  | .sub a b => a.exact σ - b.exact σ
  | .neg a => -a.exact σ

/-- The value the program computes: each operation wraps to signed 32 bits. -/
def Exp.wrapped (σ : Nat → Int) : Exp → Int
  | .lit n => n
  | .var x => σ x
  | .add a b => int32Add (a.wrapped σ) (b.wrapped σ)
  | .sub a b => int32Sub (a.wrapped σ) (b.wrapped σ)
  | .neg a => wrap 32 true (-a.wrapped σ)

/-- Every value the evaluation meets is an `Int`. -/
def Exp.InRange (σ : Nat → Int) : Exp → Prop
  | .lit n => inRange 32 true n
  | .var x => inRange 32 true (σ x)
  | .add a b => a.InRange σ ∧ b.InRange σ ∧ inRange 32 true (a.exact σ + b.exact σ)
  | .sub a b => a.InRange σ ∧ b.InRange σ ∧ inRange 32 true (a.exact σ - b.exact σ)
  | .neg a => a.InRange σ ∧ inRange 32 true (-a.exact σ)

theorem inRange_iff {n : Int} : inRange 32 true n ↔ -2147483648 ≤ n ∧ n ≤ 2147483647 := by
  simp [inRange, int32_bounds]

/-- The wrap keeps a value exactly where it is in range. -/
theorem wrap_eq_iff {n : Int} : wrap 32 true n = n ↔ inRange 32 true n :=
  ⟨fun h => h ▸ wrap_inRange (by decide) true n, wrap_id (by decide) true⟩

/-- Where every value met is in range, wrapping changes none of them. -/
theorem Exp.wrapped_eq_exact {σ : Nat → Int} {e : Exp} (h : e.InRange σ) :
    e.wrapped σ = e.exact σ ∧ inRange 32 true (e.exact σ) := by
  induction e with
  | lit | var => exact ⟨rfl, h⟩
  | add a b iha ihb =>
    simp only [wrapped, exact, (iha h.1).1, (ihb h.2.1).1]
    exact ⟨int32Add_exact h.2.2, h.2.2⟩
  | sub a b iha ihb =>
    simp only [wrapped, exact, (iha h.1).1, (ihb h.2.1).1]
    exact ⟨int32Sub_exact h.2.2, h.2.2⟩
  | neg a iha =>
    simp only [wrapped, exact, (iha h.1).1]
    exact ⟨wrap_eq_iff.mpr h.2, h.2⟩

theorem absurd_sound {ρ : Nat → Int} {f : Linear} (h : f.absurd = true) : f.eval ρ < 0 := by
  simp only [Linear.absurd, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  simpa [Linear.eval, h.1, sum] using h.2

theorem twice_sound {β : Nat → Bool} {bools : List (Nat × Bool)} (h : twice bools = true) :
    ¬ ∀ b ∈ bools, β b.1 = b.2 := by
  induction bools with
  | nil => simp [twice] at h
  | cons b rest ih =>
    intro hall
    simp only [twice, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at h
    rcases h with ⟨c, hc, hsame, hne⟩ | h
    · exact hne (by rw [← hall c (by simp [hc]), hsame, hall b (by simp)])
    · exact ih h fun c hc => hall c (by simp [hc])

theorem Path.refutes_sound {maxIndex : Nat} {path : Path} {denied : Linear} {leaf : Leaf}
    {ρ : Nat → Int} {β : Nat → Bool} (h : path.refutes maxIndex denied leaf = true)
    (hp : path.Holds ρ β) : denied.eval ρ < 0 := by
  cases leaf with
  | trivial =>
    simp only [Path.refutes, Path.absurd, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨f, hf, h⟩ | h
    · exact absurd_sound h
    · have := hp.1 f hf
      have := absurd_sound (ρ := ρ) h
      omega
    · exact (twice_sound h hp.2).elim
  | omega proof =>
    refine Int.not_le.mp fun hge => check_sound h ρ fun f hf => ?_
    rcases List.mem_append.mp hf with hf | hf
    · exact hp.1 f hf
    · exact (List.mem_singleton.mp hf) ▸ hge

theorem addConst_eval {ρ : Nat → Int} {f g : Linear} {k : Int} (h : f.addConst k = some g) :
    g.eval ρ = f.eval ρ + k := by
  simp only [Linear.addConst, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨c, hc, rfl⟩ := h
  simp only [Linear.eval, i128_eq hc]
  omega

/-- An accepted range certificate: the result is an `Int` at every point of the path. -/
theorem range_sound {maxIndex : Nat} {path : Path} {res : Linear} {cert : RangeCert}
    {ρ : Nat → Int} {β : Nat → Bool} (h : path.checkRange maxIndex res cert = .ok ())
    (hp : path.Holds ρ β) : inRange 32 true (res.eval ρ) := by
  unfold Path.checkRange at h
  split at h
  · exact absurd h (by simp)
  · next low high hout =>
    split at h
    · next hboth =>
      simp only [Bool.and_eq_true] at hboth
      simp only [outside, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hout
      obtain ⟨n, hn, l, hl, u, hu, rfl, rfl⟩ := hout
      have h1 := Path.refutes_sound hboth.1 hp
      have h2 := Path.refutes_sound hboth.2 hp
      rw [addConst_eval hl, (neg_spec hn).1] at h1
      rw [addConst_eval hu] at h2
      exact inRange_iff.mpr (by omega)
    · exact absurd h (by simp)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- One more proved operation: its form, its range. -/
theorem operation_sound {maxIndex : Nat} {path : Path} {res : Option Linear} {f : Linear}
    {certs rest : List RangeCert} {ρ : Nat → Int} {β : Nat → Bool}
    (h : path.operation maxIndex res certs = .ok (f, rest)) (hp : path.Holds ρ β) :
    res = some f ∧ inRange 32 true (f.eval ρ) := by
  match res, certs with
  | none, _ => simp [Path.operation] at h
  | some _, [] => simp [Path.operation] at h
  | some g, cert :: certs =>
    obtain ⟨_, hc, h⟩ := bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨congrArg some h.1, h.1 ▸ range_sound hc hp⟩

theorem combine_two {ρ : Nat → Int} {f g r : Linear}
    (h : Linear.combine [(f, 1), (g, 1)] = some r) : r.eval ρ = f.eval ρ + g.eval ρ := by
  simp only [Linear.combine, List.foldlM_cons, List.foldlM_nil, Linear.addPart,
    Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.some.injEq,
    Option.pure_def] at h
  obtain ⟨_, ⟨_, ⟨-, -, t, ht, k, hk, c, hc, rfl⟩, _, ⟨-, -, t', ht', k', hk', c', hc', rfl⟩,
    rfl⟩, h⟩ := h
  have h1 := (mapCoeffs_spec (ρ := ρ) (k := 1) (fun a b hb => i128_eq hb) ht).1
  have h2 := (mapCoeffs_spec (ρ := ρ) (k := 1) (fun a b hb => i128_eq hb) ht').1
  rw [(new_spec (ρ := ρ) h).1]
  simp only [List.nil_append, sum_append, h1, h2, i128_eq hc, i128_eq hk, i128_eq hc',
    i128_eq hk', Linear.eval]
  omega

/-- **Every intermediate is in range.** `σ` gives the names in scope their values, which the
forms `env` have at the point `ρ` of the path. -/
theorem verify_sound {maxIndex : Nat} {path : Path} {env : List Linear} {e : Exp}
    {certs rest : List RangeCert} {f : Linear} {ρ σ : Nat → Int} {β : Nat → Bool}
    (h : path.verify maxIndex env e certs = .ok (f, rest)) (hp : path.Holds ρ β)
    (henv : ∀ x g, env[x]? = some g → g.eval ρ = σ x ∧ inRange 32 true (σ x)) :
    e.InRange σ ∧ f.eval ρ = e.exact σ := by
  induction e generalizing certs rest f with
  | lit n =>
    simp only [Path.verify] at h
    split at h
    · next hn =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨inRange_iff.mpr hn, by simp [← h.1, Linear.eval, sum, Exp.exact]⟩
    · exact absurd h (by simp)
  | var x =>
    simp only [Path.verify] at h
    split at h
    · next g hg =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨heval, hrange⟩ := henv x g hg
      exact ⟨hrange, h.1 ▸ heval⟩
    · exact absurd h (by simp)
  | add a b iha ihb =>
    obtain ⟨⟨fa, ca⟩, ha, h⟩ := bind_ok h
    obtain ⟨⟨fb, cb⟩, hb, h⟩ := bind_ok h
    obtain ⟨hra, hea⟩ := iha ha
    obtain ⟨hrb, heb⟩ := ihb hb
    obtain ⟨hres, hr⟩ := operation_sound h hp
    have heval := combine_two (ρ := ρ) hres
    rw [hea, heb] at heval
    exact ⟨⟨hra, hrb, heval ▸ hr⟩, heval⟩
  | sub a b iha ihb =>
    obtain ⟨⟨fa, ca⟩, ha, h⟩ := bind_ok h
    obtain ⟨⟨fb, cb⟩, hb, h⟩ := bind_ok h
    obtain ⟨hra, hea⟩ := iha ha
    obtain ⟨hrb, heb⟩ := ihb hb
    obtain ⟨hres, hr⟩ := operation_sound h hp
    obtain ⟨n, hn, hres⟩ := Option.bind_eq_some_iff.mp hres
    have heval := combine_two (ρ := ρ) hres
    rw [hea, (neg_spec hn).1, heb, ← Int.sub_eq_add_neg] at heval
    exact ⟨⟨hra, hrb, heval ▸ hr⟩, heval⟩
  | neg a iha =>
    obtain ⟨⟨fa, ca⟩, ha, h⟩ := bind_ok h
    obtain ⟨hra, hea⟩ := iha ha
    obtain ⟨hres, hr⟩ := operation_sound h hp
    have heval := (neg_spec (ρ := ρ) hres).1
    rw [hea] at heval
    exact ⟨⟨hra, heval ▸ hr⟩, heval⟩

/-- **The bridge.** What the program computes in wrapping 32-bit arithmetic is the value the
contract reasons about, and it is an `Int`. -/
theorem verify_wrapped {maxIndex : Nat} {path : Path} {env : List Linear} {e : Exp}
    {certs rest : List RangeCert} {f : Linear} {ρ σ : Nat → Int} {β : Nat → Bool}
    (h : path.verify maxIndex env e certs = .ok (f, rest)) (hp : path.Holds ρ β)
    (henv : ∀ x g, env[x]? = some g → g.eval ρ = σ x ∧ inRange 32 true (σ x)) :
    e.wrapped σ = f.eval ρ ∧ inRange 32 true (f.eval ρ) := by
  obtain ⟨hr, heval⟩ := verify_sound h hp henv
  rw [heval]
  exact Exp.wrapped_eq_exact hr

/-! ## The body of a function -/

/-- An `Int` parameter is a fresh variable with two facts. -/
def bounds (x : Nat) : List Linear := [⟨[(x, 1)], 2147483648⟩, ⟨[(x, -1)], 2147483647⟩]

/-- The path at the start of a body with `n` parameters, after what the contract assumes. -/
def start (n : Nat) (assumed : List Linear) : Path where
  vars := n
  facts := (List.range n).flatMap bounds ++ assumed

/-- The forms of `n` parameters. -/
def names (n : Nat) : List Linear := (List.range n).map fun x => ⟨[(x, 1)], 0⟩

theorem body_sound {maxIndex n : Nat} {assumed : List Linear} {e : Exp}
    {certs rest : List RangeCert} {f : Linear} {ρ : Nat → Int}
    (h : (start n assumed).verify maxIndex (names n) e certs = .ok (f, rest))
    (hargs : ∀ x < n, inRange 32 true (ρ x)) (hassumed : Sat ρ assumed) : e.InRange ρ := by
  refine (verify_sound (ρ := ρ) (σ := ρ) (β := fun _ => true) h ⟨fun g hg => ?_, by simp [start]⟩ ?_).1
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
      have hr := inRange_iff.mp (hargs x (List.mem_range.mp hx))
      simp only [bounds, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [Linear.eval, sum] <;> omega
    · exact hassumed g hg
  · intro x g hg
    simp only [names, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff,
      List.length_range, List.getElem_range] at hg
    obtain ⟨_, ⟨hx, rfl⟩, rfl⟩ := hg
    exact ⟨by simp [Linear.eval, sum], hargs _ hx⟩

/-- For every `Int` arguments that satisfy the assumed facts, the program computes the value
over the integers, and it is an `Int`. -/
theorem body_wrapped {maxIndex n : Nat} {assumed : List Linear} {e : Exp}
    {certs rest : List RangeCert} {f : Linear}
    (h : (start n assumed).verify maxIndex (names n) e certs = .ok (f, rest)) (ρ : Nat → Int)
    (hargs : ∀ x < n, inRange 32 true (ρ x)) (hassumed : Sat ρ assumed) :
    e.wrapped ρ = e.exact ρ ∧ inRange 32 true (e.exact ρ) :=
  Exp.wrapped_eq_exact (body_sound h hargs hassumed)

theorem never_accepted {maxIndex n : Nat} {assumed : List Linear} {e : Exp} (ρ : Nat → Int)
    (hargs : ∀ x < n, inRange 32 true (ρ x)) (hassumed : Sat ρ assumed) (he : ¬ e.InRange ρ)
    (certs rest : List RangeCert) (f : Linear) :
    (start n assumed).verify maxIndex (names n) e certs ≠ .ok (f, rest) :=
  fun h => he (body_sound h hargs hassumed)

/-- `x + 1 - 1` wraps back to `x` at every `Int`, also where `x + 1` is none. -/
theorem looks_right {σ : Nat → Int} (h : inRange 32 true (σ 0)) :
    (Exp.sub (.add (.var 0) (.lit 1)) (.lit 1)).wrapped σ = σ 0 := by
  rw [inRange_iff] at h
  simp only [Exp.wrapped, int32Add, int32Sub, wrap, ↓reduceIte,
    show (2 : Int) ^ 32 = 4294967296 by decide, show (2 : Int) ^ (32 - 1) = 2147483648 by decide]
  split <;> split <;> omega

/-! ## Deciding an instance -/

instance (w : Nat) (signed : Bool) (n : Int) : Decidable (inRange w signed n) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ρ : Nat → Int) (facts : List Linear) : Decidable (Sat ρ facts) :=
  inferInstanceAs (Decidable (∀ f ∈ facts, 0 ≤ f.eval ρ))

instance Exp.decInRange (σ : Nat → Int) : (e : Exp) → Decidable (e.InRange σ)
  | .lit _ | .var _ => inferInstanceAs (Decidable (inRange ..))
  | .add a b | .sub a b =>
    have := decInRange σ a
    have := decInRange σ b
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .neg a =>
    have := decInRange σ a
    inferInstanceAs (Decidable (_ ∧ _))

end Flick.Omega
