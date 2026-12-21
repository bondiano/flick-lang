/-!
# Sealed storage capabilities

Mechanization of how the checker derives `Send`, `Share` and `DeepImmutable`
from everything a value can reach: fields, constructor payloads and the
arguments of named types. The executable counterpart is
`flick-model/src/ownership/capabilities.rs`; `docs/formal/capabilities.md`
states the correspondence with the checker.

Types are storage shapes. A named type has parameters, its constructors list
field types over them, and an importer that cannot see the constructors reads
the contract its module published instead. The derivation `derive` mirrors
the checker: a recursive occurrence of the same type under the same class is
assumed while that type is unfolded, a type variable has what the signature's
givens imply, and the fuel stands for the checker's budgets (running out
fails, never succeeds).

This file defines the types, values, what each capability means of a value
(`Sendable`, `Shareable`, `Frozen`) and the derivation, and proves the
implications the checker uses between capabilities: `Shareable.sendable`,
`Frozen.sendable` and `Frozen.shareable_of_dup`. `Formal/CapabilitiesSound.lean`
proves the derivation sound.
-/
namespace Flick.Capabilities

/-- How a record slot may change. -/
inductive Slot where
  | plain
  | mutable
  | atomic
  deriving DecidableEq, Repr

/-- The three sealed capabilities. -/
inductive Cls where
  | send
  | share
  | frozen
  deriving DecidableEq, Repr

/-- What a signature may assume about a type variable. -/
inductive Given where
  | cls (c : Cls)
  | dup
  deriving DecidableEq, Repr

/-- Storage shapes. `comp` is a function or a computation, whose captures the
type does not show; `closed t` is one under the qualifier `^{}`, which rules
out storage only its owner may use, and whose captures are a value of `t`;
`cell` is a `Ref` or `Local` cell; a record or tuple is a
product of `field` slots; `owned` is an `Owned` record; `restricted` is a
value of an `affine` or `linear` type; `adt n args` is a named type. -/
inductive Ty where
  | scalar
  | comp
  | closed (t : Ty)
  | cell
  | unit
  | field (s : Slot) (t : Ty)
  | prod (a b : Ty)
  | owned (t : Ty)
  | restricted (t : Ty)
  | errRow (es : List Ty)
  | var (i : Nat)
  | adt (n : Nat) (args : List Ty)

mutual
def Ty.subst (σ : Nat → Ty) : Ty → Ty
  | .scalar => .scalar
  | .comp => .comp
  | .closed t => .closed (t.subst σ)
  | .cell => .cell
  | .unit => .unit
  | .field s t => .field s (t.subst σ)
  | .prod a b => .prod (a.subst σ) (b.subst σ)
  | .owned t => .owned (t.subst σ)
  | .restricted t => .restricted (t.subst σ)
  | .errRow es => .errRow (Ty.substList σ es)
  | .var i => σ i
  | .adt n args => .adt n (Ty.substList σ args)

def Ty.substList (σ : Nat → Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => t.subst σ :: Ty.substList σ ts
end

mutual
/-- Syntactic equality, for the assumptions of a derivation. -/
def Ty.beq : Ty → Ty → Bool
  | .scalar, .scalar | .comp, .comp | .cell, .cell | .unit, .unit => true
  | .field s t, .field s' t' => s == s' && t.beq t'
  | .prod a b, .prod a' b' => a.beq a' && b.beq b'
  | .owned t, .owned t' | .restricted t, .restricted t' | .closed t, .closed t' => t.beq t'
  | .errRow es, .errRow es' => Ty.beqList es es'
  | .var i, .var j => i == j
  | .adt n as, .adt m bs => n == m && Ty.beqList as bs
  | _, _ => false

def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Ty.beqList as bs
  | _, _ => false
end

mutual
theorem Ty.eq_of_beq : ∀ a b : Ty, a.beq b = true → a = b
  | .scalar, b, h | .comp, b, h | .cell, b, h | .unit, b, h => by
      cases b <;> simp_all [Ty.beq]
  | .field s t, b, h => by
      cases b <;> simp [Ty.beq] at h
      obtain ⟨rfl, h⟩ := h
      rw [Ty.eq_of_beq t _ h]
  | .prod a c, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [Ty.eq_of_beq a _ h.1, Ty.eq_of_beq c _ h.2]
  | .owned t, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [Ty.eq_of_beq t _ h]
  | .restricted t, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [Ty.eq_of_beq t _ h]
  | .closed t, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [Ty.eq_of_beq t _ h]
  | .errRow es, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [Ty.eq_of_beqList es _ h]
  | .var i, b, h => by
      cases b <;> simp [Ty.beq] at h
      rw [h]
  | .adt n as, b, h => by
      cases b <;> simp [Ty.beq] at h
      obtain ⟨rfl, h⟩ := h
      rw [Ty.eq_of_beqList as _ h]

theorem Ty.eq_of_beqList : ∀ as bs : List Ty, Ty.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp [Ty.beqList] at h
      rw [Ty.eq_of_beq a b h.1, Ty.eq_of_beqList as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqList] at h
end

mutual
theorem Ty.subst_comp (τ σ : Nat → Ty) :
    ∀ t : Ty, (t.subst τ).subst σ = t.subst (fun i => (τ i).subst σ)
  | .scalar | .comp | .cell | .unit | .var _ => rfl
  | .field _ t | .owned t | .restricted t | .closed t => by simp [Ty.subst, Ty.subst_comp τ σ t]
  | .prod a b => by simp [Ty.subst, Ty.subst_comp τ σ a, Ty.subst_comp τ σ b]
  | .errRow es => by simp [Ty.subst, Ty.substList_comp τ σ es]
  | .adt _ args => by simp [Ty.subst, Ty.substList_comp τ σ args]

theorem Ty.substList_comp (τ σ : Nat → Ty) :
    ∀ ts : List Ty, Ty.substList σ (Ty.substList τ ts) = Ty.substList (fun i => (τ i).subst σ) ts
  | [] => rfl
  | t :: ts => by simp [Ty.substList, Ty.subst_comp τ σ t, Ty.substList_comp τ σ ts]
end

mutual
theorem Ty.subst_var : ∀ t : Ty, t.subst Ty.var = t
  | .scalar | .comp | .cell | .unit | .var _ => rfl
  | .field _ t | .owned t | .restricted t | .closed t => by simp [Ty.subst, Ty.subst_var t]
  | .prod a b => by simp [Ty.subst, Ty.subst_var a, Ty.subst_var b]
  | .errRow es => by simp [Ty.subst, Ty.substList_var es]
  | .adt _ args => by simp [Ty.subst, Ty.substList_var args]

theorem Ty.substList_var : ∀ ts : List Ty, Ty.substList Ty.var ts = ts
  | [] => rfl
  | t :: ts => by simp [Ty.substList, Ty.subst_var t, Ty.substList_var ts]
end

theorem Ty.substList_getElem? (σ : Nat → Ty) :
    ∀ (ts : List Ty) (i : Nat), (Ty.substList σ ts)[i]? = ts[i]?.map (Ty.subst σ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => by simp [Ty.substList, Ty.substList_getElem? σ ts i]

theorem Ty.substList_length (σ : Nat → Ty) : ∀ ts : List Ty, (Ty.substList σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Ty.substList, Ty.substList_length σ ts]

/-- The arguments of a named type as a substitution for its parameters. -/
def argsFn (args : List Ty) (i : Nat) : Ty := args[i]?.getD .unit

theorem argsFn_subst (σ : Nat → Ty) (args : List Ty) (i : Nat) :
    (argsFn args i).subst σ = argsFn (Ty.substList σ args) i := by
  unfold argsFn
  rw [Ty.substList_getElem?]
  cases args[i]? <;> rfl

/-- The parameters `var 0 … var (k - 1)` of a named type. -/
def params (k : Nat) : List Ty := (List.range k).map Ty.var

theorem params_getElem? (k i : Nat) : (params k)[i]? = if i < k then some (Ty.var i) else none := by
  unfold params
  by_cases h : i < k <;> simp [h]

/-- Values. A `resource` is a value of an `affine` or `linear` type; `closed v`
is code under `^{}` whose captures are `v`. -/
inductive Val where
  | scalar
  | comp
  | closed (v : Val)
  | cell
  | unit
  | field (s : Slot) (v : Val)
  | prod (a b : Val)
  | owned (v : Val)
  | resource (v : Val)
  | err (i : Nat) (v : Val)
  | ctor (j : Nat) (ws : List Val)

/-- Named types: the constructors of each, as field types over its
parameters, and the contract its module published for each class: what each
argument must have. -/
structure Env where
  ctors : Nat → List (List Ty)
  contract : Nat → Cls → Option (List Cls)

/-- Values of closed types. -/
inductive HasTy (E : Env) : Val → Ty → Prop
  | scalar : HasTy E .scalar .scalar
  | comp : HasTy E .comp .comp
  | closed {v t} : HasTy E v t → HasTy E (.closed v) (.closed t)
  | cell : HasTy E .cell .cell
  | unit : HasTy E .unit .unit
  | field {s v t} : HasTy E v t → HasTy E (.field s v) (.field s t)
  | prod {a b ta tb} : HasTy E a ta → HasTy E b tb → HasTy E (.prod a b) (.prod ta tb)
  | owned {v t} : HasTy E v t → HasTy E (.owned v) (.owned t)
  | restricted {v t} : HasTy E v t → HasTy E (.resource v) (.restricted t)
  | err {i v e es} : es[i]? = some e → HasTy E v e → HasTy E (.err i v) (.errRow es)
  | ctor {n j fs ws args} : (E.ctors n)[j]? = some fs → ws.length = fs.length →
      (∀ (k : Nat) (w : Val) (f : Ty), ws[k]? = some w → fs[k]? = some f →
        HasTy E w (f.subst (argsFn args))) →
      HasTy E (.ctor j ws) (.adt n args)

/-! ## What a value reaches -/

/-- `DeepImmutable`: nothing reachable is a cell, an owner, a computation (one
under `^{}` too) or a `mut` or `atomic` slot. -/
inductive Frozen : Val → Prop
  | scalar : Frozen .scalar
  | unit : Frozen .unit
  | field {v} : Frozen v → Frozen (.field .plain v)
  | prod {a b} : Frozen a → Frozen b → Frozen (.prod a b)
  | resource {v} : Frozen v → Frozen (.resource v)
  | err {i v} : Frozen v → Frozen (.err i v)
  | ctor {j ws} : (∀ w ∈ ws, Frozen w) → Frozen (.ctor j ws)

/-- `Share`: several owners may hold it at once. Nothing reachable is a cell,
an owner, a computation but one under `^{}`, a resource or a `mut` slot, and
each `atomic` slot holds a shareable value. -/
inductive Shareable : Val → Prop
  | scalar : Shareable .scalar
  | unit : Shareable .unit
  | plain {v} : Shareable v → Shareable (.field .plain v)
  | atomic {v} : Shareable v → Shareable (.field .atomic v)
  | prod {a b} : Shareable a → Shareable b → Shareable (.prod a b)
  | closed {v} : Shareable v → Shareable (.closed v)
  | err {i v} : Shareable v → Shareable (.err i v)
  | ctor {j ws} : (∀ w ∈ ws, Shareable w) → Shareable (.ctor j ws)

mutual
/-- `Send`: it may move to another owner. Nothing reachable is a cell or a
computation but one under `^{}`; a `mut` slot is reached only as a direct part of an owner, which
moves with it, and each `atomic` slot holds a shareable value. -/
inductive Sendable : Val → Prop
  | scalar : Sendable .scalar
  | unit : Sendable .unit
  | plain {v} : Sendable v → Sendable (.field .plain v)
  | atomic {v} : Shareable v → Sendable (.field .atomic v)
  | prod {a b} : Sendable a → Sendable b → Sendable (.prod a b)
  | owned {v} : OwnedSendable v → Sendable (.owned v)
  | resource {v} : Sendable v → Sendable (.resource v)
  | closed {v} : Sendable v → Sendable (.closed v)
  | err {i v} : Sendable v → Sendable (.err i v)
  | ctor {j ws} : (∀ w ∈ ws, Sendable w) → Sendable (.ctor j ws)

/-- The direct parts of an owner. -/
inductive OwnedSendable : Val → Prop
  | mutable {v} : Sendable v → OwnedSendable (.field .mutable v)
  | prod {a b} : OwnedSendable a → OwnedSendable b → OwnedSendable (.prod a b)
  | sendable {v} : Sendable v → OwnedSendable v
end

/-- `Dup`: nothing reachable is an owner or a resource. -/
inductive Duplicable : Val → Prop
  | scalar : Duplicable .scalar
  | comp : Duplicable .comp
  | closed {v} : Duplicable v → Duplicable (.closed v)
  | cell : Duplicable .cell
  | unit : Duplicable .unit
  | field {s v} : Duplicable v → Duplicable (.field s v)
  | prod {a b} : Duplicable a → Duplicable b → Duplicable (.prod a b)
  | err {i v} : Duplicable v → Duplicable (.err i v)
  | ctor {j ws} : (∀ w ∈ ws, Duplicable w) → Duplicable (.ctor j ws)

def Cls.Sem : Cls → Val → Prop
  | .send => Sendable
  | .share => Shareable
  | .frozen => Frozen

def Given.Sem : Given → Val → Prop
  | .cls c => c.Sem
  | .dup => Duplicable

/-- What a derivation proves: for the direct parts of an owner under `Send`,
`OwnedSendable`; otherwise the class itself. -/
def Target (c : Cls) (owned : Bool) (v : Val) : Prop :=
  if owned = true ∧ c = .send then OwnedSendable v else c.Sem v

theorem Shareable.sendable {v : Val} (h : Shareable v) : Sendable v := by
  induction h with
  | scalar => exact .scalar
  | unit => exact .unit
  | plain _ ih => exact .plain ih
  | atomic h _ => exact .atomic h
  | prod _ _ iha ihb => exact .prod iha ihb
  | closed _ ih => exact .closed ih
  | err _ ih => exact .err ih
  | ctor _ ih => exact .ctor ih

/-- Code is never `DeepImmutable`, under `^{}` or not. -/
theorem Frozen.not_code {v : Val} : ¬ Frozen .comp ∧ ¬ Frozen (.closed v) :=
  ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem Frozen.sendable {v : Val} (h : Frozen v) : Sendable v := by
  induction h with
  | scalar => exact .scalar
  | unit => exact .unit
  | field _ ih => exact .plain ih
  | prod _ _ iha ihb => exact .prod iha ihb
  | resource _ ih => exact .resource ih
  | err _ ih => exact .err ih
  | ctor _ ih => exact .ctor ih

theorem Frozen.shareable_of_dup {v : Val} (h : Frozen v) (hd : Duplicable v) : Shareable v := by
  induction h with
  | scalar => exact .scalar
  | unit => exact .unit
  | field _ ih => cases hd with | field hd => exact .plain (ih hd)
  | prod _ _ iha ihb => cases hd with | prod ha hb => exact .prod (iha ha) (ihb hb)
  | resource _ _ => cases hd
  | err _ ih => cases hd with | err hd => exact .err (ih hd)
  | ctor _ ih => cases hd with | ctor hd => exact .ctor fun w hw => ih w hw (hd w hw)

theorem Cls.sem_scalar : ∀ c : Cls, c.Sem .scalar
  | .send => .scalar
  | .share => .scalar
  | .frozen => .scalar

theorem Cls.sem_unit : ∀ c : Cls, c.Sem .unit
  | .send => .unit
  | .share => .unit
  | .frozen => .unit

theorem Cls.sem_ctor {j : Nat} {ws : List Val} :
    ∀ c : Cls, (∀ w ∈ ws, c.Sem w) → c.Sem (.ctor j ws)
  | .send, h => .ctor h
  | .share, h => .ctor h
  | .frozen, h => .ctor h

theorem target_false {c : Cls} {v : Val} : Target c false v ↔ c.Sem v := by
  simp [Target]

theorem target_of_sem {c : Cls} {owned : Bool} {v : Val} (h : c.Sem v) : Target c owned v := by
  unfold Target
  split
  · next hc => obtain ⟨_, rfl⟩ := hc; exact .sendable h
  · exact h

/-! ## The derivation -/

/-- What the givens of a type variable imply. -/
def implied (gs : List Given) : Cls → Bool
  | .send => gs.contains (.cls .send) || gs.contains (.cls .share) || gs.contains (.cls .frozen)
  | .share => gs.contains (.cls .share) || (gs.contains (.cls .frozen) && gs.contains .dup)
  | .frozen => gs.contains (.cls .frozen)

theorem implied_sound {gs : List Given} {c : Cls} {v : Val} (h : implied gs c = true)
    (hg : ∀ g ∈ gs, g.Sem v) : c.Sem v := by
  cases c with
  | send =>
    simp [implied] at h
    rcases h with (h | h) | h
    · exact hg _ h
    · exact (hg _ h : Shareable v).sendable
    · exact (hg _ h : Frozen v).sendable
  | share =>
    simp [implied] at h
    rcases h with h | ⟨hf, hd⟩
    · exact hg _ h
    · exact (hg _ hf : Frozen v).shareable_of_dup (hg _ hd)
  | frozen =>
    simp [implied] at h
    exact hg _ h

/-- Whether class `c` holds of `t`. `vis n` says whether the constructors of
`n` are visible here; `seen` holds the named types being unfolded, with the
class asked of each; `G i` the givens of `var i`; `owned` marks the direct
parts of an owner. -/
def derive (E : Env) (vis : Nat → Bool) :
    Nat → List (Ty × Cls) → (Nat → List Given) → Cls → Bool → Ty → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, seen, G, c, owned, t =>
    match t with
    | .scalar | .unit => true
    | .comp | .cell => false
    | .closed u => c != .frozen && derive E vis fuel seen G c false u
    | .field .plain u => derive E vis fuel seen G c false u
    | .field .mutable u => owned && c == .send && derive E vis fuel seen G .send false u
    | .field .atomic u => c != .frozen && derive E vis fuel seen G .share false u
    | .prod a b => derive E vis fuel seen G c owned a && derive E vis fuel seen G c owned b
    | .owned u => c == .send && derive E vis fuel seen G .send true u
    | .restricted u => c != .share && derive E vis fuel seen G c false u
    | .errRow es => es.all fun e => derive E vis fuel seen G c false e
    | .var i => implied (G i) c
    | .adt n args =>
      seen.any (fun e => e.1.beq (.adt n args) && e.2 == c) ||
        if vis n then
          (E.ctors n).all fun fs => fs.all fun f =>
            derive E vis fuel ((.adt n args, c) :: seen) G c false (f.subst (argsFn args))
        else
          match E.contract n c with
          | none => false
          | some needs =>
            needs.length == args.length &&
              (args.zip needs).all fun p => derive E vis fuel seen G p.2 false p.1

/-- The givens a contract assumes: each parameter has what it needs. -/
def needsGivens (needs : List Cls) (i : Nat) : List Given :=
  match needs[i]? with
  | some c => [.cls c]
  | none => []

/-- Every published contract was derived by its module, which sees the
constructors of the type, from the representation under the contract's
own requirements. -/
def ContractsValid (E : Env) : Prop :=
  ∀ n c needs, E.contract n c = some needs →
    ∃ fuel vis, vis n = true ∧
      derive E vis fuel [] (needsGivens needs) c false (.adt n (params needs.length)) = true

/-- The assumptions of a derivation hold of values smaller than `B`. -/
def SeenOK (E : Env) (seen : List (Ty × Cls)) (σ : Nat → Ty) (B : Nat) : Prop :=
  ∀ t c, (t, c) ∈ seen → ∀ w : Val, sizeOf w < B → HasTy E w (t.subst σ) → c.Sem w

/-- The givens hold of the values smaller than `B` that `σ` assigns. -/
def GivensOK (E : Env) (G : Nat → List Given) (σ : Nat → Ty) (B : Nat) : Prop :=
  ∀ i, ∀ g ∈ G i, ∀ w : Val, sizeOf w < B → HasTy E w (σ i) → g.Sem w

theorem SeenOK.mono {E seen σ B B'} (h : SeenOK E seen σ B) (hle : B' ≤ B) : SeenOK E seen σ B' :=
  fun t c hm w hw => h t c hm w (by omega)

theorem GivensOK.mono {E G σ B B'} (h : GivensOK E G σ B) (hle : B' ≤ B) : GivensOK E G σ B' :=
  fun i g hm w hw => h i g hm w (by omega)

end Flick.Capabilities
