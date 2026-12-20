/-! Scoped state effects and the reachability condition for local results. -/
namespace Flick.LocalState

/-- `state s` is `mut s` in a row; `error e` a typed error the step may
fail with; `runtime` any other runtime step, including `->{}`. -/
inductive Effect where
  | state (region : Nat)
  | runtime
  | error (tag : Nat)
  /-- A step at the row variable `row` of a signature: a call of an
  argument there, which an instantiation of the row replaces. -/
  | call (row : Nat)
  deriving DecidableEq

def discharge (s : Nat) (effects : List Effect) : List Effect :=
  effects.filter (· != .state s)

theorem mem_discharge (s : Nat) (e : Effect) (effects : List Effect) :
    e ∈ discharge s effects ↔ e ∈ effects ∧ e ≠ .state s := by
  simp [discharge]

/-- A `try` with an arm that covers the error `e`. -/
def handle (e : Nat) (effects : List Effect) : List Effect :=
  effects.filter (· != .error e)

theorem mem_handle (e : Nat) (x : Effect) (effects : List Effect) :
    x ∈ handle e effects ↔ x ∈ effects ∧ x ≠ .error e := by
  simp [handle]

/-- Catching inside the block or around it leaves the same effects. -/
theorem discharge_handle_comm (s e : Nat) (effects : List Effect) :
    discharge s (handle e effects) = handle e (discharge s effects) := by
  simp only [discharge, handle, List.filter_filter, Bool.and_comm]

/-- Closing a block keeps every error its body may still fail with. -/
theorem mem_discharge_error (s e : Nat) (effects : List Effect) :
    .error e ∈ discharge s effects ↔ .error e ∈ effects := by
  simp [discharge]

/-- A `->{}` step survives the block, so a pure context still rejects it. -/
theorem runtime_survives_discharge (s : Nat) (effects : List Effect)
    (h : .runtime ∈ effects) : .runtime ∈ discharge s effects := by
  simp [discharge, h]

/-- A block of a pure function whose body only operates on its own region
and fails with errors its `try`s handle leaves nothing for its context. -/
theorem local_block_pure (s : Nat) (handled : List Nat) (effects : List Effect)
    (h : ∀ x ∈ effects, x = .state s ∨ ∃ e ∈ handled, x = .error e) :
    handled.foldr handle (discharge s effects) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have keep : ∀ (hs : List Nat) (l : List Effect), x ∈ hs.foldr handle l →
      x ∈ l ∧ ∀ e ∈ hs, x ≠ .error e := by
    intro hs
    induction hs with
    | nil => simp
    | cons e rest ih =>
      intro l hmem
      simp only [List.foldr_cons, mem_handle] at hmem
      obtain ⟨inner, ne⟩ := hmem
      obtain ⟨inl, others⟩ := ih l inner
      exact ⟨inl, by simp_all⟩
  obtain ⟨inl, unhandled⟩ := keep handled _ hx
  obtain ⟨mem, notState⟩ := (mem_discharge s x effects).mp inl
  rcases h x mem with own | ⟨e, he, rfl⟩
  · exact notState own
  · exact unhandled e he rfl

/-- A loan's callback steps its own region `t` and the regions of the loans
around it. Ending the loan leaves only the enclosing regions' steps, which the
enclosing callback's row admits: a nested loan is a local step there. -/
theorem nested_loan_local (t : Nat) (enclosing : List Nat) (effects : List Effect)
    (h : ∀ x ∈ effects, x = .state t ∨ ∃ s ∈ enclosing, x = .state s) :
    ∀ x ∈ discharge t effects, ∃ s ∈ enclosing, x = .state s := by
  intro x hx
  obtain ⟨mem, notOwn⟩ := (mem_discharge t x effects).mp hx
  rcases h x mem with own | outer
  · exact absurd own notOwn
  · exact outer

/-- Ending every loan of a nest leaves no step of its callbacks behind. -/
theorem nested_loans_close (regions : List Nat) (effects : List Effect)
    (h : ∀ x ∈ effects, ∃ s ∈ regions, x = .state s) :
    regions.foldr discharge effects = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have kept : ∀ (rs : List Nat) (l : List Effect), x ∈ rs.foldr discharge l →
      x ∈ l ∧ ∀ s ∈ rs, x ≠ .state s := by
    intro rs
    induction rs with
    | nil => simp
    | cons s rest ih =>
      intro l hmem
      simp only [List.foldr_cons, mem_discharge] at hmem
      obtain ⟨inner, ne⟩ := hmem
      obtain ⟨inl, others⟩ := ih l inner
      exact ⟨inl, by simp_all⟩
  obtain ⟨mem, notState⟩ := kept regions effects hx
  obtain ⟨s, hs, rfl⟩ := h x mem
  exact notState s hs rfl

/-- A step of a callback on the storage of a region: reading a mutable field
or writing one; an allocation writes. -/
inductive Access where
  | load (region : Nat)
  | store (region : Nat)
  deriving DecidableEq

/-- In a row either access is the step `mut s`. -/
def Access.step : Access → Effect
  | .load s | .store s => .state s

/-- What the callback of a shared loan with region `t` may do to storage,
inside the exclusive loans of the regions `enclosing`: load mutable fields of
their views. Its own view gives plain fields alone, and it writes nothing. -/
def SharedCallback (t : Nat) (enclosing : List Nat) (accesses : List Access) : Prop :=
  ∀ a ∈ accesses, ∃ s ∈ enclosing, s ≠ t ∧ a = .load s

/-- Ending a shared loan inside exclusive ones leaves only steps on their
regions, which the enclosing callback's row admits: like a nested exclusive
loan, it is a local step there. -/
theorem shared_loan_local (t : Nat) (enclosing : List Nat) (accesses : List Access)
    (h : SharedCallback t enclosing accesses) :
    ∀ x ∈ discharge t (accesses.map Access.step), ∃ s ∈ enclosing, x = .state s := by
  apply nested_loan_local
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨s, hs, _, rfl⟩ := h a ha
  exact Or.inr ⟨s, hs, rfl⟩

/-- A shared loan's callback writes no region and touches nothing of its own
view's storage. -/
theorem shared_loan_reads_only (t : Nat) (enclosing : List Nat) (accesses : List Access)
    (h : SharedCallback t enclosing accesses) :
    (∀ s, .store s ∉ accesses) ∧ .load t ∉ accesses := by
  constructor
  · intro s hs
    obtain ⟨_, _, _, heq⟩ := h _ hs
    cases heq
  · intro ht
    obtain ⟨s, _, ne, heq⟩ := h _ ht
    cases heq
    exact ne rfl

/-- With no exclusive loan around it, a shared loan's callback is pure. -/
theorem shared_loan_alone_pure (t : Nat) (accesses : List Access)
    (h : SharedCallback t [] accesses) : accesses = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨_, hs, _⟩ := h a ha
  simp at hs

/-- What the callback of an exclusive loan of a field of a view in region
`v` may step: its own region `t`, and the regions of the loans around it
other than `v`, whose view stays frozen while its field is lent. -/
def FieldCallback (t v : Nat) (enclosing : List Nat) (effects : List Effect) : Prop :=
  ∀ x ∈ effects, x = .state t ∨ ∃ s ∈ enclosing, s ≠ v ∧ x = .state s

/-- The callback of a loan of a field never steps the region of its view. -/
theorem field_loan_freezes_view (t v : Nat) (enclosing : List Nat) (effects : List Effect)
    (hne : t ≠ v) (h : FieldCallback t v enclosing effects) : .state v ∉ effects := by
  intro hmem
  rcases h _ hmem with own | ⟨s, _, ne, heq⟩
  · cases own
    exact hne rfl
  · cases heq
    exact ne rfl

/-- Ending a loan of a field leaves steps on the enclosing regions other than
its view's. With the loan's own step on the view's region, everything is a
local step of the enclosing callback. -/
theorem field_loan_local (t v : Nat) (enclosing : List Nat) (effects : List Effect)
    (hv : v ∈ enclosing) (h : FieldCallback t v enclosing effects) :
    (∀ x ∈ discharge t effects, ∃ s ∈ enclosing, s ≠ v ∧ x = .state s) ∧
    ∀ x ∈ Effect.state v :: discharge t effects, ∃ s ∈ enclosing, x = .state s := by
  have left : ∀ x ∈ discharge t effects, ∃ s ∈ enclosing, s ≠ v ∧ x = .state s := by
    intro x hx
    obtain ⟨mem, notOwn⟩ := (mem_discharge t x effects).mp hx
    rcases h x mem with own | outer
    · exact absurd own notOwn
    · exact outer
  refine ⟨left, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | rest
  · exact ⟨v, hv, rfl⟩
  · obtain ⟨s, hs, _, rfl⟩ := left x rest
    exact ⟨s, hs, rfl⟩

/-- The effects of a body whose row variable `r` is instantiated with `rs`. -/
def inst (r : Nat) (rs : List Effect) : List Effect → List Effect
  | [] => []
  | x :: rest => (if x = .call r then rs else [x]) ++ inst r rs rest

/-- A function passes `r` through: each step of its own is at `r` or a raise. -/
def Passes (r : Nat) (body : List Effect) : Prop :=
  ∀ x ∈ body, x = .call r ∨ ∃ e, x = .error e

/-- Instantiated with local state alone, a function that passes its row
through runs local code and raises, which a block of a pure function may. -/
theorem passes_local (r : Nat) (rs body : List Effect) (hp : Passes r body)
    (hl : ∀ x ∈ rs, ∃ t, x = .state t) :
    ∀ x ∈ inst r rs body, (∃ t, x = .state t) ∨ ∃ e, x = .error e := by
  induction body with
  | nil => simp [inst]
  | cons y rest ih =>
    intro x hx
    simp only [inst, List.mem_append] at hx
    have hrest : Passes r rest := fun z hz => hp z (List.mem_cons_of_mem y hz)
    rcases hx with hy | hx
    · rcases hp y (List.mem_cons_self) with rfl | ⟨e, rfl⟩
      · exact Or.inl (hl x (by simpa using hy))
      · simp at hy
        exact Or.inr ⟨e, hy⟩
    · exact ih hrest x hx

/-- A step of its own stays whatever the row becomes, so a function that
takes one is still rejected in local code. -/
theorem own_step_survives (r : Nat) (rs body : List Effect)
    (h : .runtime ∈ body) : .runtime ∈ inst r rs body := by
  induction body with
  | nil => simp at h
  | cons y rest ih =>
    simp only [inst, List.mem_append]
    rcases List.mem_cons.mp h with rfl | hrest
    · left; simp
    · right; exact ih hrest

inductive Value where
  | scalar
  | handle (region : Nat)
  | aggregate (first rest : Value)
  | closure (captures : Value)
  | polymorphic (payload : Value)

def footprint : Value → List Nat
  | .scalar => []
  | .handle r => [r]
  | .aggregate v w => footprint v ++ footprint w
  | .closure v | .polymorphic v => footprint v

inductive Reaches (r : Nat) : Value → Prop where
  | handle : Reaches r (.handle r)
  | left : Reaches r v → Reaches r (.aggregate v w)
  | right : Reaches r w → Reaches r (.aggregate v w)
  | closure : Reaches r v → Reaches r (.closure v)
  | polymorphic : Reaches r v → Reaches r (.polymorphic v)

theorem reaches_iff (r : Nat) (v : Value) : Reaches r v ↔ r ∈ footprint v := by
  constructor
  · intro reaches
    induction reaches <;> simp_all [footprint]
  · induction v with
    | scalar => simp [footprint]
    | handle s =>
      simp only [footprint, List.mem_singleton]
      rintro rfl
      exact .handle
    | aggregate v w hv hw =>
      simp only [footprint, List.mem_append]
      exact fun both => both.elim (fun h => .left (hv h)) (fun h => .right (hw h))
    | closure v ih => exact fun h => .closure (ih h)
    | polymorphic v ih => exact fun h => .polymorphic (ih h)

/-- Every value crossing a region boundary, including writes into older
storage, must have a footprint disjoint from the closing region. -/
def canExport (r : Nat) (v : Value) : Bool := !((footprint v).contains r)

theorem export_safe (r : Nat) (v : Value) :
    canExport r v = true ↔ ¬Reaches r v := by simp [canExport, reaches_iff]

/-- An error leaving a block carries its payload out like a result: the same
test admits it, so a failure cannot return a handle of the closing region. -/
theorem error_exit_safe (r : Nat) (payload : Value) :
    canExport r payload = true ↔ ¬Reaches r payload := export_safe r payload

/-- A one-slot counter program. Addresses below next are already allocated. -/
structure Heap where
  next : Nat
  read : Nat → Nat

def Heap.write (h : Heap) (addr value : Nat) : Heap :=
  { h with read := fun n => if n = addr then value else h.read n }

def runCounter (h : Heap) (initial : Nat) : Nat × Heap :=
  let addr := h.next
  let h := { h with next := addr + 1 }.write addr initial
  let h := h.write addr (h.read addr + 1)
  let h := h.write addr (h.read addr + 1)
  (h.read addr, h)

theorem counter_fresh (h : Heap) (initial : Nat) :
    (runCounter h initial).1 = initial + 2 ∧
    (runCounter h initial).2.next = h.next + 1 ∧
    ∀ addr < h.next, (runCounter h initial).2.read addr = h.read addr := by
  refine ⟨by simp [runCounter, Heap.write], rfl, ?_⟩
  intro addr older
  simp [runCounter, Heap.write, Nat.ne_of_lt older]

example (h : Heap) :
    let first := runCounter h 40
    (first.1, (runCounter first.2 40).1) = (42, 42) := by
  simp [runCounter, Heap.write]

end Flick.LocalState
