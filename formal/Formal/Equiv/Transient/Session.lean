/-!
# Edit-token copy-on-write heap model for transient sessions (`#1055`)

Models a collection heap whose nodes carry an `Option Token` owner tag and an
active session-token table. Every mutation updates in place only when the
node's owner equals the currently active session token and otherwise allocates
a fresh copy (copy-on-write). `finishSession` and `abortSession` close the
token in O(1), preserving every prior persistent version and guaranteeing that
closed tokens can never mutate a node in place again.

Design notes and compiler preconditions: `docs/formal/transients.md`.
-/

namespace Flick.Transient

abbrev Token := Nat
abbrev Addr := Nat

/-- One semantic update step on an abstract collection state `S`. -/
abbrev Op (S : Type) := S → S

/-- A heap cell storing collection state `state` and its owning edit token. -/
structure Node (S : Type) where
  owner : Option Token
  state : S

/-- Heap of versioned collection roots and active edit-token flags. -/
structure Heap (S : Type) where
  nodes : List (Node S)
  active : Token → Bool

def Heap.read? {S : Type} (h : Heap S) (a : Addr) : Option S :=
  (h.nodes[a]?).map Node.state

def Heap.owner? {S : Type} (h : Heap S) (a : Addr) : Option (Option Token) :=
  (h.nodes[a]?).map Node.owner

def Heap.setActive {S : Type} (h : Heap S) (tok : Token) (flag : Bool) : Heap S :=
  { h with active := fun t => if t == tok then flag else h.active t }

/-- Opens a transient session for fresh token `tok` starting at `orig`. -/
def beginSession {S : Type} (h : Heap S) (tok : Token) (orig : Addr) : Heap S × Addr :=
  (h.setActive tok true, orig)

/-- Closes a transient session in O(1), freezing every node stamped with `tok`. -/
def finishSession {S : Type} (h : Heap S) (tok : Token) (cur : Addr) : Heap S × Addr :=
  (h.setActive tok false, cur)

/-- Aborts a transient session on mid-chain failure/unwind, closing `tok` and
    retaining the untouched starting root `orig`. -/
def abortSession {S : Type} (h : Heap S) (tok : Token) (orig : Addr) : Heap S × Addr :=
  (h.setActive tok false, orig)

/-- Applies one update `op` to working root `cur` under session token `tok`:
    mutates `cur` in place iff `tok` is active and owns `cur`; otherwise
    allocates a fresh `tok`-owned copy (copy-on-write). -/
def applyOp {S : Type} (h : Heap S) (tok : Token) (cur : Addr) (op : Op S) : Heap S × Addr :=
  match h.nodes[cur]? with
  | none => (h, cur)
  | some node =>
    let next : Node S := { owner := some tok, state := op node.state }
    if h.active tok && (node.owner == some tok) then
      ({ h with nodes := h.nodes.set cur next }, cur)
    else
      ({ h with nodes := h.nodes ++ [next] }, h.nodes.length)

def applyOps {S : Type} (h : Heap S) (tok : Token) (cur : Addr) : List (Op S) → Heap S × Addr
  | [] => (h, cur)
  | op :: rest =>
    let (h', cur') := applyOp h tok cur op
    applyOps h' tok cur' rest

/-- A token `tok` is fresh for `h` when no existing node is owned by `tok`. -/
def FreshToken {S : Type} (h : Heap S) (tok : Token) : Prop :=
  ∀ a, a < h.nodes.length → h.owner? a ≠ some (some tok)

theorem applyOp_nodes_len_ge {S : Type} (h : Heap S) (tok : Token) (cur : Addr) (op : Op S) :
    h.nodes.length ≤ (applyOp h tok cur op).1.nodes.length := by
  unfold applyOp
  cases hget : h.nodes[cur]? with
  | none => exact Nat.le_refl _
  | some node =>
    dsimp only
    split
    · simp
    · simp

theorem applyOp_active {S : Type} (h : Heap S) (tok : Token) (cur : Addr) (op : Op S) :
    (applyOp h tok cur op).1.active = h.active := by
  unfold applyOp
  cases h.nodes[cur]? with
  | none => rfl
  | some node =>
    dsimp only
    split <;> rfl

/-- Core CoW invariant: an in-session `applyOp` never modifies the state or
    owner of any pre-existing address not owned by `tok`. -/
theorem applyOp_preserves_unowned {S : Type} (h : Heap S) (tok : Token) (cur : Addr) (op : Op S)
    {a : Addr} (ha : a < h.nodes.length) (hown : h.owner? a ≠ some (some tok)) :
    (applyOp h tok cur op).1.nodes[a]? = h.nodes[a]? := by
  unfold applyOp
  cases hget : h.nodes[cur]? with
  | none => rfl
  | some node =>
    dsimp only
    split
    · rename_i hcond
      have hne : a ≠ cur := by
        intro heq
        subst heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        apply hown
        simp [Heap.owner?, hget, hcond.2]
      simp [List.getElem?_set_ne hne.symm]
    · simp [List.getElem?_append_left ha]

theorem applyOps_preserves_unowned {S : Type} (ops : List (Op S)) (h : Heap S) (tok : Token)
    (cur : Addr) {a : Addr} (ha : a < h.nodes.length) (hown : h.owner? a ≠ some (some tok)) :
    (applyOps h tok cur ops).1.nodes[a]? = h.nodes[a]? := by
  induction ops generalizing h cur with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyOps]
    have hstep := applyOp_preserves_unowned h tok cur op ha hown
    have hlen : a < (applyOp h tok cur op).1.nodes.length :=
      Nat.lt_of_lt_of_le ha (applyOp_nodes_len_ge h tok cur op)
    have hown' : (applyOp h tok cur op).1.owner? a ≠ some (some tok) := by
      unfold Heap.owner?
      rw [hstep]
      exact hown
    rw [ih (applyOp h tok cur op).1 (applyOp h tok cur op).2 hlen hown', hstep]

theorem applyOp_read_result {S : Type} (h : Heap S) (tok : Token) (cur : Addr) (op : Op S)
    {s : S} (hcur : h.read? cur = some s) :
    (applyOp h tok cur op).1.read? (applyOp h tok cur op).2 = some (op s) := by
  unfold Heap.read? at hcur ⊢
  cases hget : h.nodes[cur]? with
  | none => simp [hget] at hcur
  | some node =>
    simp [hget] at hcur
    subst hcur
    have hlt : cur < h.nodes.length := by
      cases Nat.lt_or_ge cur h.nodes.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hget
    unfold applyOp
    simp only [hget]
    split
    · simp [List.getElem?_set_self hlt]
    · simp

theorem applyOps_read_result {S : Type} (ops : List (Op S)) (h : Heap S) (tok : Token)
    (cur : Addr) {s : S} (hcur : h.read? cur = some s) :
    (applyOps h tok cur ops).1.read? (applyOps h tok cur ops).2 =
      some (ops.foldl (fun acc op => op acc) s) := by
  induction ops generalizing h cur s with
  | nil => exact hcur
  | cons op rest ih =>
    simp only [applyOps, List.foldl_cons]
    exact ih (applyOp h tok cur op).1 (applyOp h tok cur op).2
      (applyOp_read_result h tok cur op hcur)

/-- Full transient session correctness: running `begin`, `applyOps`, and `finish`
    on a fresh token produces the exact same semantic state as persistent folding,
    closes the token (`active tok = false`), and leaves `orig` and every prior
    version completely untouched. -/
theorem session_finish_matches_persistent {S : Type} (h : Heap S) (tok : Token) (orig : Addr)
    (ops : List (Op S)) {s₀ : S}
    (hfresh : FreshToken h tok) (horig : h.read? orig = some s₀) :
    let (h₁, c₁) := beginSession h tok orig
    let (h₂, c₂) := applyOps h₁ tok c₁ ops
    let (h₃, c₃) := finishSession h₂ tok c₂
    h₃.read? c₃ = some (ops.foldl (fun acc op => op acc) s₀) ∧
    h₃.active tok = false ∧
    ∀ a, a < h.nodes.length → h₃.read? a = h.read? a := by
  dsimp only [beginSession, finishSession]
  have hread1 : (h.setActive tok true).read? orig = some s₀ := horig
  have hres := applyOps_read_result ops (h.setActive tok true) tok orig hread1
  refine ⟨hres, by simp [Heap.setActive], ?_⟩
  intro a ha
  have hown : (h.setActive tok true).owner? a ≠ some (some tok) := hfresh a ha
  have hnode := applyOps_preserves_unowned ops (h.setActive tok true) tok orig ha hown
  change ((applyOps (h.setActive tok true) tok orig ops).1.nodes[a]?).map Node.state =
    (h.nodes[a]?).map Node.state
  rw [hnode]
  rfl

/-- Unwind / `try` abort safety: aborting a session after any failing prefix `ops`
    closes `tok` (`active tok = false`) and leaves `orig` and every prior
    snapshot observationally identical to before `beginSession`. -/
theorem session_abort_preserves_orig {S : Type} (h : Heap S) (tok : Token) (orig : Addr)
    (ops : List (Op S)) (hfresh : FreshToken h tok) :
    let (h₁, c₁) := beginSession h tok orig
    let (h₂, _) := applyOps h₁ tok c₁ ops
    let (h₃, c₃) := abortSession h₂ tok orig
    c₃ = orig ∧
    h₃.active tok = false ∧
    ∀ a, a < h.nodes.length → h₃.read? a = h.read? a := by
  dsimp only [beginSession, abortSession]
  refine ⟨rfl, by simp [Heap.setActive], ?_⟩
  intro a ha
  have hown : (h.setActive tok true).owner? a ≠ some (some tok) := hfresh a ha
  have hnode := applyOps_preserves_unowned ops (h.setActive tok true) tok orig ha hown
  change ((applyOps (h.setActive tok true) tok orig ops).1.nodes[a]?).map Node.state =
    (h.nodes[a]?).map Node.state
  rw [hnode]
  rfl

/-- Closed-token immutability: once `tok` is inactive (`active tok = false`),
    no `applyOp` under `tok` can mutate any existing node in place. -/
theorem closed_token_never_mutates_in_place {S : Type} (h : Heap S) (tok : Token) (cur : Addr)
    (op : Op S) (hclosed : h.active tok = false) {a : Addr} (ha : a < h.nodes.length) :
    (applyOp h tok cur op).1.nodes[a]? = h.nodes[a]? := by
  unfold applyOp
  cases hget : h.nodes[cur]? with
  | none => rfl
  | some node =>
    simp [hclosed, List.getElem?_append_left ha]

end Flick.Transient
