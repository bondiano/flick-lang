import Formal.Revision.Reading
import Formal.Revision.Statement

/-!
# Clauses of two revisions in one statement

That the new contract allows what the old one did, and promises what it did, are statements about
clauses alone: where some are true, others are. `question` is such a statement, a contract over a
program without definitions. The clauses it assumes and those it asks for are of both revisions,
each closed with the definitions of its own.

`claims_follow`: if that contract is met, the clauses follow in their programs, as long as each
is admitted where those in front of it are true (`Claim.Decided`). It is that condition which
keeps a function that wraps in the program from being read as one that does not.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

variable {S : Program}

/-- The value of a term at stand-ins is that of the closed term at what the stand-ins stand for. -/
theorem Revised.closed_run {R : Revised} {t : Term} {r : Name → Name} {stand : Val → Val}
    (hinj : ∀ d e, r d = r e → d = e) {b : Arith} {ρ ρ' : Rules}
    (hcode : ρ.code = b ∨ ρ.code = .ranged) (hunder : ∀ a, ρ.under a = b ∨ ρ.under a = .ranged)
    (hrefs : (R.close r t).refs = [])
    {env env' : ValEnv} {v : Val} (h : RunWith ρ R.program (.term b env t) v)
    (henv : EnvImage R.program (.closed r b stand) ρ.code t.vars env env') :
    ∃ w, RunWith ρ' S (.term b env' (R.close r t)) w ∧
      Image R.program (.closed r b stand) ρ.code v w :=
  h.carry (Change.closed_fits hinj hcode hunder) (.term ⟨.inl rfl, rfl⟩ henv
    (t.close_closes rfl (Program.closeDefs_closes rfl R.defs) hrefs))

/-! ## Names -/

theorem zip_take {α : Type} : (xs : List Name) → (vs : List α) →
    xs.zip (vs.take xs.length) = xs.zip vs
  | [], _ | _ :: _, [] => by simp
  | x :: xs, v :: vs => by simp [zip_take xs vs]

theorem mem_zip_take {α : Type} {p : Name × α} : (n : Nat) → {xs : List Name} → {vs : List α} →
    p ∈ (xs.take n).zip (vs.take n) → p ∈ xs.zip vs
  | 0, _, _, h | _ + 1, [], _, h | _ + 1, _ :: _, [], h => by simp at h
  | n + 1, x :: xs, v :: vs, h => by
    simp only [List.take_succ_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    exact h.imp_right (mem_zip_take n)

theorem bindAll_take {xs : List Name} {vs : List Val} {env : ValEnv} :
    bindAll xs vs env = bindAll xs (vs.take xs.length) env := by
  simp only [bindAll, zip_take]

theorem lookup_bindAll {x : Name} {v : Val} {xs : List Name} {vs : List Val}
    (h : (bindAll xs vs []).lookup x = some v) : (x, v) ∈ xs.zip vs := by
  rw [bindAll, List.append_nil, List.lookup_eq_some_iff] at h
  obtain ⟨l, r, h, -⟩ := h
  exact List.mem_reverse.mp (h ▸ by simp)

theorem Images.zip {P : Program} {C : Change} {code : Arith} {x : Name} {v : Val} :
    {vs ws : List Val} → (xs : List Name) → Images P C code vs ws → (x, v) ∈ xs.zip vs →
    ∃ w, (x, w) ∈ xs.zip ws ∧ Image P C code v w
  | _, _, [], _, h => by simp at h
  | _, _, _ :: _, .nil, h => by simp at h
  | _, _, y :: ys, .cons hv hs, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨_, .inl ⟨rfl, rfl⟩, hv⟩
    · obtain ⟨w, hw, hi⟩ := Images.zip ys hs h
      exact ⟨w, .inr hw, hi⟩

/-! ## Claims -/

/-- A clause of one revision over the parameters `params`, and maybe the result as one more. -/
structure Claim where
  side : Revised
  /-- The names of its data types in the statement. -/
  ren : Name → Name
  params : List (Name × Ty)
  term : Term

namespace Claim

/-- What declares its data types in a statement. -/
def part (c : Claim) : (Name → Name) × Program := (c.ren, c.side.program)

def names (c : Claim) : List Name := c.params.map (·.1)

/-- The clause is true of the arguments. -/
def Holds (ρ : Rules) (c : Claim) (vals : List Val) : Prop :=
  HoldsWith ρ c.side.program (bindAll c.names vals []) c.term

/-- The clause has a value there, and so has each step in what it names: an `Int`. -/
def Decided (c : Claim) (vals : List Val) : Prop :=
  ∃ b, RunWith .strict c.side.program (.term .exact (bindAll c.names vals []) c.term) (.bool b)

/-- The clause over the parameters `ps`, of which it may have the first ones alone. -/
def closed (c : Claim) (ps : List (Name × Ty)) : Term :=
  applied (ps.take c.params.length) c.params (c.side.close c.ren c.term)

theorem names_length (c : Claim) : c.names.length = c.params.length := by simp [names]

/-- What a claim needs of the arguments of a statement: `m` has a place for each part of them that
the checker does not look into. -/
structure Fits (c : Claim) (m : (Val → Val) → List Val) : Prop where
  inj : ∀ d e, c.ren d = c.ren e → d = e
  refs : (c.side.close c.ren c.term).refs = []
  image : ∀ {C : Change} {code : Arith}, C.ctor = id ∨ C.ctor = Ctor.ren c.ren →
    Images c.side.program C code ((m .standIn).take c.names.length)
      ((m C.stand).take c.names.length)

variable {c : Claim} {m : (Val → Val) → List Val} {b : Bool}

/-- What is true of the stand-ins is true of the arguments, in the program. -/
theorem Fits.program (h : c.Fits m)
    (hb : RunWith .strict c.side.program (.term .exact (bindAll c.names (m .standIn) []) c.term)
      (.bool b)) :
    Run c.side.program (.term .exact (bindAll c.names (m id) []) c.term) (.bool b) := by
  rw [bindAll_take] at hb ⊢
  obtain ⟨w, hw, hi⟩ := hb.carry (Change.args_fits (stand := id) (.inr rfl) fun _ => .inr rfl)
    (.term (.inl rfl) (.bindAll _ (h.image (.inl rfl)) .nil) (.refl rfl rfl _))
  exact hi.bool_eq ▸ hw

/-- And of the closed clause, wherever the parameters of the statement hold what stands there. -/
theorem Fits.closed (h : c.Fits m)
    (hb : RunWith .strict c.side.program (.term .exact (bindAll c.names (m .standIn) []) c.term)
      (.bool b))
    {ρ : Rules} {stand : Val → Val} {ps : List (Name × Ty)} {env : ValEnv}
    (hlen : c.params.length ≤ ps.length) (hlen' : ps.length = (m stand).length)
    (henv : ∀ p ∈ (ps.map (·.1)).zip (m stand), env.lookup p.1 = some p.2) :
    RunWith ρ S (.term .exact env (c.closed ps)) (.bool b) := by
  rw [bindAll_take] at hb
  have hi := h.image (C := .closed c.ren .exact stand) (code := .ranged) (.inr rfl)
  have henv' : ∀ p ∈ ((ps.take c.params.length).map (·.1)).zip ((m stand).take c.names.length),
      env.lookup p.1 = some p.2 := fun p hp => henv p (mem_zip_take c.params.length
        (by rwa [names_length, List.map_take] at hp))
  unfold Claim.closed applied
  split
  · next heq =>
    rw [← sameParams_names heq] at henv'
    obtain ⟨w, hw, hi⟩ := Revised.closed_run (S := S) (ρ' := ρ) (stand := stand) (env' := env)
      h.inj (.inr rfl) (fun _ => .inr rfl) h.refs hb fun x _ v hv => by
        obtain ⟨w, hw, hv⟩ := Images.zip _ hi (lookup_bindAll hv)
        exact ⟨w, henv' _ hw, hv⟩
    exact hi.bool_eq ▸ hw
  · obtain ⟨w, hw, hi'⟩ := Revised.closed_run (S := S) (ρ' := ρ) (stand := stand)
      (env' := bindAll c.names ((m stand).take c.names.length) env)
      h.inj (.inr rfl) (fun _ => .inr rfl) h.refs hb (.bindAll _ hi .nil)
    rw [hi'.bool_eq] at hw
    refine apps_run _ _ ((m stand).take c.names.length) ?_ ?_ henv' (fun _ h => h) hw <;>
      simp only [List.length_map, List.length_take, names_length] <;> omega

end Claim

/-! ## The statement -/

/-- That the clauses `shown` are true where the clauses `assumed` are, for the parameters `ps`: a
contract that a function returning `true` has to keep. -/
def question (ps : List (Name × Ty)) (assumed shown : List Claim) : Fn where
  params := ps
  result := .bool
  requires := assumed.map (·.closed ps)
  ensures := shown.map fun c => .lam (above (ps.map (·.1))) (c.closed ps)
  body := .bool true

/-- **The clauses follow.** Each is decided at the stand-ins where those in front of it are true
of them. -/
theorem claims_follow {ps : List (Name × Ty)} {assumed shown : List Claim}
    {m : (Val → Val) → List Val} (hS : Meets S (question ps assumed shown))
    (hxs : (ps.map (·.1)).Nodup) (hnames : ∀ c ∈ assumed ++ shown, c.params.length ≤ ps.length)
    (hints : HasTys S (m fun _ => .int 0) (ps.map (·.2)))
    (hfit : ∀ c ∈ assumed ++ shown, c.Fits m)
    (hdecided : ∀ before c after, assumed ++ shown = before ++ c :: after →
      (∀ q ∈ before, q.Holds .strict (m .standIn)) → c.Decided (m .standIn))
    (h : ∀ c ∈ assumed, c.Holds .program (m id)) :
    ∀ c ∈ shown, c.Holds .program (m id) := by
  have hl : ps.length = (m fun _ => .int 0).length := by simpa using hints.length.symm
  have hassumed : ∀ c ∈ assumed, c.Holds .strict (m .standIn) :=
    forall_of_before _ fun before c after heq hbefore => by
      obtain ⟨b, hb⟩ := hdecided before c (after ++ shown) (by simp [heq]) hbefore
      have hmem : c ∈ assumed := heq ▸ by simp
      have := ((hfit c (List.mem_append_left _ hmem)).program hb).det (h c hmem)
      cases this
      exact hb
  obtain ⟨u, hu, -, hens⟩ := hS (m fun _ => .int 0) hints (by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have hc' := List.mem_append_left shown hc
    exact (hfit c hc').closed (hassumed c hc) (hnames c hc') hl (bindAll_lookup hxs))
  have hall : ∀ c ∈ assumed ++ shown, c.Holds .strict (m .standIn) :=
    forall_of_before _ fun before c after heq hbefore => by
      obtain ⟨b, hb⟩ := hdecided before c after heq hbefore
      have hmem : c ∈ assumed ++ shown := heq ▸ by simp
      rcases List.mem_append.mp hmem with hc | hc
      · exact hassumed c hc
      · obtain ⟨f, hf, happ⟩ := hens _ (List.mem_map_of_mem hc)
        cases hf
        cases happ with | beta happ =>
        have := happ.det ((hfit c hmem).closed (S := S) (ρ := .program) hb (hnames c hmem) hl
          fun p hp => by
            rw [List.lookup_cons, show (p.1 == above (ps.map (·.1))) = false by
              simpa using Nat.ne_of_lt (lt_above (List.of_mem_zip hp).1)]
            exact bindAll_lookup hxs p hp)
        cases this
        exact hb
  exact fun c hc => (hfit c (List.mem_append_right _ hc)).program
    (hall c (List.mem_append_right _ hc))

end Flick.Contract
