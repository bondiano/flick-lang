import Formal.Revision.Obligations
import Formal.Revision.Same
import Formal.Revision.Types

/-!
# Unchanged functions

A comparison of two revisions proves nothing of a function whose definition, contract and all
that they reach are the same in both, and it may be recursive or have no contract
(`docs/formal/revision-comparison.md` §2). `Unchanged` is that rule, and here it is shown right:

- `Unchanged.returns`: the function gives the same values in both revisions, and has none in the
  one where it has none in the other.
- `Unchanged.allows`, `Unchanged.promises`: its contract allows the same arguments and promises
  the same of a result, in whichever arithmetic its clauses are read.

They are about arguments and results without functions. With functions in them the results are
alike (`Unchanged.returns_alike`): the code in them is that of its own revision.
-/

namespace Flick.Contract

mutual
theorem Term.refs_canon (scope : List Name) : (t : Term) → (t.canon scope).refs = t.refs
  | .var _ | .int _ | .bool _ | .unit | .con _ | .ref _ => rfl
  | .neg a | .not a => by simp only [Term.canon, Term.refs, a.refs_canon]
  | .lam _ a => by simp only [Term.canon, Term.refs, a.refs_canon]
  | .add a b | .sub a b | .cmp _ a b | .boolEq _ a b | .tagEq _ a b | .and a b | .or a b
  | .app a b _ | .bind _ a b => by simp only [Term.canon, Term.refs, a.refs_canon, b.refs_canon]
  | .ite c t e => by simp only [Term.canon, Term.refs, c.refs_canon, t.refs_canon, e.refs_canon]
  | .case s arms => by
    simp only [Term.canon, Term.refs, s.refs_canon, Term.refsArms_canon scope arms]
theorem Term.refsArms_canon (scope : List Name) : (arms : List (Pat × Term)) →
    Term.refsArms (Term.canonArms scope arms) = Term.refsArms arms
  | [] => rfl
  | (p, t) :: rest => by
    simp only [Term.canonArms, Term.refsArms, t.refs_canon, Term.refsArms_canon scope rest]
end

/-- The clauses are the same code, each a function of the parameters. -/
def SameClauses (S : Def → Prop) (xs ys : List Name) (cs ds : List Term) : Prop :=
  cs.map (Term.canon xs.reverse) = ds.map (Term.canon ys.reverse) ∧ ∀ c ∈ cs, ∀ d ∈ c.refs, S d

/-- The two contracts are the same up to the names of parameters and of type parameters. -/
structure SameContract (S : Def → Prop) (T : Name → Prop) (g g' : Spec) : Prop where
  params : Ty.erases (g.params.map (·.2)) = Ty.erases (g'.params.map (·.2))
  result : g.result.erase = g'.result.erase
  datas : ∀ d ∈ Ty.datasAll (g.params.map (·.2)) ++ g.result.datas, T d
  requires : SameClauses S (g.params.map (·.1)) (g'.params.map (·.1)) g.requires g'.requires
  ensures : SameClauses S (g.params.map (·.1)) (g'.params.map (·.1)) g.ensures g'.ensures

/-- `S` and `T` hold definitions and data types that are the same in both programs, and all that
these reach. A function is unchanged when it is in such an `S`. -/
structure Unchanged (P Q : Program) (S : Def → Prop) (T : Name → Prop) : Prop where
  known : ∀ d, S d → P.code? d ≠ none
  code : ∀ d, S d → SameCode P Q S d
  contract : ∀ f, S (.value f) → (P.fn? f = none ∧ Q.fn? f = none) ∨
    ∃ g g', P.fn? f = some g ∧ Q.fn? f = some g' ∧ SameContract S T g.toSpec g'.toSpec
  types : SameTypes P Q T

variable {P Q : Program} {S : Def → Prop} {T : Name → Prop}

theorem SameClauses.mem {xs ys : List Name} {cs ds : List Term} (h : SameClauses S xs ys cs ds)
    {d : Term} (hd : d ∈ ds) :
    ∃ c ∈ cs, c.canon xs.reverse = d.canon ys.reverse ∧ ∀ e ∈ c.refs, S e := by
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp (h.1 ▸ List.mem_map_of_mem (f := Term.canon ys.reverse) hd)
  exact ⟨c, hc, heq, h.2 c hc⟩

theorem SameClauses.symm {xs ys : List Name} {cs ds : List Term} (h : SameClauses S xs ys cs ds) :
    SameClauses S ys xs ds cs := by
  refine ⟨h.1.symm, fun d hd e he => ?_⟩
  obtain ⟨c, -, heq, hr⟩ := h.mem hd
  exact hr e (by rwa [← Term.refs_canon xs.reverse, heq, Term.refs_canon])

theorem SameContract.symm {g g' : Spec} (h : SameContract S T g g') : SameContract S T g' g where
  params := h.params.symm
  result := h.result.symm
  datas d hd := h.datas d (by
    rwa [← Ty.datasAll_erases, ← Ty.datas_erase, h.params, h.result, Ty.datasAll_erases,
      Ty.datas_erase])
  requires := h.requires.symm
  ensures := h.ensures.symm

theorem Unchanged.symm (h : Unchanged P Q S T) : Unchanged Q P S T where
  known d hd := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (h.known d hd)
    obtain ⟨-, u, hu, -⟩ := h.code d hd t ht
    simp [hu]
  code d hd u hu := by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (h.known d hd)
    obtain ⟨hr, u', hu', hc⟩ := h.code d hd t ht
    obtain rfl := Option.some.inj (hu.symm.trans hu')
    exact ⟨fun e he => hr e (by rwa [← Term.refs_canon [], hc, Term.refs_canon]), t, ht, hc.symm⟩
  contract f hf := (h.contract f hf).imp And.symm
    fun ⟨g, g', hg, hg', hs⟩ => ⟨g', g, hg', hg, hs.symm⟩
  types := h.types.symm

theorem Unchanged.matches (h : Unchanged P Q S T) :
    Matches P Q S (fun _ => False) fun _ _ => True :=
  ⟨fun d hd _ => h.code d hd, fun _ h => h.elim⟩

/-- **An unchanged function gives results alike** at arguments alike. -/
theorem Unchanged.returns_alike (h : Unchanged P Q S T) {d : Def} (hd : S d) {vals ws : List Val}
    {v : Val} (hs : AlikeAll P Q S (fun _ => False) vals ws) (hv : Returns P d vals v) :
    ∃ w, Returns Q d ws w ∧ Alike P Q S (fun _ => False) v w := hv.alike h.matches hd hs

/-- **An unchanged function gives the same values**, and has one in both revisions or in none. -/
theorem Unchanged.returns (h : Unchanged P Q S T) {d : Def} (hd : S d) {vals : List Val} {v : Val}
    (hs : Val.plainAll vals) (hv : v.plain) : Returns P d vals v ↔ Returns Q d vals v := by
  constructor
  · intro hr
    obtain ⟨w, hw, halike⟩ := h.returns_alike hd (.of_plain vals hs) hr
    exact halike.eq v (.inl hv) ▸ hw
  · intro hr
    obtain ⟨w, hw, halike⟩ := h.symm.returns_alike hd (.of_plain vals hs) hr
    exact halike.eq v (.inl hv) ▸ hw

/-! ## The contract of an unchanged function -/

/-- A clause has values alike in both revisions. -/
theorem Unchanged.clause (h : Unchanged P Q S T) {g g' : Spec} {a : Arith} {vals : List Val}
    (hl : vals.length = g.params.length) (hl' : vals.length = g'.params.length)
    (hs : AlikeAll P Q S (fun _ => False) vals vals) {c d : Term}
    (hc : c.canon (g.params.map (·.1)).reverse = d.canon (g'.params.map (·.1)).reverse)
    (hr : ∀ e ∈ c.refs, S e) {v : Val} (hv : Run P (.term a (g.env vals) c) v) :
    ∃ w, Run Q (.term a (g'.env vals) d) w ∧ Alike P Q S (fun _ => False) v w :=
  Run.alike h.matches (Within.all.mpr hv)
    (.term c d (by rw [Spec.env_names hl, Spec.env_names hl']; exact hc) hr
      (by rw [Spec.env_values hl, Spec.env_values hl']; exact hs.reverse))

private theorem Unchanged.allows' (h : Unchanged P Q S T) {g g' : Spec} (hc : SameContract S T g g')
    {a : Arith} {vals : List Val} (hs : Val.plainAll vals) (hv : Allows a P g vals) :
    Allows a Q g' vals := by
  have hty := HasTys.same h.types vals _ hc.params (fun d hd => hc.datas d (by simp [hd])) hv.1
  refine ⟨hty, fun d hd => ?_⟩
  obtain ⟨c, hmem, heq, hr⟩ := hc.requires.mem hd
  obtain ⟨w, hw, halike⟩ := h.clause (by simpa using hv.1.length) (by simpa using hty.length)
    (.of_plain vals hs) heq hr (hv.2 c hmem)
  exact halike.eq _ (.inl rfl) ▸ hw

private theorem Unchanged.promises' (h : Unchanged P Q S T) {g g' : Spec}
    (hc : SameContract S T g g') {a : Arith} {vals : List Val} {v : Val} (hs : Val.plainAll vals)
    (hl : vals.length = g.params.length) (hl' : vals.length = g'.params.length)
    (hplain : v.plain) (hv : Promises a P g vals v) : Promises a Q g' vals v := by
  intro d hd
  obtain ⟨c, hmem, heq, hr⟩ := hc.ensures.mem hd
  obtain ⟨f, hf, hv⟩ := hv c hmem
  obtain ⟨f', hf', halike⟩ := h.clause hl hl' (.of_plain vals hs) heq hr hf
  obtain ⟨w, hw, hb⟩ := Run.alike h.matches (Within.all.mpr hv)
    (.apply halike (.of_plain v hplain))
  exact ⟨f', hf', hb.eq _ (.inl rfl) ▸ hw⟩

/-- **An unchanged contract allows the same arguments**, in whichever arithmetic it is read. -/
theorem Unchanged.allows (h : Unchanged P Q S T) {g g' : Spec} (hc : SameContract S T g g')
    {a : Arith} {vals : List Val} (hs : Val.plainAll vals) :
    Allows a P g vals ↔ Allows a Q g' vals :=
  ⟨h.allows' hc hs, h.symm.allows' hc.symm hs⟩

/-- **An unchanged contract promises the same** of each result. -/
theorem Unchanged.promises (h : Unchanged P Q S T) {g g' : Spec} (hc : SameContract S T g g')
    {a : Arith} {vals : List Val} {v : Val} (hs : Val.plainAll vals) (hv : v.plain)
    (hty : HasTys P vals (g.params.map (·.2))) :
    Promises a P g vals v ↔ Promises a Q g' vals v := by
  have hl : vals.length = g.params.length := by simpa using hty.length
  have hl' : vals.length = g'.params.length := by
    have := congrArg List.length hc.params
    simp only [Ty.erases_length, List.length_map] at this
    exact hl.trans this
  exact ⟨h.promises' hc hs hl hl' hv, h.symm.promises' hc.symm hs hl' hl hv⟩

end Flick.Contract
