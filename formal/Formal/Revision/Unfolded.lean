import Formal.Revision.Obligations
import Formal.Revision.Same

/-!
# A callee by its contract and by its body

A contract does not say which value a function returns. So **own** knows a callee by its contract
and **body** unfolds it (`docs/formal/revision-comparison.md` §4). Both are about the same values:
the program in which every contracted function is a plain definition (`Program.unfolded`) computes
what the program does (`Run.unfolded`), and what a contract promises is true of the value found
there (`Own.unfolded`).
-/

namespace Flick.Contract

/-- The program without its contracts: each function is a definition that a caller unfolds. -/
def Program.unfolded (P : Program) : Program where
  data := P.data
  defs := P.fns.map (fun f => (.value f.1, lams (f.2.params.map (·.1)) f.2.body)) ++ P.defs
  fns := []

variable {P : Program}

theorem lookup_fns {f : Name} {rest : List (Def × Term)} : (fns : List (Name × Fn)) →
    (fns.map (fun f => (Def.value f.1, lams (f.2.params.map (·.1)) f.2.body)) ++ rest).lookup
      (.value f) = match fns.lookup f with
        | some g => some (lams (g.params.map (·.1)) g.body)
        | none => rest.lookup (.value f)
  | [] => rfl
  | (k, g) :: fns => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons, lookup_fns fns]
    by_cases h : f = k
    · subst h; simp
    · have h₁ : (f == k) = false := by simpa using h
      have h₂ : (Def.value f == Def.value k) = false := by simpa using h
      simp only [h₁, h₂]

theorem lookup_methods {d : Def} (hd : ∀ f, d ≠ .value f) {rest : List (Def × Term)} :
    (fns : List (Name × Fn)) →
    (fns.map (fun f => (Def.value f.1, lams (f.2.params.map (·.1)) f.2.body)) ++ rest).lookup
      d = rest.lookup d
  | [] => rfl
  | (k, g) :: fns => by
    have h : (d == Def.value k) = false := by simpa using hd k
    simp only [List.map_cons, List.cons_append, List.lookup_cons, h, lookup_methods hd fns]

theorem code_unfolded (d : Def) : P.unfolded.code? d = P.code? d := by
  cases d with
  | value f => exact lookup_fns P.fns
  | method _ | operator _ => exact lookup_methods (by simp) P.fns

/-- Programs with the same code under every name, whatever the contracts. -/
theorem Matches.of_code {P Q : Program} (h : ∀ d, Q.code? d = P.code? d) :
    Matches P Q (fun _ => True) (fun _ => False) fun _ _ => True :=
  ⟨fun d _ _ t ht => ⟨fun _ _ => trivial, t, (h d).trans ht, rfl⟩, fun _ h => h.elim⟩

theorem Run.of_code {P Q : Program} (h : ∀ d, Q.code? d = P.code? d) {a : Arith} {env : ValEnv}
    {t : Term} {v : Val} (henv : Val.plainAll (env.map (·.2))) (hv : v.plain)
    (hr : Run P (.term a env t) v) : Run Q (.term a env t) v := by
  obtain ⟨w, hw, halike⟩ := Run.alike (.of_code h) (Within.all.mpr hr)
    (.term (env' := env) t t rfl (fun _ _ => trivial) (.of_plain _ henv))
  exact halike.eq v (.inl hv) ▸ hw

/-- **Unfolding every contracted function changes no value.** -/
theorem Run.unfolded {a : Arith} {env : ValEnv} {t : Term} {v : Val}
    (henv : Val.plainAll (env.map (·.2))) (hv : v.plain) :
    Run P (.term a env t) v ↔ Run P.unfolded (.term a env t) v :=
  ⟨.of_code code_unfolded henv hv, .of_code (fun d => (code_unfolded d).symm) henv hv⟩

/-- **What a contract promises is true of the value that unfolding finds.** -/
theorem Own.unfolded {a : Arith} {g : Fn} (h : Own a P g) {vals : List Val} {v : Val}
    (hvals : Val.plainAll vals) (hallows : Allows a P g.toSpec vals) (hv : v.plain)
    (hg : Yields P.unfolded g vals v) : HasTy P v g.result ∧ Promises a P g.toSpec vals v := by
  obtain ⟨w, hw, hty, hp⟩ := h vals hallows
  have henv : Val.plainAll ((g.env vals).map (·.2)) := by
    have hl : vals.length = g.params.length := by simpa using hallows.1.length
    rw [Spec.env_values hl, Val.plainAll_iff]
    simpa using Val.plainAll_iff.mp hvals
  exact (Run.det hw ((Run.unfolded henv hv).mpr hg)) ▸ ⟨hty, hp⟩

end Flick.Contract
