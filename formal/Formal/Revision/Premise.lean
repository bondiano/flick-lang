import Formal.Revision.Claim

/-!
# Clauses that are admitted under clauses of the other revision

A clause of the new contract may have a value only where the old contract allows the arguments. So
the checker is asked again, and is given the clauses of the other revision to assume. `premised` is
that contract: in front are the clauses assumed, closed, for the program has not their
definitions, and then those to admit as they are written. `Admitted.decided` is what it shows.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-! ## A program that knows more data types -/

/-- The program with these declarations of data types. -/
def Program.withData (P : Program) (data : List (Name × Decl)) : Program := { P with data }

variable {ρ : Rules} {P : Program} {data : List (Name × Decl)} {j : Job} {v : Val}

/-- A run does not ask for declarations. -/
theorem RunWith.withData (h : RunWith ρ P j v) : RunWith ρ (P.withData data) j v := by
  induction h with
  | var h => exact .var h
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | con => exact .con
  | lam => exact .lam
  | add _ _ h h₁ h₂ => exact .add h₁ h₂ h
  | sub _ _ h h₁ h₂ => exact .sub h₁ h₂ h
  | neg _ h h₁ => exact .neg h₁ h
  | cmp _ _ h₁ h₂ => exact .cmp h₁ h₂
  | boolEq _ _ h₁ h₂ => exact .boolEq h₁ h₂
  | tagEq _ _ h₁ h₂ => exact .tagEq h₁ h₂
  | not _ h => exact .not h
  | and _ h => exact .and h
  | or _ h => exact .or h
  | ite _ _ h₁ h₂ => exact .ite h₁ h₂
  | bind _ _ h₁ h₂ => exact .bind h₁ h₂
  | case _ _ h₁ h₂ => exact .case h₁ h₂
  | app _ _ _ h₁ h₂ h₃ => exact .app h₁ h₂ h₃
  | fn h h' => exact .fn h h'
  | const h h' _ ih => exact .const h h' ih
  | value h h' _ ih => exact .value h h' ih
  | method h _ ih => exact .method h ih
  | operator h _ ih => exact .operator h ih
  | beta _ h => exact .beta h
  | fill h => exact .fill h
  | more h h' => exact .more h h'
  | call h h' _ ih => exact .call h h' ih
  | hit h _ ih => exact .hit h ih
  | miss h _ ih => exact .miss h ih

theorem RunWith.of_withData (h : RunWith ρ (P.withData data) j v) : RunWith ρ P j v :=
  h.withData (data := P.data)

/-- Whatever the functions of the program take and return is declared in `data` as it was. -/
structure Widens (P : Program) (data : List (Name × Decl)) (T : Name → Prop) : Prop where
  same : SameTypes P (P.withData data) T
  types : ∀ f g, P.fn? f = some g → ∀ d ∈ Ty.datasAll (g.params.map (·.2)) ++ g.result.datas, T d

variable {T : Name → Prop}

/-- So a contract that is met is met there. -/
theorem MeetsWith.withData (hT : Widens P data T) {f : Name} {g : Fn} (hf : P.fn? f = some g)
    (h : MeetsWith ρ P g) : MeetsWith ρ (P.withData data) g := by
  have hd := hT.types f g hf
  simp only [List.mem_append] at hd
  intro args hargs env hreq
  obtain ⟨v, hv, hty, hens⟩ := h args
    (HasTys.same hT.same.symm args _ rfl (fun d h => hd d (.inl h)) hargs)
    fun r hr => (hreq r hr).of_withData
  exact ⟨v, hv.withData, HasTy.same hT.same v _ rfl (fun d h => hd d (.inr h)) hty,
    fun e he => let ⟨f, hf, h⟩ := hens e he; ⟨f, hf.withData, h.withData⟩⟩

/-- What a session accepts it checks with contracts that it accepts too. -/
theorem session_known {maxIndex fuel : Nat} {f : Name} {c : Coverage} :
    {certs : List (Name × Cert)} → {verified : List Name} →
    (f, .ok c) ∈ session P maxIndex fuel verified certs → ∃ known g cert, P.fn? f = some g ∧
      checkFn (P.known maxIndex known) fuel g cert = .ok c ∧ ∀ f' ∈ known, f' ∈ verified ∨
        ∃ c, (f', .ok c) ∈ session P maxIndex fuel verified certs
  | [], _, h => by simp [session] at h
  | (f₁, cert) :: rest, verified, h => by
    unfold session at h ⊢
    split at h <;> rename_i g hg
    · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
      obtain ⟨known, g, cert, hf, hok, hk⟩ := session_known h
      exact ⟨known, g, cert, hf, hok, fun f' h' => (hk f' h').imp_right
        fun ⟨c, h⟩ => ⟨c, .tail _ h⟩⟩
    · split at h <;> rename_i hok
      · rcases List.mem_cons.mp h with heq | h
        · simp only [Prod.mk.injEq, Except.ok.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨verified, g, cert, hg, hok, fun _ h => .inl h⟩
        · obtain ⟨known, g', cert', hf, hok', hk⟩ := session_known h
          refine ⟨known, g', cert', hf, hok', fun f' h' => ?_⟩
          rcases hk f' h' with h | ⟨c, h⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inr ⟨_, .head _⟩
            · exact .inl h
          · exact .inr ⟨c, .tail _ h⟩
      · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
        obtain ⟨known, g', cert', hf, hok', hk⟩ := session_known h
        exact ⟨known, g', cert', hf, hok', fun f' h' => (hk f' h').imp_right
          fun ⟨c, h⟩ => ⟨c, .tail _ h⟩⟩

/-- An accepted contract is met. -/
theorem session_meetsWith (hρ : ρ.Sound) {maxIndex fuel : Nat} {certs : List (Name × Cert)}
    {verified : List Name} (h : ∀ f ∈ verified, ∃ c, (f, .ok c) ∈ session P maxIndex fuel [] certs) :
    ∀ f ∈ verified, ∀ g, P.fn? f = some g → MeetsWith ρ P g := fun f hf g hg => by
  obtain ⟨c, hc⟩ := h f hf
  obtain ⟨K, hK, g', cert, hg', hok⟩ := session_checked hρ (by simp) hc
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  exact checkFn_sound hK hok

/-- So those that a session has accepted may be used in the next check, -/
theorem known_of_session (hρ : ρ.Sound) {maxIndex fuel : Nat} {certs : List (Name × Cert)}
    {verified : List Name} (h : ∀ f ∈ verified, ∃ c, (f, .ok c) ∈ session P maxIndex fuel [] certs) :
    (P.known maxIndex verified).Of ρ P := known_of hρ (session_meetsWith hρ h)

/-- and where more data types are declared. -/
theorem known_withData (hT : Widens P data T) (hρ : ρ.Sound) {maxIndex fuel : Nat}
    {certs : List (Name × Cert)} {verified : List Name}
    (h : ∀ f ∈ verified, ∃ c, (f, .ok c) ∈ session P maxIndex fuel [] certs) :
    ((P.withData data).known maxIndex verified).Of ρ (P.withData data) :=
  known_of hρ fun f hf g hg => (session_meetsWith hρ h f hf g hg).withData hT hg

/-! ## The contract that admits clauses -/

/-- The clauses `own`, to be admitted where those of `assumed` are true. -/
def premised (xs : List Name) (ts : List Ty) (assumed : List Claim) (own : List Term) : Fn where
  params := xs.zip ts
  result := .bool
  requires := assumed.map (·.closed xs) ++ own
  ensures := []
  body := .bool true

/-- **Each of the clauses is decided** at the stand-ins, where the clauses assumed and those in
front of it are true. -/
theorem Admitted.decided {R : Revised} {xs : List Name} {ts : List Ty} {assumed : List Claim}
    {own : List Term} {m : (Val → Val) → List Val} {ren : Name → Name}
    (h : Admitted (R.program.withData data) (premised xs ts assumed own).toSpec)
    (hxs : xs.Nodup) (hlen : xs.length = ts.length)
    (hty : HasTys (R.program.withData data) (m .standIn) ts)
    (hnames : ∀ c ∈ assumed, c.names.length ≤ xs.length) (hfit : ∀ c ∈ assumed, c.Fits m)
    (hassumed : ∀ c ∈ assumed, c.Holds .strict (m .standIn))
    {before : List Claim} {c : Claim} {after : List Claim}
    (heq : own.map (Claim.mk R ren xs) = before ++ c :: after)
    (hbefore : ∀ q ∈ before, q.Holds .strict (m .standIn)) : c.Decided (m .standIn) := by
  obtain ⟨before, rest, rfl, rfl, hrest⟩ := List.map_eq_append_iff.mp heq
  obtain ⟨r, after, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hrest
  have hfst : (premised xs ts assumed (before ++ r :: after)).params.map (·.1) = xs := by
    simp [premised, List.map_fst_zip, hlen]
  have hsnd : (premised xs ts assumed (before ++ r :: after)).params.map (·.2) = ts := by
    simp [premised, List.map_snd_zip, hlen]
  obtain ⟨b, hb⟩ := h (m .standIn) (by rwa [hsnd]) (assumed.map (·.closed xs) ++ before) r after
    (by simp [premised]) (by
      rw [hfst]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
        exact (hfit c hc).closed (hassumed c hc) (hnames c hc) (hlen.trans hty.length.symm)
          (bindAll_lookup hxs)
      · exact (hbefore _ (List.mem_map_of_mem hq)).withData)
  rw [hfst] at hb
  exact ⟨b, hb.of_withData⟩

/-- The `require` clauses of a function are decided at arguments of the parameters' types. -/
theorem Admitted.decided_alone {R : Revised} {vs : List Val} {ren : Name → Name}
    (h : Admitted R.program R.fn.toSpec)
    (hty : HasTys R.program (vs.take R.names.length) (R.fn.params.map (·.2)))
    {before : List Claim} {c : Claim} {after : List Claim}
    (heq : R.fn.requires.map (Claim.mk R ren R.names) = before ++ c :: after)
    (hbefore : ∀ q ∈ before, q.Holds .strict vs) : c.Decided vs := by
  obtain ⟨before, rest, hreq, rfl, hrest⟩ := List.map_eq_append_iff.mp heq
  obtain ⟨r, after, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hrest
  obtain ⟨b, hb⟩ := h _ hty before r after hreq fun q hq => by
    have := hbefore _ (List.mem_map_of_mem hq)
    simp only [Claim.Holds] at this
    rw [bindAll_take] at this
    exact this
  exact ⟨b, by simp only; rw [bindAll_take]; exact hb⟩

end Flick.Contract
