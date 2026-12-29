import Formal.Contract.Assume

/-!
# New unknowns, and the shapes of old ones

- `fresh_sound`: an unknown of a type stands for whichever value of the type a run has there.
- `split_sound`: a value of a data type is made by one of its constructors, so one of the
  branches is the path of the run.
- `int_sound`, `formula_sound`: what the checker reads as a number or as a condition is one.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth Paths

variable {P : Program} {W V : World} {st : State}

/-! ## Unknowns -/

/-- `W` with one more integer. -/
def World.addInt (W : World) (n : Int) : World :=
  { W with vars := W.vars + 1, int := fun x => if x = W.vars then n else W.int x }

/-- `W` with one more value. -/
def World.addVal (W : World) (v : Val) : World :=
  { W with syms := W.syms + 1, val := fun i => if i = W.syms then v else W.val i }

theorem World.le_addInt (W : World) (n : Int) : W.le (W.addInt n) where
  vars := Nat.le_succ _
  syms := Nat.le_refl _
  int x hx := by simp only [addInt]; rw [ite_eq_right (Nat.ne_of_lt hx)]
  val _ _ := rfl

theorem World.le_addVal (W : World) (v : Val) : W.le (W.addVal v) where
  vars := Nat.le_refl _
  syms := Nat.le_succ _
  int _ _ := rfl
  val i hi := by simp only [addVal]; rw [ite_eq_right (Nat.ne_of_lt hi)]

theorem fix_var {x : Nat} {a c : Int} (hx : x < W.vars) : W.Fix ⟨[(x, a)], c⟩ := fun V hV => by
  simp [Linear.eval, sum, hV.int x hx]

theorem At.addInt {n : Int} (h : At P W st) (hn : inRange 32 true n) :
    At P (W.addInt n) { st with path := { st.path with
      vars := st.path.vars + 1, facts := st.path.facts ++ bounds st.path.vars } } where
  facts f hf := by
    have hk := h.toKnows.grow (W.le_addInt n)
    have hr := inRange_iff.mp hn
    have hx : W.vars < (W.addInt n).vars := Nat.lt_succ_self _
    rcases List.mem_append.mp hf with hf | hf
    · exact hk.facts f hf
    · rw [h.vars] at hf
      simp only [bounds, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨by simp only [Linear.eval, sum, World.addInt, ite_true]; omega, fix_var hx⟩
      · exact ⟨by simp only [Linear.eval, sum, World.addInt, ite_true]; omega, fix_var hx⟩
  bools := (h.toKnows.grow (W.le_addInt n)).bools
  refined := (h.toKnows.grow (W.le_addInt n)).refined
  vars := congrArg (· + 1) h.vars
  syms := h.syms

theorem At.addVal {v : Val} (h : At P W st) :
    At P (W.addVal v) { st with syms := st.syms + 1 } where
  toKnows := { h.toKnows.grow (W.le_addVal v) with }
  vars := h.vars
  syms := congrArg (· + 1) h.syms

theorem Den.unknown {v : Val} {t : Ty} {k : Kind} (h : At P W st) (hv : HasTy P v t) :
    Den P (W.addVal v) k (.sym st.syms t) v := by
  simp only [Den, h.syms]
  exact ⟨Nat.lt_succ_self _, by simp [World.addVal], hv⟩

/-- What a new unknown has to be: any value of its type, of every kind. -/
def FreshAt (P : Program) (W : World) (st : State) (s : Sym) (v : Val) : Prop :=
  ∃ V, W.le V ∧ At P V st ∧ Den P V .data s v

mutual
theorem fresh_sound : (t : Ty) → (v : Val) → {W : World} → {st st' : State} → {s : Sym} →
    At P W st → HasTy P v t → st.fresh t = .ok (s, st') → FreshAt P W st' s v
  | .int, .int n, W, st, st', s, h, hv, heq => by
    simp only [State.fresh, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [HasTy] at hv
    refine ⟨W.addInt n, W.le_addInt n, h.addInt hv, ?_⟩
    simp only [Den]
    exact ⟨by simp [Linear.eval, sum, World.addInt, h.vars],
      fix_var (h.vars ▸ Nat.lt_succ_self _), fun _ => hv⟩
  | .bool, .bool b, W, st, st', s, h, _, heq => by
    simp only [State.fresh, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨W.addVal (.bool b), W.le_addVal _, h.addVal, ?_⟩
    simp only [Den, Formula.Is, Formula.eval, Formula.Fix, World.bool, h.syms]
    exact ⟨by simp [World.addVal], Nat.lt_succ_self _⟩
  | .unit, .unit, W, st, st', s, h, _, heq => by
    simp only [State.fresh, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨W, .refl W, h, by simp only [Den]⟩
  | .tuple ts, .con c vs, W, st, st', s, h, hv, heq => by
    simp only [State.fresh] at heq
    obtain ⟨⟨ss, st₁⟩, h1, heq⟩ := bind_ok heq
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [HasTy] at hv
    obtain ⟨V, hle, hat, hd⟩ := freshAll_sound ts vs h hv.2 h1
    exact ⟨V, hle, hat, by simp only [Den]; exact ⟨hv.1, hd⟩⟩
  | .data .., v, W, st, st', s, h, hv, heq | .rigid _, v, W, st, st', s, h, hv, heq
  | .fn .., v, W, st, st', s, h, hv, heq => by
    simp only [State.fresh, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨W.addVal v, W.le_addVal v, h.addVal, .unknown h hv⟩
  | .refused, _, _, _, _, _, _, _, heq => by simp [State.fresh] at heq
  | .int, .bool _, _, _, _, _, _, hv, _ | .int, .unit, _, _, _, _, _, hv, _
  | .int, .con .., _, _, _, _, _, hv, _ | .int, .clo .., _, _, _, _, _, hv, _
  | .int, .fn .., _, _, _, _, _, hv, _ | .bool, .int _, _, _, _, _, _, hv, _
  | .bool, .unit, _, _, _, _, _, hv, _ | .bool, .con .., _, _, _, _, _, hv, _
  | .bool, .clo .., _, _, _, _, _, hv, _ | .bool, .fn .., _, _, _, _, _, hv, _
  | .unit, .int _, _, _, _, _, _, hv, _ | .unit, .bool _, _, _, _, _, _, hv, _
  | .unit, .con .., _, _, _, _, _, hv, _ | .unit, .clo .., _, _, _, _, _, hv, _
  | .unit, .fn .., _, _, _, _, _, hv, _ | .tuple _, .int _, _, _, _, _, _, hv, _
  | .tuple _, .bool _, _, _, _, _, _, hv, _ | .tuple _, .unit, _, _, _, _, _, hv, _
  | .tuple _, .clo .., _, _, _, _, _, hv, _ | .tuple _, .fn .., _, _, _, _, _, hv, _ => by
    simp only [HasTy] at hv
theorem freshAll_sound : (ts : List Ty) → (vs : List Val) → {W : World} → {st st' : State} →
    {ss : List Sym} → At P W st → HasTys P vs ts → st.freshAll ts = .ok (ss, st') →
    ∃ V, W.le V ∧ At P V st' ∧ Dens P V .data ss vs
  | [], [], W, st, st', ss, h, _, heq => by
    simp only [State.freshAll, Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨W, .refl W, h, by simp only [Dens]⟩
  | t :: ts, v :: vs, W, st, st', ss, h, hv, heq => by
    simp only [HasTys] at hv
    simp only [State.freshAll] at heq
    obtain ⟨⟨s, st₁⟩, h1, heq⟩ := bind_ok heq
    obtain ⟨⟨ss, st₂⟩, h2, heq⟩ := bind_ok heq
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨V, hle, hat, hd⟩ := fresh_sound t v h hv.1 h1
    obtain ⟨U, hle', hat', hds⟩ := freshAll_sound ts vs hat hv.2 h2
    exact ⟨U, hle.trans hle', hat', by simp only [Dens]; exact ⟨hd.grow hle', hds⟩⟩
  | [], _ :: _, _, _, _, _, _, hv, _ | _ :: _, [], _, _, _, _, _, hv, _ => by
    simp only [HasTys] at hv
end

/-! ## Refined values -/

theorem At.refine {id : Nat} {c : Ctor} {args : List Sym} {vs : List Val} (h : At P W st)
    (hid : id < W.syms) (hv : W.val id = .con c vs) (hd : Dens P W .data args vs) :
    At P W (st.refine id c args) where
  facts := h.facts
  bools := h.bools
  refined r hr := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hid, vs, hv, hd⟩
    · exact h.refined r hr
  vars := h.vars
  syms := h.syms

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    {l : List (α × β)} → l.lookup a = some b → (a, b) ∈ l
  | (x, y) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next hx => simp only [Option.some.injEq] at h; simp [h, beq_iff_eq.mp hx]
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

variable {k : Kind}

theorem Knows.head {s : Sym} {v : Val} (h : Knows P W st) (hd : Den P W k s v) :
    Den P W k (st.head s) v := by
  unfold State.head
  split
  · split
    · next c args hr =>
      obtain ⟨-, vs, hv, hs⟩ := h.refined _ (mem_of_lookup hr)
      simp only [Den] at hd
      rw [← hd.2.1, hv]
      simp only [Den]
      exact ⟨trivial, hs.weaken k.data_le⟩
    · exact hd
  · exact hd

theorem int_sound {s : Sym} {v : Val} {f : Linear} (h : Knows P W st) (hd : Den P W k s v)
    (hf : st.int s = .ok f) :
    ∃ n, v = .int n ∧ f.eval W.int = n ∧ W.Fix f ∧ (k.ranged = true → inRange 32 true n) := by
  have hd := h.head hd
  unfold State.int at hf
  split at hf
  · next hs =>
    simp only [Except.ok.injEq] at hf
    subst hf
    rw [hs] at hd
    cases v <;> simp only [Den] at hd
    exact ⟨_, rfl, hd⟩
  · simp at hf

theorem formula_sound {s : Sym} {v : Val} {f : Formula} (h : Knows P W st)
    (hd : Den P W k s v) (hf : st.formula s = .ok f) : ∃ b, v = .bool b ∧ f.Is W b := by
  have hd := h.head hd
  unfold State.formula at hf
  split at hf
  · next hs =>
    simp only [Except.ok.injEq] at hf
    subst hf; rw [hs] at hd
    cases v <;> simp only [Den] at hd
    exact ⟨_, rfl, by simp [Formula.Is, Formula.eval, Formula.Fix, hd]⟩
  · next hs =>
    simp only [Except.ok.injEq] at hf
    subst hf; rw [hs] at hd
    cases v <;> simp only [Den] at hd
    exact ⟨_, rfl, by simp [Formula.Is, Formula.eval, Formula.Fix, hd]⟩
  · next hs =>
    simp only [Except.ok.injEq] at hf
    subst hf; rw [hs] at hd
    cases v <;> simp only [Den] at hd
    exact ⟨_, rfl, hd⟩
  · next hs =>
    simp only [Except.ok.injEq] at hf
    subst hf; rw [hs] at hd
    simp only [Den] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    cases v <;> simp only [HasTy] at h3
    exact ⟨_, rfl, by simp [Formula.eval, World.bool, h2], h1⟩
  · simp at hf

theorem Den.ofFormula {f : Formula} {b : Bool} (h : f.Is W b) : Den P W k f.toSym (.bool b) := by
  unfold Formula.toSym
  split
  · simp only [Den]; exact h.1.symm
  · simp only [Den]; exact h.1.symm
  · simp only [Den]; exact h

theorem exists_zip {α β : Type} {a : α} : {xs : List α} → {ys : List β} → a ∈ xs →
    ys.length = xs.length → ∃ b, (a, b) ∈ xs.zip ys
  | _ :: _, y :: _, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := exists_zip h (Nat.succ.inj hl)
      exact ⟨b, by simp [hb]⟩
  | _ :: _, [], _, hl => by simp at hl

variable {K : Known}

/-- One branch for each constructor covers every value of the type. -/
theorem split_sound {id : Nat} {d : Name} {args : List Ty} {cert : Cert}
    (hdata : ∀ d, K.data d = P.decl? d) (h : At P W st) (hid : id < W.syms)
    (hty : HasTy P (W.val id) (.data d args)) :
    (split K id d args st cert).Hits fun n => ∃ V, W.le V ∧ At P V n.1 := by
  unfold split
  rw [hdata]
  split
  · exact .fail
  · next decl hdecl =>
    split
    · exact .fail
    · split
      · next branches =>
        split
        · next hlen =>
          cases hv : W.val id <;> rw [hv] at hty <;> simp only [HasTy] at hty
          next c vs =>
          obtain ⟨decl', k', ts, hdecl', hk, rfl, hts⟩ := hty
          rw [hdecl, Option.some.injEq] at hdecl'
          subst hdecl'
          obtain ⟨⟨found, cert⟩, hmem⟩ := exists_zip hk hlen
          refine .each hmem ?_
          simp only
          split
          · refine .bind (.of fun a ha => ha) fun ⟨ss, st'⟩ hs => ?_
            obtain ⟨V, hle, hat, hd⟩ := freshAll_sound _ vs h hts hs
            exact .pure ⟨V, hle, hat.refine (Nat.lt_of_lt_of_le hid hle.syms)
              ((hle.val id hid).trans hv) hd⟩
          · exact .fail
        · exact .fail
      · exact .fail

end Flick.Contract
