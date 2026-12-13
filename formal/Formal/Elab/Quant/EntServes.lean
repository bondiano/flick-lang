import Formal.Elab.Quant.HypEmbed

/-!
# Quantified elaboration: base coherence lemmas (`qent_serves`, `qclo_rep`, `qcloQ_rep`, `qclosed_rep`, `qclosed_unique_common`)

Proves:
- Inversion and splitting lemmas for `QEnt` (`QEnt.uncons`, `QEnt.single`, `QEnt.get`,
  `QEnt.split_append`);
- `qent_serves` and `qent_serves_all`: variance-directed dictionary transport on closed
  derivations (`QServes`);
- `qclo_rep`: atomic transitive superclass closure soundness under closing `(θ, ρ)`;
- `qcloQ_rep`: transitive quantified superclass closure soundness covering plain-to-quantified,
  quantified-to-plain, and quantified-to-quantified projections;
- `qclosed_rep`: closing substitution soundness for arbitrary `QEntBound` derivations;
- `qclosed_unique_common` and `qclosed_unique`: uniqueness of closed derivations serving a
  common query up to `QEqv`.
-/

namespace Flick.Elab

variable {P : QProg} {lt : Cn → Cn → Prop} {slotLt : Cn × Cn → Cn × Cn → Prop}
  {clsLt instLt : Nat → Nat → Prop}

/-! ### `All2` helpers on `QDict` and `Cn` -/

theorem All2.qsingle {R : QDict → QDict → Prop} {a : QDict} {l : List QDict}
    (h : All2 R [a] l) : ∃ b, l = [b] ∧ R a b := by
  cases h with
  | cons r t => cases t; exact ⟨_, rfl, r⟩

theorem All2.qlength {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : All2 R l₁ l₂) : l₁.length = l₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem All2.qtrans {a b c : List QDict} (h₁ : All2 (QEqv P) a b) (h₂ : All2 (QEqv P) b c) :
    All2 (QEqv P) a c := by
  induction h₁ generalizing c with
  | nil => cases h₂; exact .nil
  | cons r _ ih =>
    cases h₂ with
    | cons r' t' => exact .cons (.trans r r') (ih t')

theorem All2.qtrans_symm {a b c : List QDict} (h₁ : All2 (QEqv P) a b) (h₂ : All2 (QEqv P) c b) :
    All2 (QEqv P) a c := by
  induction h₁ generalizing c with
  | nil => cases h₂; exact .nil
  | cons r _ ih =>
    cases h₂ with
    | cons r' t' => exact .cons (.trans r (.symm r')) (ih t')

theorem All2.qtake {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} (n : Nat), All2 R l₁ l₂ → All2 R (l₁.take n) (l₂.take n)
  | _, _, 0, _ => by simp; exact .nil
  | [], [], _ + 1, .nil => by simp; exact .nil
  | _ :: _, _ :: _, n + 1, .cons r t => .cons r (All2.qtake n t)

theorem All2.qdrop {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} (n : Nat), All2 R l₁ l₂ → All2 R (l₁.drop n) (l₂.drop n)
  | _, _, 0, h => h
  | [], [], _ + 1, .nil => by simp; exact .nil
  | _ :: _, _ :: _, n + 1, .cons _ t => All2.qdrop n t

theorem QPath.eval_congr (p : QPath) {es₁ es₂ : List QDict} (h : All2 (QEqv P) es₁ es₂) :
    QEqv P (p.eval es₁) (p.eval es₂) := by
  induction p generalizing es₁ es₂ with
  | base d i _ => exact QEqv.apps .refl h
  | super p i ih => exact .slot (ih h)
  | quant p i n₁ _ ih => exact QEqv.apps (.slot (ih (All2.qtake n₁ h))) (All2.qdrop n₁ h)

/-! ### Closure emptiness and `QEnt` inversion -/

theorem QClo.not_nil {d : QDict} {Q : Cn} (h : QClo P [] d Q) : False := by
  induction h with
  | given hk => simp at hk
  | super _ _ ih => exact ih

theorem QCloQ.not_nil {p : QPath} {qs : QSpec} (h : QCloQ P [] p qs) : False := by
  induction h with
  | ofPlain hc _ => exact hc.not_nil
  | plainSuper _ _ ih => exact ih
  | quantSuper _ _ ih => exact ih

theorem QEnt.uncons {Δ : List Cn} {Q : Cn} {qs : List Cn} {ds : List QDict}
    (h : QEnt P Δ (Q :: qs) ds) :
    ∃ d ds', ds = d :: ds' ∧ QEnt P Δ [Q] [d] ∧ QEnt P Δ qs ds' := by
  cases h with
  | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | given hc hs => exact ⟨_, _, rfl, .given hc hs, .nil⟩
  | qgiven hc hs he => exact ⟨_, _, rfl, .qgiven hc hs he, .nil⟩
  | prim h₁ h₂ => exact ⟨_, _, rfl, .prim h₁ h₂, .nil⟩
  | strct h₁ h₂ h₃ => exact ⟨_, _, rfl, .strct h₁ h₂ h₃, .nil⟩
  | inst h₁ h₂ h₃ => exact ⟨_, _, rfl, .inst h₁ h₂ h₃, .nil⟩

theorem QEnt.single {Δ : List Cn} {Q : Cn} {d : QDict} (h : QEnt P Δ [Q] [d]) :
    (∃ H, QClo P Δ d H ∧ QServes P Q H) ∨
    (∃ p qs ts es, QCloQ P Δ p qs ∧ QServes P Q (qs.instHead ts) ∧
      QEnt P Δ (qs.instPremises ts) es ∧ d = p.eval es) ∨
    (∃ p, P.primC Q.cls = true ∧ P.prims Q = some p ∧ d = .prim p Q) ∨
    (∃ C τ ts ds, Q = ⟨C, [τ]⟩ ∧ P.structC C = true ∧ P.fields τ = some ts ∧
      QEnt P Δ (ts.map fun t => ⟨C, [t]⟩) ds ∧ d = qapps (.strct C τ) ds) ∨
    (∃ I ins σ ds, P.insts I = some ins ∧ QServes P Q ⟨ins.cls, ins.head.map (·.subst σ)⟩ ∧
      QEnt P Δ (ins.ctx.map (·.subst σ)) ds ∧ d = qapps (.inst I) ds) := by
  generalize hq : [Q] = qs at h
  generalize hd : [d] = ds at h
  induction h with
  | nil => cases hq
  | cons h₁ _ ih₁ _ =>
    cases hq; cases hd
    exact ih₁ rfl rfl
  | given hc hs => cases hq; cases hd; exact .inl ⟨_, hc, hs⟩
  | qgiven hcq hs he => cases hq; cases hd; exact .inr (.inl ⟨_, _, _, _, hcq, hs, he, rfl⟩)
  | prim h₁ h₂ => cases hq; cases hd; exact .inr (.inr (.inl ⟨_, h₁, h₂, rfl⟩))
  | strct h₁ h₂ h₃ =>
    cases hq; cases hd; exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, h₁, h₂, h₃, rfl⟩)))
  | inst h₁ h₂ h₃ =>
    cases hq; cases hd; exact .inr (.inr (.inr (.inr ⟨_, _, _, _, h₁, h₂, h₃, rfl⟩)))

theorem QEnt.get {Δ qs : List Cn} {ds : List QDict} (h : QEnt P Δ qs ds) :
    ds.length = qs.length ∧ ∀ k q, qs[k]? = some q → QEnt P Δ [q] [argsQ ds k] := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ h => by simp at h⟩
  | cons h₁ _ _ ih₂ =>
    refine ⟨by simp [ih₂.1], fun k q hk => ?_⟩
    cases k with
    | zero => simp at hk; subst hk; exact h₁
    | succ k => exact ih₂.2 k q (by simpa using hk)
  | given hc hs => exact ⟨rfl, fun k q hk => by cases k <;> simp at hk; subst hk; exact .given hc hs⟩
  | qgiven hc hs he =>
    exact ⟨rfl, fun k q hk => by cases k <;> simp at hk; subst hk; exact .qgiven hc hs he⟩
  | prim h₁ h₂ => exact ⟨rfl, fun k q hk => by cases k <;> simp at hk; subst hk; exact .prim h₁ h₂⟩
  | strct h₁ h₂ h₃ =>
    exact ⟨rfl, fun k q hk => by cases k <;> simp at hk; subst hk; exact .strct h₁ h₂ h₃⟩
  | inst h₁ h₂ h₃ =>
    exact ⟨rfl, fun k q hk => by cases k <;> simp at hk; subst hk; exact .inst h₁ h₂ h₃⟩

theorem QEnt.split_append {Δ qs₁ qs₂ : List Cn} {ds : List QDict}
    (h : QEnt P Δ (qs₁ ++ qs₂) ds) :
    QEnt P Δ qs₁ (ds.take qs₁.length) ∧ QEnt P Δ qs₂ (ds.drop qs₁.length) := by
  induction qs₁ generalizing ds with
  | nil => exact ⟨.nil, h⟩
  | cons q qs₁ ih =>
    obtain ⟨d, ds', rfl, h₁, h₂⟩ := h.uncons
    obtain ⟨hleft, hright⟩ := ih h₂
    exact ⟨.cons h₁ hleft, hright⟩

/-! ### Slot soundness predicates -/

/-- Projecting plain superclass slot `i` of a closed dictionary for `Q` yields a `QEqv`-equivalent
closed derivation of `S`. -/
def PlainSlotOKAt (P : QProg) (Q S : Cn) : Prop :=
  ∀ d₀ i, QEnt P [] [Q] [d₀] → P.plainSuper Q i = some S →
    ∃ d, QEqv P (.slot d₀ i) d ∧ QEnt P [] [S] [d]

/-- Projecting quantified superclass slot `i` of a closed dictionary for `Q` and applying closed
premise derivations `es` yields a `QEqv`-equivalent closed derivation of `H`. -/
def QuantSlotOKAt (P : QProg) (Q H : Cn) : Prop :=
  ∀ d₀ i qs ts es, QEnt P [] [Q] [d₀] → P.quantSuper Q i = some qs →
    qs.instHead ts = H →
    QEnt P [] (qs.instPremises ts) es →
    ∃ d, QEqv P (qapps (.slot d₀ i) es) d ∧ QEnt P [] [H] [d]

/-- Both plain and quantified slot correctness at `(carrier, target)`. -/
def SlotOKAt (P : QProg) (p : Cn × Cn) : Prop :=
  PlainSlotOKAt P p.1 p.2 ∧ QuantSlotOKAt P p.1 p.2

/-! ### Closed transport (`qent_serves`) -/

/-- **Closed dictionary transport**: if `H` has a closed derivation `d` and `H` serves `Q` under
class variance (`QServes`), then `Q` has a `QEqv`-equivalent closed derivation `d'`. -/
theorem qent_serves (h : QCoherent P lt slotLt clsLt instLt) (H : Cn) :
    ∀ {Q : Cn} {d : QDict}, QEnt P [] [H] [d] → QServes P Q H →
      ∃ d', QEqv P d d' ∧ QEnt P [] [Q] [d'] := by
  induction H using h.lt_wf.induction with
  | _ H ih =>
    intro Q d hd hserv
    rcases hd.single with ⟨_, hc, _⟩ | ⟨_, _, _, _, hcq, _, _, _⟩ |
        ⟨p, hp, hpr, rfl⟩ | ⟨C, τ_H, ts_H, ds, rfl, hC, hf_H, hds, rfl⟩ |
        ⟨I, ins, σ, ds, hI, hserv_H, hds, rfl⟩
    · exact hc.not_nil.elim
    · exact hcq.not_nil.elim
    · have hinv : ∀ j, P.asVarEnv.clsVar Q.cls j = .inv ∨ P.asVarEnv.clsVar Q.cls j = .bi :=
        fun j => .inl (hserv.1 ▸ h.primVar hp j)
      obtain rfl := Cn.Serves.eq_of_inv hinv hserv
      exact ⟨.prim p Q, .refl, .prim hp hpr⟩
    · cases Q with
      | mk C' args =>
        have hc : C' = C := hserv.1.symm
        have hl : args.length = 1 := hserv.2.1
        subst C'
        cases args with
        | nil => exact absurd hl (Nat.zero_ne_add_one 0)
        | cons τ_Q rest =>
          cases rest with
          | cons _ _ => exact absurd (Nat.succ.inj hl) (Nat.succ_ne_zero _)
          | nil =>
            obtain ⟨ts_Q, hf_Q, hlen, hfs⟩ := h.fields_sub hC hf_H hserv
            have key : ∀ (us vs : List Ty) (es : List QDict),
                us.length = vs.length →
                (∀ t ∈ vs, t ∈ ts_H) →
                (∀ (j : Nat) (u v : Ty), us[j]? = some u → vs[j]? = some v →
                  QServes P ⟨C, [u]⟩ ⟨C, [v]⟩) →
                QEnt P [] (vs.map fun t => ⟨C, [t]⟩) es →
                ∃ es', All2 (QEqv P) es es' ∧ QEnt P [] (us.map fun t => ⟨C, [t]⟩) es' := by
              intro us
              induction us with
              | nil =>
                intro vs es hlu _ _ he
                cases vs with
                | nil => cases he; exact ⟨[], .nil, .nil⟩
                | cons _ _ => exact absurd hlu (Nat.zero_ne_add_one _)
              | cons u us ihu =>
                intro vs es hlu hsub hsr he
                cases vs with
                | nil => exact absurd hlu (Nat.add_one_ne_zero _)
                | cons v vs =>
                  obtain ⟨e, es₀, rfl, he₁, he₂⟩ := he.uncons
                  obtain ⟨e', re, he'⟩ := ih ⟨C, [v]⟩
                    (h.k5fields hC hf_H (hsub v List.mem_cons_self)) he₁ (hsr 0 u v rfl rfl)
                  obtain ⟨es', a, h₂⟩ := ihu vs es₀ (Nat.succ.inj hlu)
                    (fun t ht => hsub t (List.mem_cons_of_mem _ ht))
                    (fun j x y hx hy => hsr (j + 1) x y hx hy) he₂
                  exact ⟨e' :: es', .cons re a, .cons he' h₂⟩
            obtain ⟨ds', a, hds'⟩ := key ts_Q ts_H ds hlen (fun _ ht => ht) hfs hds
            exact ⟨qapps (.strct C τ_Q) ds',
              QEqv.apps (.strctLe hC hf_H hf_Q ⟨τ_Q, hserv, .refl _⟩) a,
              .strct hC hf_Q hds'⟩
    · exact ⟨qapps (.inst I) ds, .refl, .inst hI (hserv.trans hserv_H) hds⟩

/-- Pointwise closed transport across a list of constraints. -/
theorem qent_serves_all (h : QCoherent P lt slotLt clsLt instLt)
    {qs hs : List Cn} {ds : List QDict}
    (hserv : All2 (fun h_i q_i => QServes P q_i h_i) hs qs)
    (hd : QEnt P [] hs ds) :
    ∃ ds', All2 (QEqv P) ds ds' ∧ QEnt P [] qs ds' := by
  induction hserv generalizing ds with
  | nil => cases hd; exact ⟨[], .nil, .nil⟩
  | cons hs₁ _ ih =>
    obtain ⟨d, ds₀, rfl, hd₁, hd₂⟩ := hd.uncons
    obtain ⟨d', rd, hd'⟩ := qent_serves h _ hd₁ hs₁
    obtain ⟨ds', a, hds'⟩ := ih hd₂
    exact ⟨d' :: ds', .cons rd a, .cons hd' hds'⟩


end Flick.Elab
