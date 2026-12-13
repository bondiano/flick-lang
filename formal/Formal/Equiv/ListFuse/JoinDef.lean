import Formal.Equiv.ListFuse.BadDrec

namespace Flick.Equiv

section PureJoin

open Flick.Elab

mutual
/-- Two terms join-related modulo closed pure `(a, b)` pairs evaluating to `v`, with `.drec` spines
matching structurally and dead `.acons` branches abstracted by `HasBadDrecOuter`. -/
inductive JoinTm (v : Tm) : Tm → Tm → Prop
  | var {i} : JoinTm v (.var i) (.var i)
  | lam {b₁ b₂} : JoinTm v b₁ b₂ → JoinTm v (.lam b₁) (.lam b₂)
  | app {f₁ f₂ a₁ a₂} : JoinTm v f₁ f₂ → JoinTm v a₁ a₂ → JoinTm v (.app f₁ a₁) (.app f₂ a₂)
  | let_ {e₁ e₂ b₁ b₂} : JoinTm v e₁ e₂ → JoinTm v b₁ b₂ → JoinTm v (.let_ e₁ b₁) (.let_ e₂ b₂)
  | letrec {f₁ f₂ b₁ b₂} : JoinTm v f₁ f₂ → JoinTm v b₁ b₂ → JoinTm v (.letrec f₁ b₁) (.letrec f₂ b₂)
  | fix {f₁ f₂} : JoinTm v f₁ f₂ → JoinTm v (.fix f₁) (.fix f₂)
  | lit {l} : JoinTm v (.lit l) (.lit l)
  | loc {l} : JoinTm v (.loc l) (.loc l)
  | const {c} : JoinTm v (.const c) (.const c)
  | ctor {K} : JoinTm v (.ctor K) (.ctor K)
  | rnil : JoinTm v .rnil .rnil
  | rcons {l e₁ e₂ r₁ r₂} : JoinTm v e₁ e₂ → JoinTm v r₁ r₂ →
      JoinTm v (.rcons l e₁ r₁) (.rcons l e₂ r₂)
  | proj {e₁ e₂ l} : JoinTm v e₁ e₂ → JoinTm v (.proj e₁ l) (.proj e₂ l)
  | update {e₁ e₂ l u₁ u₂} : JoinTm v e₁ e₂ → JoinTm v u₁ u₂ →
      JoinTm v (.update e₁ l u₁) (.update e₂ l u₂)
  | match_ {e₁ e₂ al₁ al₂} : JoinTm v e₁ e₂ → JoinTm v al₁ al₂ →
      JoinTm v (.match_ e₁ al₁) (.match_ e₂ al₂)
  | anil : JoinTm v .anil .anil
  | acons {p b₁ b₂ r₁ r₂} : JoinTm v b₁ b₂ → JoinTm v r₁ r₂ →
      JoinTm v (.acons p b₁ r₁) (.acons p b₂ r₂)
  | aconsD {p b₁ b₂ r₁ r₂} : b₁.HasBadDrecOuter → JoinTm v r₁ r₂ →
      JoinTm v (.acons p b₁ r₁) (.acons p b₂ r₂)
  | aguard {p g₁ g₂ b₁ b₂ r₁ r₂} : JoinTm v g₁ g₂ → JoinTm v b₁ b₂ → JoinTm v r₁ r₂ →
      JoinTm v (.aguard p g₁ b₁ r₁) (.aguard p g₂ b₂ r₂)
  | todo : JoinTm v .todo .todo
  | task {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.task e₁) (.task e₂)
  | await {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.await e₁) (.await e₂)
  | lazy {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.lazy e₁) (.lazy e₂)
  | force {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.force e₁) (.force e₂)
  | raise {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.raise e₁) (.raise e₂)
  | try_ {e₁ e₂ al₁ al₂} : JoinTm v e₁ e₂ → JoinTm v al₁ al₂ →
      JoinTm v (.try_ e₁ al₁) (.try_ e₂ al₂)
  | handle {w₁ w₂ al₁ al₂} : JoinTm v w₁ w₂ → JoinTm v al₁ al₂ →
      JoinTm v (.handle w₁ al₁) (.handle w₂ al₂)
  | scope {e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.scope e₁) (.scope e₂)
  | inside {p e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.inside p e₁) (.inside p e₂)
  | cap {p} : JoinTm v (.cap p) (.cap p)
  | own {p} : JoinTm v (.own p) (.own p)
  | drec {c r₁ r₂} : DrecJoin v r₁ r₂ → JoinTm v (.drec c r₁) (.drec c r₂)
  | glob {g} : JoinTm v (.glob g) (.glob g)
  | hdl {E al₁ al₂ r₁ r₂ e₁ e₂} : JoinTm v al₁ al₂ → JoinTm v r₁ r₂ → JoinTm v e₁ e₂ →
      JoinTm v (.hdl E al₁ r₁ e₁) (.hdl E al₂ r₂ e₂)
  | hwith {p ℓ E al₁ al₂ r₁ r₂ e₁ e₂} : JoinTm v al₁ al₂ → JoinTm v r₁ r₂ → JoinTm v e₁ e₂ →
      JoinTm v (.hwith p ℓ E al₁ r₁ e₁) (.hwith p ℓ E al₂ r₂ e₂)
  | hctl {p ℓ κ tl E al₁ al₂ r₁ r₂ a₁ a₂ k₁ k₂} :
      JoinTm v al₁ al₂ → JoinTm v r₁ r₂ → JoinTm v a₁ a₂ → JoinTm v k₁ k₂ →
      JoinTm v (.hctl p ℓ κ tl E al₁ r₁ a₁ k₁) (.hctl p ℓ κ tl E al₂ r₂ a₂ k₂)
  | hres {p ℓ a₁ a₂ b₁ b₂} : JoinTm v a₁ a₂ → JoinTm v b₁ b₂ →
      JoinTm v (.hres p ℓ a₁ b₁) (.hres p ℓ a₂ b₂)
  | hdone {p a₁ a₂} : JoinTm v a₁ a₂ → JoinTm v (.hdone p a₁) (.hdone p a₂)
  | unw {p ℓ a₁ a₂} : JoinTm v a₁ a₂ → JoinTm v (.unw p ℓ a₁) (.unw p ℓ a₂)
  | kont {p ℓ} : JoinTm v (.kont p ℓ) (.kont p ℓ)
  | hole {p} : JoinTm v (.hole p) (.hole p)
  | hkeep {q ℓ E al₁ al₂ e₁ e₂} : JoinTm v al₁ al₂ → JoinTm v e₁ e₂ →
      JoinTm v (.hkeep q ℓ E al₁ e₁) (.hkeep q ℓ E al₂ e₂)
  | hkarm {q ℓ E al₁ al₂ a₁ a₂ k₁ k₂} : JoinTm v al₁ al₂ → JoinTm v a₁ a₂ → JoinTm v k₁ k₂ →
      JoinTm v (.hkarm q ℓ E al₁ a₁ k₁) (.hkarm q ℓ E al₂ a₂ k₂)
  | settle {ℓ e₁ e₂} : JoinTm v e₁ e₂ → JoinTm v (.settle ℓ e₁) (.settle ℓ e₂)
  | pair {a b : Tm} : a.Closed → b.Closed → ¬ Value a →
      PSteps emptyRoots a v → PSteps emptyRoots b v → JoinTm v a b

/-- Well-formed `.drec` spine relation: no non-value `.pair` stands on the `.rcons` spine. -/
inductive DrecJoin (v : Tm) : Tm → Tm → Prop
  | rnil : DrecJoin v .rnil .rnil
  | var {i} : DrecJoin v (.var i) (.var i)
  | rcons {l e₁ e₂ r₁ r₂} : JoinTm v e₁ e₂ → DrecJoin v r₁ r₂ →
      DrecJoin v (.rcons l e₁ r₁) (.rcons l e₂ r₂)
  | val {r₁ r₂} : Value r₁ → JoinTm v r₁ r₂ → DrecJoin v r₁ r₂
end

mutual
theorem DrecJoin.refl (v : Tm) : ∀ r : Tm, ¬ r.BadDrecSpine → ¬ r.HasBadDrecOuter →
    DrecJoin v r r := by
  intro r hsp ho
  cases r with
  | rnil => exact .rnil
  | var => exact .var
  | rcons _ e r' =>
    exact .rcons (JoinTm.refl v e (fun h => ho (.inl h)))
      (DrecJoin.refl v r' hsp (fun h => ho (.inr h)))
  | _ => exact (hsp trivial).elim

theorem JoinTm.refl (v : Tm) : ∀ t : Tm, ¬ t.HasBadDrecOuter → JoinTm v t t := by
  intro t ht
  cases t with
  | var => exact .var
  | lit => exact .lit
  | loc => exact .loc
  | const => exact .const
  | ctor => exact .ctor
  | rnil => exact .rnil
  | anil => exact .anil
  | todo => exact .todo
  | cap => exact .cap
  | own => exact .own
  | glob => exact .glob
  | kont => exact .kont
  | hole => exact .hole
  | drec _ r =>
    exact .drec (DrecJoin.refl v r (fun h => ht (.inl h)) (fun h => ht (.inr h)))
  | acons p b r =>
    by_cases hb : b.HasBadDrecOuter
    · exact .aconsD hb (JoinTm.refl v r ht)
    · exact .acons (JoinTm.refl v b hb) (JoinTm.refl v r ht)
  | lam b => exact .lam (JoinTm.refl v b ht)
  | fix f => exact .fix (JoinTm.refl v f ht)
  | task e => exact .task (JoinTm.refl v e ht)
  | await e => exact .await (JoinTm.refl v e ht)
  | lazy e => exact .lazy (JoinTm.refl v e ht)
  | force e => exact .force (JoinTm.refl v e ht)
  | raise e => exact .raise (JoinTm.refl v e ht)
  | scope e => exact .scope (JoinTm.refl v e ht)
  | inside _ e => exact .inside (JoinTm.refl v e ht)
  | proj e _ => exact .proj (JoinTm.refl v e ht)
  | hdone _ a => exact .hdone (JoinTm.refl v a ht)
  | unw _ _ a => exact .unw (JoinTm.refl v a ht)
  | settle _ e => exact .settle (JoinTm.refl v e ht)
  | app a b => exact .app (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | let_ a b => exact .let_ (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | letrec a b => exact .letrec (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | rcons _ a b => exact .rcons (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | update a _ b => exact .update (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | match_ a b => exact .match_ (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | try_ a b => exact .try_ (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | handle a b => exact .handle (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | hres _ _ a b => exact .hres (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | hkeep _ _ _ a b => exact .hkeep (JoinTm.refl v a (fun h => ht (.inl h))) (JoinTm.refl v b (fun h => ht (.inr h)))
  | aguard _ g b r =>
    exact .aguard (JoinTm.refl v g (fun h => ht (.inl h)))
      (JoinTm.refl v b (fun h => ht (.inr (.inl h))))
      (JoinTm.refl v r (fun h => ht (.inr (.inr h))))
  | hdl _ al r e =>
    exact .hdl (JoinTm.refl v al (fun h => ht (.inl h)))
      (JoinTm.refl v r (fun h => ht (.inr (.inl h))))
      (JoinTm.refl v e (fun h => ht (.inr (.inr h))))
  | hwith _ _ _ al r e =>
    exact .hwith (JoinTm.refl v al (fun h => ht (.inl h)))
      (JoinTm.refl v r (fun h => ht (.inr (.inl h))))
      (JoinTm.refl v e (fun h => ht (.inr (.inr h))))
  | hkarm _ _ _ al a k =>
    exact .hkarm (JoinTm.refl v al (fun h => ht (.inl h)))
      (JoinTm.refl v a (fun h => ht (.inr (.inl h))))
      (JoinTm.refl v k (fun h => ht (.inr (.inr h))))
  | hctl _ _ _ _ _ al r a k =>
    exact .hctl (JoinTm.refl v al (fun h => ht (.inl h)))
      (JoinTm.refl v r (fun h => ht (.inr (.inl h))))
      (JoinTm.refl v a (fun h => ht (.inr (.inr (.inl h)))))
      (JoinTm.refl v k (fun h => ht (.inr (.inr (.inr h)))))
end

theorem DrecJoin.to_join {v r₁ r₂ : Tm} (h : DrecJoin v r₁ r₂) : JoinTm v r₁ r₂ := by
  cases h with
  | rnil => exact .rnil
  | var => exact .var
  | rcons h₁ h₂ => exact .rcons h₁ h₂.to_join
  | val _ hj => exact hj

theorem JoinTm.of_ctx {v e₁ e₂ : Tm} (hj : JoinTm v e₁ e₂) (hbad : e₁.BadDrecSpine) :
    ∀ {C₁ C₂ : Tm}, Ctx e₁ e₂ C₁ C₂ → ¬ C₁.HasBadDrecOuter → JoinTm v C₁ C₂ := by
  have hboth : ∀ {C₁ C₂ : Tm}, Ctx e₁ e₂ C₁ C₂ →
      (¬ C₁.HasBadDrecOuter → JoinTm v C₁ C₂) ∧
      (¬ C₁.BadDrecSpine → ¬ C₁.HasBadDrecOuter → DrecJoin v C₁ C₂) := by
    intro C₁ C₂ hc
    induction hc with
    | hole =>
      exact ⟨fun _ => hj, fun hr _ => (hr hbad).elim⟩
    | var => exact ⟨fun _ => .var, fun _ _ => .var⟩
    | lit => exact ⟨fun _ => .lit, fun h _ => (h trivial).elim⟩
    | const => exact ⟨fun _ => .const, fun h _ => (h trivial).elim⟩
    | ctor => exact ⟨fun _ => .ctor, fun h _ => (h trivial).elim⟩
    | rnil => exact ⟨fun _ => .rnil, fun _ _ => .rnil⟩
    | anil => exact ⟨fun _ => .anil, fun h _ => (h trivial).elim⟩
    | todo => exact ⟨fun _ => .todo, fun h _ => (h trivial).elim⟩
    | glob => exact ⟨fun _ => .glob, fun h _ => (h trivial).elim⟩
    | lam _ ih => exact ⟨fun h => .lam (ih.1 h), fun h _ => (h trivial).elim⟩
    | fix _ ih => exact ⟨fun h => .fix (ih.1 h), fun h _ => (h trivial).elim⟩
    | task _ ih => exact ⟨fun h => .task (ih.1 h), fun h _ => (h trivial).elim⟩
    | await _ ih => exact ⟨fun h => .await (ih.1 h), fun h _ => (h trivial).elim⟩
    | lazy _ ih => exact ⟨fun h => .lazy (ih.1 h), fun h _ => (h trivial).elim⟩
    | force _ ih => exact ⟨fun h => .force (ih.1 h), fun h _ => (h trivial).elim⟩
    | raise _ ih => exact ⟨fun h => .raise (ih.1 h), fun h _ => (h trivial).elim⟩
    | scope _ ih => exact ⟨fun h => .scope (ih.1 h), fun h _ => (h trivial).elim⟩
    | proj _ ih => exact ⟨fun h => .proj (ih.1 h), fun h _ => (h trivial).elim⟩
    | drec _ ih =>
      refine ⟨fun h => .drec (ih.2 (fun hs => h (.inl hs)) (fun ho => h (.inr ho))),
        fun h _ => (h trivial).elim⟩
    | app _ _ ih₁ ih₂ =>
      exact ⟨fun h => .app (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | let_ _ _ ih₁ ih₂ =>
      exact ⟨fun h => .let_ (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | letrec _ _ ih₁ ih₂ =>
      exact ⟨fun h => .letrec (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | rcons _ _ ih₁ ih₂ =>
      exact ⟨fun h => .rcons (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun hs h => .rcons (ih₁.1 (fun ha => h (.inl ha))) (ih₂.2 hs (fun hb => h (.inr hb)))⟩
    | update _ _ ih₁ ih₂ =>
      exact ⟨fun h => .update (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | match_ _ _ ih₁ ih₂ =>
      exact ⟨fun h => .match_ (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | @acons p b₁ b₂ r₁ r₂ _ _ ihb ihr =>
      refine ⟨fun h => ?_, fun h _ => (h trivial).elim⟩
      by_cases hb : b₁.HasBadDrecOuter
      · exact .aconsD hb (ihr.1 h)
      · exact .acons (ihb.1 hb) (ihr.1 h)
    | aguard _ _ _ ih₁ ih₂ ih₃ =>
      exact ⟨fun h => .aguard (ih₁.1 (fun ha => h (.inl ha)))
        (ih₂.1 (fun hb => h (.inr (.inl hb)))) (ih₃.1 (fun hc => h (.inr (.inr hc)))),
        fun h _ => (h trivial).elim⟩
    | try_ _ _ ih₁ ih₂ =>
      exact ⟨fun h => .try_ (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | handle _ _ ih₁ ih₂ =>
      exact ⟨fun h => .handle (ih₁.1 (fun ha => h (.inl ha))) (ih₂.1 (fun hb => h (.inr hb))),
        fun h _ => (h trivial).elim⟩
    | hdl _ _ _ ih₁ ih₂ ih₃ =>
      exact ⟨fun h => .hdl (ih₁.1 (fun ha => h (.inl ha)))
        (ih₂.1 (fun hb => h (.inr (.inl hb)))) (ih₃.1 (fun hc => h (.inr (.inr hc)))),
        fun h _ => (h trivial).elim⟩
  intro C₁ C₂ hc hno
  exact (hboth hc).1 hno


end PureJoin

end Flick.Equiv
