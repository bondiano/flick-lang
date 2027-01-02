import Formal.Equiv.StepMatch

/-!
# Contextual equivalence: a term and what its pure steps give

The steps of a dictionary (`DStep`) unfold a global, reduce a β-redex on a value to a value and
project a method, in place inside an application or a projection. Replacing a closed term by the
one it steps to, in the holes of a typed program, keeps the program typed (`Typ.fill`) and the
literals it ends with (`Ends.fill`). So two terms that such steps take to one term are
contextually equivalent (`ctxEquiv_of_steps`): the two programs a context builds around them step,
hole by hole, to one program, and typing holds on the whole way.
-/

namespace Flick.Equiv

open Flick.Elab (Star)

variable {S : Sig} {e₁ e₂ : Tm}

/-- What replacing `e₁` by `e₂` in the holes of a typed program needs: closed source terms, `e₂`
typed wherever `e₁` is, and `e₁` neither a value nor a record nor arms. -/
structure Fill (S : Sig) (e₁ e₂ : Tm) : Prop where
  typ : ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ e₁ J → Typ S Ψ Θ Γ e₂ J
  noValue : ¬ Value e₁
  field : ∀ l, e₁.field l = none
  unguarded₁ : e₁.unguarded = []
  unguarded₂ : e₂.unguarded = []
  armOf₁ : ∀ o, e₁.armOf o = none
  armOf₂ : ∀ o, e₂.armOf o = none
  src₁ : e₁.Src
  src₂ : e₂.Src
  closed₁ : e₁.Closed
  closed₂ : e₂.Closed

theorem Ctx.has {C₁ C₂ : Tm} (h₁ : ∀ s, ¬ e₁.Has s) (h₂ : ∀ s, ¬ e₂.Has s)
    (h : Ctx e₁ e₂ C₁ C₂) (s : Site) : C₂.Has s ↔ C₁.Has s := by
  induction h <;> simp_all [Tm.Has]

theorem Ctx.free {C₁ C₂ : Tm} (h₁ : e₁.Closed) (h₂ : e₂.Closed) (h : Ctx e₁ e₂ C₁ C₂) :
    ∀ j, C₂.Free j ↔ C₁.Free j := by
  induction h <;> intro j <;> simp_all [Tm.Free, h₁ j, h₂ j]

theorem Ctx.unguarded {C₁ C₂ : Tm} (h₁ : e₁.unguarded = []) (h₂ : e₂.unguarded = [])
    (h : Ctx e₁ e₂ C₁ C₂) : C₂.unguarded = C₁.unguarded := by
  induction h <;> simp_all [Tm.unguarded]

theorem Ctx.armOf {C₁ C₂ : Tm} (h₁ : ∀ o, e₁.armOf o = none) (h₂ : ∀ o, e₂.armOf o = none)
    (h : Ctx e₁ e₂ C₁ C₂) {o : Name} : (C₂.armOf o).isSome = (C₁.armOf o).isSome := by
  induction h with
  | hole => rw [h₁, h₂]
  | acons => simp only [Tm.armOf]; split <;> simp_all
  | _ => rfl

/-- **A typed source program whose holes are filled by a term typed as the first one is** is typed
as the program is. -/
theorem _root_.Flick.Typ.fill (hU : Fill S e₁ e₂) {Ψ Θ Γ C J} (h : Typ S Ψ Θ Γ C J) :
    C.Src → ∀ {C'}, Ctx e₁ e₂ C C' → Typ S Ψ Θ Γ C' J := by
  have hh := fun {C C'} (h : Ctx e₁ e₂ C C') => h.has hU.src₁.noHas hU.src₂.noHas
  have noIns : ∀ {C C' : Tm}, Ctx e₁ e₂ C C' → C.NoIns → C'.NoIns := fun h hn h' =>
    hn ((hh h _).mp h')
  have hfr := fun {C C'} (h : Ctx e₁ e₂ C C') => h.free hU.closed₁ hU.closed₂
  have fits : ∀ {θ : Atom → Ty} {C C' : Tm}, Ctx e₁ e₂ C C' → Fits θ C' → Fits θ C := by
    intro θ C C' h; simp only [Fits, hh h]; exact id
  induction h with
  | conv _ he ih => intro hs _ hc; exact .conv (ih hs hc) he
  | errVal _ hE hr ih => intro hs _ hc; exact .errVal (ih hs hc) hE hr
  | funcRef _ hcl ih =>
    intro hs _ hc; exact .funcRef (ih hs hc) fun i hi => hcl i ((hfr hc i).mp hi)
  | allI hv _ ih => intro hs _ hc; exact .allI (hc.value hU.noValue hv) (ih hs hc)
  | var hi hts hH hT => intro _ _ hc; cases hc <;> first
      | exact .var hi hts hH hT | exact hU.typ (.var hi hts hH hT)
  | allVar hi hk hcs => intro _ _ hc; cases hc <;> first
      | exact .allVar hi hk hcs | exact hU.typ (.allVar hi hk hcs)
  | lit => intro _ _ hc; cases hc <;> first | exact .lit | exact hU.typ .lit
  | const h₁ hT => intro _ _ hc; cases hc <;> first
      | exact .const h₁ hT | exact hU.typ (.const h₁ hT)
  | ctor hK hk hH hT => intro _ _ hc; cases hc <;> first
      | exact .ctor hK hk hH hT | exact hU.typ (.ctor hK hk hH hT)
  | rnil => intro _ _ hc; cases hc <;> first | exact .rnil | exact hU.typ .rnil
  | anil => intro _ _ hc; cases hc <;> first | exact .anil | exact hU.typ .anil
  | todo => intro _ _ hc; cases hc <;> first | exact .todo | exact hU.typ .todo
  | dnil => intro _ _ hc; cases hc <;> first | exact .dnil | exact hU.typ .dnil
  | hanil => intro _ _ hc; cases hc <;> first | exact .hanil | exact hU.typ .hanil
  | hnil hH => intro _ _ hc; cases hc <;> first | exact .hnil hH | exact hU.typ (.hnil hH)
  | perform hus hop hT => intro _ _ hc; cases hc <;> first
      | exact .perform hus hop hT | exact hU.typ (.perform hus hop hT)
  | glob hσ hts hH hT => intro _ _ hc; cases hc <;> first
      | exact .glob hσ hts hH hT | exact hU.typ (.glob hσ hts hH hT)
  | lam h₁ hn hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.lam h₁ hn hT)
    | lam c => exact .lam (ih hs c) (noIns c hn) hT
  | app h₁ h₂ hψ hT ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.app h₁ h₂ hψ hT)
    | app c₁ c₂ => exact .app (ih₁ hs.1 c₁) (ih₂ hs.2 c₂) hψ hT
  | let_ h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.let_ h₁ h₂)
    | let_ c₁ c₂ => exact .let_ (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | letGen h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.letGen h₁ h₂)
    | let_ c₁ c₂ => exact .letGen (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | letrec h₁ hn h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.letrec h₁ hn h₂)
    | letrec c₁ c₂ => exact .letrec (ih₁ hs.1 c₁) (noIns c₁ hn) (ih₂ hs.2 c₂)
  | fix h₁ hn hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.fix h₁ hn hT)
    | fix c => exact .fix (ih hs c) (noIns c hn) hT
  | rcons hR hl h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.rcons hR hl h₁ h₂)
    | rcons c₁ c₂ => exact .rcons hR hl (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | proj h₁ hf hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.proj h₁ hf hT)
    | proj c => exact .proj (ih hs c) hf hT
  | update h₁ hf h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.update h₁ hf h₂)
    | update c₁ c₂ => exact .update (ih₁ hs.1 c₁) hf (ih₂ hs.2 c₂)
  | match_ h₁ h₂ hcv ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.match_ h₁ h₂ hcv)
    | match_ c₁ c₂ =>
      refine .match_ (ih₁ hs.1 c₁) (ih₂ hs.2 c₂) ?_
      rw [c₂.unguarded hU.unguarded₁ hU.unguarded₂]
      exact hcv.imp id fun ⟨hv, p, hp, hm⟩ => ⟨c₁.value hU.noValue hv, p, hp,
        h₂.arm_match_ctx hU.noValue hU.field rfl hv (h₁.valueAny hv .pure) hp hm c₁⟩
  | acons hp h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.acons hp h₁ h₂)
    | acons c₁ c₂ => exact .acons hp (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | aref hK hE hn hf hl hpA hbA h₂ ihA ihr =>
    intro hs _ hc
    generalize hq : Pat.spine _ _ = q at hc
    cases hc with
    | hole => subst hq; exact hU.typ (.aref hK hE hn hf hl hpA hbA h₂)
    | acons c₁ c₂ =>
      subst hq
      exact .aref hK hE (noIns c₁ hn) (fun i h => hf i ((hfr c₁ i).mp h))
        (fun l h => hl l ((hh c₁ _).mp h)) (fun θ hθ hu => hpA θ (fits c₁ hθ) hu)
        (fun θ hθ hu => ihA θ (fits c₁ hθ) hu hs.1 c₁) (ihr hs.2 c₂)
  | aguard hp h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.aguard hp h₁ h₂ h₃)
    | aguard c₁ c₂ c₃ => exact .aguard hp (ih₁ hs.1 c₁) (ih₂ hs.2.1 c₂) (ih₃ hs.2.2 c₃)
  | task h₁ hψ hn hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.task h₁ hψ hn hT)
    | task c => exact .task (ih hs c) hψ (noIns c hn) hT
  | await h₁ hφ hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.await h₁ hφ hT)
    | await c => exact .await (ih hs c) hφ hT
  | lazy h₁ hψ hn hφ ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.lazy h₁ hψ hn hφ)
    | lazy c => exact .lazy (ih hs c) hψ (noIns c hn) hφ
  | force h₁ hφ hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.force h₁ hφ hT)
    | force c => exact .force (ih hs c) hφ hT
  | raise h₁ hφ ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.raise h₁ hφ)
    | raise c => exact .raise (ih hs c) hφ
  | raiseAdt h₁ hE hφ ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.raiseAdt h₁ hE hφ)
    | raise c => exact .raiseAdt (ih hs c) hE hφ
  | tryR h₁ h₂ hφ hs' ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.tryR h₁ h₂ hφ hs')
    | try_ c₁ c₂ => exact .tryR (ih₁ hs.1 c₁) (ih₂ hs.2 c₂) hφ hs'
  | tryP h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.tryP h₁ h₂)
    | try_ c₁ c₂ => exact .tryP (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | handle hv h₁ hE hr h₂ hcv ha hφ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.handle hv h₁ hE hr h₂ hcv ha hφ)
    | handle c₁ c₂ =>
      exact .handle (c₁.value hU.noValue hv) (ih₁ hs.1 c₁) hE hr (ih₂ hs.2 c₂) hcv ha hφ
  | hcons hp h₁ h₂ hH ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.hcons hp h₁ h₂ hH)
    | acons c₁ c₂ => exact .hcons hp (ih₁ hs.1 c₁) (ih₂ hs.2 c₂) hH
  | hguard hp h₁ h₂ h₃ hH ih₁ ih₂ ih₃ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.hguard hp h₁ h₂ h₃ hH)
    | aguard c₁ c₂ c₃ => exact .hguard hp (ih₁ hs.1 c₁) (ih₂ hs.2.1 c₂) (ih₃ hs.2.2 c₃) hH
  | scope hn hF h₁ hφ' hφ hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.scope hn hF h₁ hφ' hφ hT)
    | scope c => exact .scope (noIns c hn) hF (ih hs c) hφ' hφ hT
  | drec h₁ hk h₂ hn hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.drec h₁ hk h₂ hn hT)
    | drec c => exact .drec h₁ hk (ih hs c) (noIns c hn) hT
  | dcons h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.dcons h₁ h₂)
    | rcons c₁ c₂ => exact .dcons (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | dproj h₁ hd hk hl hts hH hT ih =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.dproj h₁ hd hk hl hts hH hT)
    | proj c => exact .dproj (ih hs c) hd hk hl hts hH hT
  | hatail hus hop h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    generalize hq : Pat.spine _ _ = q at hc
    cases hc with
    | hole => subst hq; exact hU.typ (.hatail hus hop h₁ h₂)
    | acons c₁ c₂ => subst hq; exact .hatail hus hop (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | haabort hus hop h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    generalize hq : Pat.spine _ _ = q at hc
    cases hc with
    | hole => subst hq; exact hU.typ (.haabort hus hop h₁ h₂)
    | acons c₁ c₂ => subst hq; exact .haabort hus hop (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | hactl hus hop h₁ h₂ ih₁ ih₂ =>
    intro hs _ hc
    generalize hq : Pat.spine _ _ = q at hc
    cases hc with
    | hole => subst hq; exact hU.typ (.hactl hus hop h₁ h₂)
    | acons c₁ c₂ => subst hq; exact .hactl hus hop (ih₁ hs.1 c₁) (ih₂ hs.2 c₂)
  | hdl hus h₁ hn h₂ hψ h₃ hφ₀ hOb hcv hφ hT ih₁ ih₂ ih₃ =>
    intro hs _ hc
    cases hc with
    | hole => exact hU.typ (.hdl hus h₁ hn h₂ hψ h₃ hφ₀ hOb hcv hφ hT)
    | hdl c₁ c₂ c₃ =>
      exact .hdl hus (ih₁ hs.1 c₁) (noIns c₁ hn) (ih₂ hs.2.1 c₂) hψ (ih₃ hs.2.2 c₃) hφ₀ hOb
        ⟨hcv.1, fun h => hcv.2 fun hc' => h fun o c a b ho => by
          rw [c₁.armOf hU.armOf₁ hU.armOf₂]; exact hc' o c a b ho⟩ hφ hT
  | _ => intro hs; exact hs.elim

/-- A third term in the holes of a context. -/
theorem Ctx.split {e : Tm} {C₁ C₂ : Tm} (h : Ctx e₁ e₂ C₁ C₂) :
    ∃ C, Ctx e₁ e C₁ C ∧ Ctx e e₂ C C₂ := by
  induction h with
  | hole => exact ⟨_, .hole, .hole⟩
  | var => exact ⟨_, .var, .var⟩
  | lit => exact ⟨_, .lit, .lit⟩
  | const => exact ⟨_, .const, .const⟩
  | ctor => exact ⟨_, .ctor, .ctor⟩
  | rnil => exact ⟨_, .rnil, .rnil⟩
  | anil => exact ⟨_, .anil, .anil⟩
  | todo => exact ⟨_, .todo, .todo⟩
  | glob => exact ⟨_, .glob, .glob⟩
  | lam _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .lam a, .lam b⟩
  | fix _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .fix a, .fix b⟩
  | task _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .task a, .task b⟩
  | await _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .await a, .await b⟩
  | lazy _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .lazy a, .lazy b⟩
  | force _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .force a, .force b⟩
  | raise _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .raise a, .raise b⟩
  | scope _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .scope a, .scope b⟩
  | proj _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .proj a, .proj b⟩
  | drec _ ih => obtain ⟨_, a, b⟩ := ih; exact ⟨_, .drec a, .drec b⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .app a a', .app b b'⟩
  | let_ _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .let_ a a', .let_ b b'⟩
  | letrec _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .letrec a a', .letrec b b'⟩
  | rcons _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .rcons a a', .rcons b b'⟩
  | update _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .update a a', .update b b'⟩
  | match_ _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .match_ a a', .match_ b b'⟩
  | acons _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .acons a a', .acons b b'⟩
  | try_ _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .try_ a a', .try_ b b'⟩
  | handle _ _ ih₁ ih₂ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; exact ⟨_, .handle a a', .handle b b'⟩
  | aguard _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; obtain ⟨_, a'', b''⟩ := ih₃
    exact ⟨_, .aguard a a' a'', .aguard b b' b''⟩
  | hdl _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, a, b⟩ := ih₁; obtain ⟨_, a', b'⟩ := ih₂; obtain ⟨_, a'', b''⟩ := ih₃
    exact ⟨_, .hdl a a' a'', .hdl b b' b''⟩

/-- A context in the holes of a context. -/
theorem Ctx.comp {m₁ m₂ C₁ C₂ : Tm} (h : Ctx e₁ e₂ C₁ C₂) (he : Ctx m₁ m₂ e₁ e₂) :
    Ctx m₁ m₂ C₁ C₂ := by
  induction h with
  | hole => exact he
  | _ => constructor <;> assumption

/-- One term in the holes of a context makes one program. -/
theorem Ctx.eq {e C₁ C₂ : Tm} (h : Ctx e e C₁ C₂) : C₁ = C₂ := by
  induction h <;> simp_all

section
variable {root : Roots}

/-- A step of a dictionary, in the holes of typed programs. -/
theorem DStep.fill (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src) {e e' : Tm}
    (h : DStep root e e') (hs : e.Src) (hc : e.Closed) : Fill S e e' where
  typ := h.typ hroot hR hs hc
  noValue := h.not_value
  field := by intro l; cases h <;> rfl
  unguarded₁ := by cases h <;> rfl
  unguarded₂ := by
    cases h with
    | glob _ hv | beta _ hv | field _ hv => exact hv.unguarded
    | _ => rfl
  armOf₁ := by intro o; cases h <;> rfl
  armOf₂ := by
    cases h with
    | glob _ hv | beta _ hv | field _ hv => exact hv.armOf
    | _ => intro _; rfl
  src₁ := hs
  src₂ := h.src hR hs
  closed₁ := hc
  closed₂ := h.closed hroot hc

/-- A pure step of closed terms anywhere in a term, under binders as well, in any number of
places at once: what an optimizer that computes with known dictionaries does to a program. -/
inductive Rewrite (root : Roots) (C C' : Tm) : Prop
  | mk {e e' : Tm} : DStep root e e' → e.Src → e.Closed → Ctx e e' C C' → Rewrite root C C'

/-- **A rewrite keeps a typed program typed, and the literals it ends with.** -/
theorem Rewrite.prog {C C' : Tm} (h : Rewrite root C C') (p : Prog S root C) (hs : C.Src) :
    Prog S root C' ∧ C'.Src ∧ ∀ o, Ends root C o ↔ Ends root C' o := by
  obtain ⟨hd, hes, hec, hc⟩ := h
  have hU := hd.fill p.1 p.2.1.2 hes hec
  have hs' : C'.Src := hc.src hU.src₂
  have p' : Prog S root C' := by
    obtain ⟨hroot, hrs, hb, t, φ, ht, hyf, hφ⟩ := p
    exact ⟨hroot, hrs, fun q h => hb q ((hc.has hes.noHas hU.src₂.noHas _).mp h), t, φ,
      ht.fill hU hs hc, hyf, hφ⟩
  have sim := fun {x} hx => hd.sim p.1 p.2.1.2 hes (x := x) hx
  exact ⟨p', hs', fun o =>
    ⟨Ends.sim (hc.sim_of (fun hx _ _ => (sim hx).1) hU.src₂ (by decide) p.noLzTop p'.noLzTop) p p'
        hs.noSettle hs'.noSettle,
      Ends.sim (hc.symm.sim_of (fun hx _ _ => (sim hx).2) hes (by decide) p'.noLzTop p.noLzTop)
        p' p hs'.noSettle hs.noSettle⟩⟩

/-- Rewriting what stands in the holes of a program rewrites the program. -/
theorem Rewrite.steps_ctx {e e₂ : Tm} (h : Star (Rewrite root) e₁ e) :
    ∀ {C₁ C₂}, Ctx e₁ e₂ C₁ C₂ → Prog S root C₁ → C₁.Src →
      ∃ C, Ctx e e₂ C C₂ ∧ Prog S root C ∧ ∀ o, Ends root C₁ o ↔ Ends root C o := by
  induction h with
  | refl => exact fun hc p _ => ⟨_, hc, p, fun _ => .rfl⟩
  | @step _ a _ hr _ ih =>
    intro C₁ C₂ hc p hs
    obtain ⟨D, h₁, h₂⟩ := hc.split (e := a)
    obtain ⟨hd, hes, hec, hc'⟩ := hr
    obtain ⟨p', hs', ho⟩ := (Rewrite.mk hd hes hec (h₁.comp hc')).prog p hs
    obtain ⟨C, hC, q, ho'⟩ := ih h₂ p' hs'
    exact ⟨C, hC, q, fun o => (ho o).trans (ho' o)⟩

/-- The steps of a closed source term are rewrites of it. -/
theorem DStep.rewrites (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src)
    {e e' : Tm} (h : Star (DStep root) e e') : e.Src → e.Closed → Star (Rewrite root) e e' := by
  induction h with
  | refl => exact fun _ _ => .refl
  | step s _ ih =>
    exact fun hs hc => .step (.mk s hs hc .hole) (ih (s.src hR hs) (s.closed hroot hc))

end

/-- **Two terms that pure steps of closed terms take to one term are contextually equivalent**:
the programs a context builds around them step, hole by hole, to one program. -/
theorem ctxEquiv_of_rewrites (h₁ : e₁.Src) (h₂ : e₂.Src)
    (h : ∀ root, RootTy S root → root.Src →
      ∃ e, Star (Rewrite root) e₁ e ∧ Star (Rewrite root) e₂ e) : CtxEquiv S e₁ e₂ := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨e, hs₁, hs₂⟩ := h root p₁.1 p₁.2.1
  obtain ⟨C, hC, -, ho⟩ := Rewrite.steps_ctx hs₁ hc p₁ (hc.symm.src h₁)
  obtain ⟨C', hC', -, ho'⟩ := Rewrite.steps_ctx hs₂ hC.symm p₂ (hc.src h₂)
  rw [ho, ho', hC'.eq]

end Flick.Equiv
