import Formal.Equiv.Eta
import Formal.PresSite

/-!
# Contextual equivalence: inlining a global

A global steps to its body, a closed value of its root (`Step.glob`). Unfolding it on one side
only is a pair of the simulation (`Sim.globA`, `Sim.globC`): the side that still names the global
unfolds it while the other waits, or catches up. So a typed program ends with the literals its
copy with the global `g` replaced by its body ends with (`Ends.inl`); the copy is typed as the
program is (`Typ.inl`).
-/

namespace Flick.Equiv

variable {S : Sig}

/-- `e` with the global `g` replaced by `v`. -/
def _root_.Flick.Tm.inl (e : Tm) (g : Nat) (v : Tm) : Tm :=
  match e with
  | .var i => .var i
  | .lam b => .lam (b.inl g v)
  | .app f a => .app (f.inl g v) (a.inl g v)
  | .let_ e b => .let_ (e.inl g v) (b.inl g v)
  | .letrec f b => .letrec (f.inl g v) (b.inl g v)
  | .fix f => .fix (f.inl g v)
  | .lit l => .lit l
  | .loc l => .loc l
  | .const c => .const c
  | .ctor K => .ctor K
  | .rnil => .rnil
  | .rcons l e r => .rcons l (e.inl g v) (r.inl g v)
  | .proj e l => .proj (e.inl g v) l
  | .update e l e' => .update (e.inl g v) l (e'.inl g v)
  | .match_ e al => .match_ (e.inl g v) (al.inl g v)
  | .anil => .anil
  | .acons p b r => .acons p (b.inl g v) (r.inl g v)
  | .aguard p gd b r => .aguard p (gd.inl g v) (b.inl g v) (r.inl g v)
  | .todo => .todo
  | .task e => .task (e.inl g v)
  | .await e => .await (e.inl g v)
  | .lazy e => .lazy (e.inl g v)
  | .force e => .force (e.inl g v)
  | .raise e => .raise (e.inl g v)
  | .try_ e al => .try_ (e.inl g v) (al.inl g v)
  | .handle w al => .handle (w.inl g v) (al.inl g v)
  | .scope e => .scope (e.inl g v)
  | .inside p e => .inside p (e.inl g v)
  | .cap p => .cap p
  | .own p => .own p
  | .drec c r => .drec c (r.inl g v)
  | .glob h => if h = g then v else .glob h
  | .hdl E al r e => .hdl E (al.inl g v) (r.inl g v) (e.inl g v)
  | .hwith p ℓ E al r e => .hwith p ℓ E (al.inl g v) (r.inl g v) (e.inl g v)
  | .hctl p ℓ κ tl E al r a k => .hctl p ℓ κ tl E (al.inl g v) (r.inl g v) (a.inl g v) (k.inl g v)
  | .hres p ℓ a b => .hres p ℓ (a.inl g v) (b.inl g v)
  | .hdone p a => .hdone p (a.inl g v)
  | .unw p ℓ a => .unw p ℓ (a.inl g v)
  | .kont p ℓ => .kont p ℓ
  | .hole p => .hole p
  | .hkeep q ℓ E al e => .hkeep q ℓ E (al.inl g v) (e.inl g v)
  | .hkarm q ℓ E al a k => .hkarm q ℓ E (al.inl g v) (a.inl g v) (k.inl g v)
  | .settle ℓ e => .settle ℓ (e.inl g v)

section
variable {g : Nat} {v : Tm}

theorem homo_inl : Homo (fun e => Tm.inl e g v) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => ⟨_, rfl⟩,
    fun _ => ⟨_, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨_, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem _root_.Flick.Tm.has_inl (hv : ∀ x, ¬ v.Has x) (s : Site) :
    ∀ e : Tm, (e.inl g v).Has s ↔ e.Has s := by
  intro e
  induction e <;> simp only [Tm.inl, Tm.Has] <;> (try split) <;> simp_all [Tm.Has]

theorem _root_.Flick.Tm.free_inl (hv : v.Closed) : ∀ (e : Tm) (j : Nat), (e.inl g v).Free j ↔ e.Free j := by
  intro e
  induction e <;> intro j <;> simp only [Tm.inl, Tm.Free] <;> (try split) <;>
    simp_all [Tm.Free, hv j]

theorem _root_.Flick.Tm.Src.inl (hv : v.Src) : ∀ {e : Tm}, e.Src → (e.inl g v).Src := by
  intro e
  induction e <;> intro h <;> simp only [Tm.inl, Tm.Src] at h ⊢ <;> (try split) <;> simp_all [Tm.Src]

theorem _root_.Flick.Tm.inl_rename (hv : v.Closed) :
    ∀ (e : Tm) (ξ : Nat → Nat), (e.rename ξ).inl g v = (e.inl g v).rename ξ := by
  intro e
  induction e with
  | glob h =>
    intro ξ; simp only [Tm.rename, Tm.inl]
    split
    · exact (hv.rename ξ).symm
    · rfl
  | _ => intro ξ; simp_all [Tm.rename, Tm.inl]

theorem _root_.Flick.Tm.unguarded_inl (hv : Value v) (A : Tm) : (A.inl g v).unguarded = A.unguarded := by
  induction A with
  | glob h =>
    simp only [Tm.inl]
    split
    · cases hv <;> rfl
    · rfl
  | _ => simp_all [Tm.inl, Tm.unguarded]

theorem _root_.Flick.Tm.armOf_inl (hv : Value v) {o : Name} :
    ∀ {al : Tm}, ((al.inl g v).armOf o).isSome = (al.armOf o).isSome := by
  intro al
  induction al with
  | acons p b r _ ih =>
    simp only [Tm.inl, Tm.armOf]
    split <;> simp_all
  | _ => simp only [Tm.inl, Tm.armOf] <;> (try split) <;> simp [Tm.armOf] <;> cases hv <;> rfl

end

/-- **The copy of a typed source term with a global inlined is typed** as the term is: the body
of the global is typed at each instance of its scheme (`glob_preservation`), closed. -/
theorem _root_.Flick.Typ.inl {root : Roots} {g : Nat} {v : Tm} (hroot : RootTy S root)
    (hg : root.glob g = some v) (hv : Value v) {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    e.Src → Typ S Ψ Θ Γ (e.inl g v) J := by
  have hvh : ∀ x, ¬ v.Has x := (hroot.glob _ _ hg).1
  obtain ⟨_, _, hty₀⟩ := (hroot.glob _ _ hg).2
  have hvc : v.Closed := closed_of_typ hty₀
  have noIns : ∀ {e : Tm}, e.NoIns → (e.inl g v).NoIns := fun h h' => h ((Tm.has_inl hvh _ _).mp h')
  have fits : ∀ {θ : Atom → Ty} {b : Tm}, Fits θ (b.inl g v) → Fits θ b := by
    intro θ b; simp only [Fits, Tm.has_inl hvh]; exact id
  induction h with
  | conv _ he ih => intro hs; exact .conv (ih hs) he
  | var hi hts hH hT => intro _; exact .var hi hts hH hT
  | allVar hi hk hc => intro _; exact .allVar hi hk hc
  | allI hv' _ ih => intro hs; exact .allI (homo_inl.value hv') (ih hs)
  | lam _ hn hT ih => intro hs; exact .lam (ih hs) (noIns hn) hT
  | app _ _ hψ hT ih₁ ih₂ => intro hs; exact .app (ih₁ hs.1) (ih₂ hs.2) hψ hT
  | let_ _ _ ih₁ ih₂ => intro hs; exact .let_ (ih₁ hs.1) (ih₂ hs.2)
  | letGen _ _ ih₁ ih₂ => intro hs; exact .letGen (ih₁ hs.1) (ih₂ hs.2)
  | letrec _ hn _ ih₁ ih₂ => intro hs; exact .letrec (ih₁ hs.1) (noIns hn) (ih₂ hs.2)
  | fix _ hn hT ih => intro hs; exact .fix (ih hs) (noIns hn) hT
  | lit => intro _; exact .lit
  | const hc hT => intro _; exact .const hc hT
  | ctor hK hk hH hT => intro _; exact .ctor hK hk hH hT
  | rnil => intro _; exact .rnil
  | rcons hR hl _ _ ih₁ ih₂ => intro hs; exact .rcons hR hl (ih₁ hs.1) (ih₂ hs.2)
  | proj _ hf hT ih => intro hs; exact .proj (ih hs) hf hT
  | update _ hf _ ih₁ ih₂ => intro hs; exact .update (ih₁ hs.1) hf (ih₂ hs.2)
  | match_ _ _ hc ih₁ ih₂ =>
    intro hs
    exact .match_ (ih₁ hs.1) (ih₂ hs.2) (by rw [Tm.unguarded_inl hv]; exact hc.map homo_inl)
  | anil => intro _; exact .anil
  | acons hp _ _ ih₁ ih₂ => intro hs; exact .acons hp (ih₁ hs.1) (ih₂ hs.2)
  | aref hK hU hn hfr hlc hpA _ _ ihA ihr =>
    intro hs
    exact .aref hK hU (noIns hn) (fun i h => hfr i ((Tm.free_inl hvc _ _).mp h))
      (fun l h => hlc l ((Tm.has_inl hvh _ _).mp h)) (fun θ hθ hu => hpA θ (fits hθ) hu)
      (fun θ hθ hu => ihA θ (fits hθ) hu hs.1) (ihr hs.2)
  | aguard hp _ _ _ ih₁ ih₂ ih₃ => intro hs; exact .aguard hp (ih₁ hs.1) (ih₂ hs.2.1) (ih₃ hs.2.2)
  | todo => intro _; exact .todo
  | task _ hψ hn hT ih => intro hs; exact .task (ih hs) hψ (noIns hn) hT
  | await _ hφ hT ih => intro hs; exact .await (ih hs) hφ hT
  | lazy _ hψ hn hφ ih => intro hs; exact .lazy (ih hs) hψ (noIns hn) hφ
  | force _ hφ hT ih => intro hs; exact .force (ih hs) hφ hT
  | raise _ hφ ih => intro hs; exact .raise (ih hs) hφ
  | raiseAdt _ hU hφ ih => intro hs; exact .raiseAdt (ih hs) hU hφ
  | errVal _ hU hE ih => intro hs; exact .errVal (ih hs) hU hE
  | funcRef _ hc ih =>
    intro hs; exact .funcRef (ih hs) (fun i hi => hc i ((Tm.free_inl hvc _ _).mp hi))
  | tryR _ _ hφ hs' ih₁ ih₂ => intro hs; exact .tryR (ih₁ hs.1) (ih₂ hs.2) hφ hs'
  | tryP _ _ ih₁ ih₂ => intro hs; exact .tryP (ih₁ hs.1) (ih₂ hs.2)
  | handle hv' _ hU hE _ hc ha hφ ih₁ ih₂ =>
    intro hs; exact .handle (homo_inl.value hv') (ih₁ hs.1) hU hE (ih₂ hs.2) hc ha hφ
  | hnil hH => intro _; exact .hnil hH
  | hcons hp _ _ hH ih₁ ih₂ => intro hs; exact .hcons hp (ih₁ hs.1) (ih₂ hs.2) hH
  | hguard hp _ _ _ hH ih₁ ih₂ ih₃ =>
    intro hs; exact .hguard hp (ih₁ hs.1) (ih₂ hs.2.1) (ih₃ hs.2.2) hH
  | scope hn hF _ hφ' hφ hT ih => intro hs; exact .scope (noIns hn) hF (ih hs) hφ' hφ hT
  | drec hc hk _ hn hT ih => intro hs; exact .drec hc hk (ih hs) (noIns hn) hT
  | dnil => intro _; exact .dnil
  | dcons _ _ ih₁ ih₂ => intro hs; exact .dcons (ih₁ hs.1) (ih₂ hs.2)
  | dproj _ hc hk hl hts hH hT ih => intro hs; exact .dproj (ih hs) hc hk hl hts hH hT
  | perform hus hop hT => intro _; exact .perform hus hop hT
  | hanil => intro _; exact .hanil
  | hatail hus hop _ _ ih₁ ih₂ => intro hs; exact .hatail hus hop (ih₁ hs.1) (ih₂ hs.2)
  | haabort hus hop _ _ ih₁ ih₂ => intro hs; exact .haabort hus hop (ih₁ hs.1) (ih₂ hs.2)
  | hactl hus hop _ _ ih₁ ih₂ => intro hs; exact .hactl hus hop (ih₁ hs.1) (ih₂ hs.2)
  | hdl hus _ hn _ hψ _ hφ₀ hOb hc hφ hT ih₁ ih₂ ih₃ =>
    intro hs
    exact .hdl hus (ih₁ hs.1) (noIns hn) (ih₂ hs.2.1) hψ (ih₃ hs.2.2) hφ₀ hOb
      ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_inl hv]; exact hc' o c a b ho⟩ hφ hT
  | glob hσ hts hH hT =>
    intro _
    simp only [Tm.inl]
    split
    · rename_i heq
      subst heq
      rw [← hvc.rename (fun i => i)]
      exact (glob_preservation hroot (Typ.glob (Γ := []) hσ hts hH hT) hg).rename
        (fun _ _ h => by simp at h)
    · exact .glob hσ hts hH hT
  | _ => intro hs; exact hs.elim

theorem Ctx.refl {e₁ e₂ : Tm} : ∀ {e : Tm}, e.Src → Ctx e₁ e₂ e e := by
  intro e
  induction e <;> intro hs <;> simp only [Tm.Src] at hs
  all_goals first
    | exact hs.elim
    | (constructor <;> simp_all)

/-- A source term is related to its copy with a global inlined, the global and its body in the
holes. -/
theorem Ctx.of_inl {g : Nat} {v : Tm} : ∀ {e : Tm}, e.Src → Ctx (.glob g) v e (e.inl g v) := by
  intro e
  induction e with
  | glob h =>
    intro _
    simp only [Tm.inl]
    split
    · rename_i heq; subst heq; exact .hole
    · exact .glob
  | _ =>
    intro hs
    simp only [Tm.Src] at hs <;> simp only [Tm.inl] <;> first
      | exact hs.elim
      | (constructor <;> simp_all)

/-- Inlining a global in both programs a context builds. -/
theorem Ctx.inl {g : Nat} {v e₁ e₂ C₁ C₂ : Tm} (h : Ctx e₁ e₂ C₁ C₂) (hv : v.Src) :
    Ctx (e₁.inl g v) (e₂.inl g v) (C₁.inl g v) (C₂.inl g v) := by
  induction h with
  | hole => exact .hole
  | glob =>
    simp only [Tm.inl]
    split
    · exact Ctx.refl hv
    · exact .glob
  | _ => (try simp only [Tm.inl]) <;> constructor <;> assumption

theorem Prog.inl {root : Roots} {g : Nat} {v C : Tm} (p : Prog S root C) (hs : C.Src)
    (hg : root.glob g = some v) (hv : Value v) : Prog S root (C.inl g v) := by
  obtain ⟨hroot, hrs, hb, t, φ, ht, hyf, hφ⟩ := p
  exact ⟨hroot, hrs, fun q h => hb q ((Tm.has_inl (hroot.glob _ _ hg).1 _ _).mp h), t, φ,
    ht.inl hroot hg hv hs, hyf, hφ⟩

theorem Prog.glob_closed {root : Roots} {g : Nat} {v C : Tm} (p : Prog S root C)
    (hg : root.glob g = some v) : v.Closed := by
  obtain ⟨_, _, hty⟩ := (p.1.glob _ _ hg).2
  exact closed_of_typ hty

/-- **Inlining a global whose body is a value** keeps the literals a typed program ends with: the
pairs of globals relate the program to its copy both ways. -/
theorem Ends.inl {root : Roots} {g : Nat} {v C : Tm} (p : Prog S root C) (hs : C.Src)
    (hg : root.glob g = some v) (hv : Value v) (o : Lit) :
    Ends root C o ↔ Ends root (C.inl g v) o := by
  have hsv : v.Src := p.2.1.2 g v hg
  have hcv := p.glob_closed hg
  have p' := p.inl hs hg hv
  have hc : Ctx (.glob g) v C (C.inl g v) := Ctx.of_inl hs
  have hA : ∀ {x : Pos}, Sim (World.empty root True True) x (.glob g) v :=
    .globA trivial trivial hg hcv (.of_value hv) hv hsv.noIns (Sim.refl hsv _ (by decide))
  have hC : ∀ {x : Pos}, Sim (World.empty root True True) x v (.glob g) :=
    .globC trivial trivial hg hcv hv (.of_value hv) hsv.noIns (Sim.refl hsv _ (by decide))
  exact ⟨Ends.sim (hc.sim_of (fun _ _ _ => hA) hsv (by decide) p.noLzTop p'.noLzTop) p p'
      hs.noSettle (Tm.Src.inl hsv hs).noSettle,
    Ends.sim (hc.symm.sim_of (fun _ _ _ => hC) trivial (by decide) p'.noLzTop p.noLzTop) p' p
      (Tm.Src.inl hsv hs).noSettle hs.noSettle⟩

end Flick.Equiv
