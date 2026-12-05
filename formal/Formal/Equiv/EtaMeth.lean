import Formal.Equiv.EtaGlob

/-!
# Contextual equivalence: eta-reduction of a method

An unapplied method `meth e m` elaborates to the projection `proj e' (N.meth m)` of its
dictionary (`Tr.meth`, `Formal/Elab/CoreTr.lean`); for a declaration with its own plain type the
dictionary is an instance without premises, a global whose body is the record `drec c r`
(`RealRun.inst`). A projection of a record steps to its field (`PHead.proj`). Projecting on one
side only is a pair of the simulation (`Sim.projA`, `Sim.projC`): a typed source program ends
with the literals its copy with the projection replaced by the field ends with (`Tm.unproj`,
`Typ.unproj`, `Ends.unproj`), and `eta` of the field, a value, relates the copies.
-/

namespace Flick.Equiv

variable {S : Sig}

open Classical in
/-- `e` with the projection `proj d l` replaced by `w`. -/
noncomputable def _root_.Flick.Tm.unproj (e : Tm) (d : Tm) (l : Label) (w : Tm) : Tm :=
  match e with
  | .var i => .var i
  | .lam b => .lam (b.unproj d l w)
  | .app f a => .app (f.unproj d l w) (a.unproj d l w)
  | .let_ e b => .let_ (e.unproj d l w) (b.unproj d l w)
  | .letrec f b => .letrec (f.unproj d l w) (b.unproj d l w)
  | .fix f => .fix (f.unproj d l w)
  | .lit l₀ => .lit l₀
  | .loc l₀ => .loc l₀
  | .const c => .const c
  | .ctor K => .ctor K
  | .rnil => .rnil
  | .rcons l₀ e r => .rcons l₀ (e.unproj d l w) (r.unproj d l w)
  | .proj e l₀ => if e = d ∧ l₀ = l then w else .proj (e.unproj d l w) l₀
  | .update e l₀ e' => .update (e.unproj d l w) l₀ (e'.unproj d l w)
  | .match_ e al => .match_ (e.unproj d l w) (al.unproj d l w)
  | .anil => .anil
  | .acons p b r => .acons p (b.unproj d l w) (r.unproj d l w)
  | .aguard p gd b r => .aguard p (gd.unproj d l w) (b.unproj d l w) (r.unproj d l w)
  | .todo => .todo
  | .task e => .task (e.unproj d l w)
  | .await e => .await (e.unproj d l w)
  | .lazy e => .lazy (e.unproj d l w)
  | .force e => .force (e.unproj d l w)
  | .raise e => .raise (e.unproj d l w)
  | .try_ e al => .try_ (e.unproj d l w) (al.unproj d l w)
  | .handle u al => .handle (u.unproj d l w) (al.unproj d l w)
  | .scope e => .scope (e.unproj d l w)
  | .inside p e => .inside p (e.unproj d l w)
  | .cap p => .cap p
  | .own p => .own p
  | .drec c r => .drec c (r.unproj d l w)
  | .glob h => .glob h
  | .hdl E al r e => .hdl E (al.unproj d l w) (r.unproj d l w) (e.unproj d l w)
  | .hwith p ℓ E al r e => .hwith p ℓ E (al.unproj d l w) (r.unproj d l w) (e.unproj d l w)
  | .hctl p ℓ κ tl E al r a k => .hctl p ℓ κ tl E (al.unproj d l w) (r.unproj d l w) (a.unproj d l w) (k.unproj d l w)
  | .hres p ℓ a b => .hres p ℓ (a.unproj d l w) (b.unproj d l w)
  | .hdone p a => .hdone p (a.unproj d l w)
  | .unw p ℓ a => .unw p ℓ (a.unproj d l w)
  | .kont p ℓ => .kont p ℓ
  | .hole p => .hole p
  | .hkeep q ℓ E al e => .hkeep q ℓ E (al.unproj d l w) (e.unproj d l w)
  | .hkarm q ℓ E al a k => .hkarm q ℓ E (al.unproj d l w) (a.unproj d l w) (k.unproj d l w)
  | .settle ℓ e => .settle ℓ (e.unproj d l w)

section
variable {d w : Tm} {l : Label}

theorem homo_unproj : Homo (fun e => Tm.unproj e d l w) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => ⟨_, rfl⟩,
    fun _ => ⟨_, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨_, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem _root_.Flick.Tm.has_unproj (hd : ∀ x, ¬ d.Has x) (hw : ∀ x, ¬ w.Has x) (s : Site) :
    ∀ e : Tm, (e.unproj d l w).Has s ↔ e.Has s := by
  intro e
  induction e <;> simp only [Tm.unproj, Tm.Has] <;> (try split) <;> simp_all [Tm.Has]

theorem _root_.Flick.Tm.free_unproj (hd : d.Closed) (hw : w.Closed) :
    ∀ (e : Tm) (j : Nat), (e.unproj d l w).Free j ↔ e.Free j := by
  intro e
  induction e <;> intro j <;> simp only [Tm.unproj, Tm.Free] <;> (try split) <;>
    simp_all [Tm.Free, hw j, hd j]

theorem _root_.Flick.Tm.Src.unproj (hw : w.Src) : ∀ {e : Tm}, e.Src → (e.unproj d l w).Src := by
  intro e
  induction e <;> intro h <;> simp only [Tm.unproj, Tm.Src] at h ⊢ <;> (try split) <;>
    simp_all [Tm.Src]

theorem _root_.Flick.Tm.unguarded_unproj (hv : Value w) (A : Tm) :
    (A.unproj d l w).unguarded = A.unguarded := by
  induction A with
  | proj e l₀ =>
    simp only [Tm.unproj]
    split
    · cases hv <;> rfl
    · rfl
  | _ => simp_all [Tm.unproj, Tm.unguarded]

theorem _root_.Flick.Tm.armOf_unproj (hv : Value w) {o : Name} :
    ∀ {al : Tm}, ((al.unproj d l w).armOf o).isSome = (al.armOf o).isSome := by
  intro al
  induction al with
  | acons p b r _ ih =>
    simp only [Tm.unproj, Tm.armOf]
    split <;> simp_all
  | _ => simp only [Tm.unproj, Tm.armOf] <;> (try split) <;> simp [Tm.armOf] <;> cases hv <;> rfl

end

/-- The field of a dictionary record at an instance of its scheme, in any context. -/
theorem dict_field_ctx {Ψ Θ Γ v c us φ k fs l s ts w} (hv : Value v)
    (h : Typ S Ψ Θ Γ v (.ex (.dict c (Ty.spine us)) φ)) (hc : S.dict c = some (k, fs))
    (hl : fs.lookup l = some s) (hts : ts.length = s.k) (hH : (s.substT (instT us)).Holds Θ ts)
    (hw : v.field l = some w) : Typ S Ψ Θ Γ w (.ex ((s.substT (instT us)).inst ts) .pure) := by
  obtain ⟨r, _, _, vs, rfl, hU, hc', hvk, hr, hn⟩ := canonical_dict hv h
  rw [hc] at hc'; cases hc'
  have hdv := hU.dict_spine
  obtain ⟨w', hw', ht⟩ := hr.dfs_field (by rw [List.lookup_map_snd, hl]; rfl)
  simp only [Tm.field] at hw; rw [hw] at hw'; cases hw'
  have hH' : (s.substT (instT vs)).Holds Θ ts := dict_field_holds hc (List.lookup_mem' hl) hvk hdv hH
  have typed := Typ.instantiate (s := s.substT (instT vs)) (Ψ := Ψ) (Γ := Γ) hts hH'
    (fun h => hn (Tm.has_of_field hw h)) ht
  exact typed.sub ⟨(dict_field_vary hc (List.lookup_mem' hl) hvk hdv).substT (instT ts), Stage.le_refl _⟩

/-- A projection of a dictionary is typed as its field is. -/
theorem proj_typ {Ψ Θ Γ c r l w J} (hw : r.field l = some w) (hcw : w.Closed)
    (h : Typ S Ψ Θ Γ (.proj (.drec c r) l) J) : Typ S Ψ Θ Γ w J := by
  generalize he : Tm.proj (.drec c r) l = e at h
  induction h with
  | conv _ hq ih => exact (ih he).conv hq
  | errVal _ hU hE ih => exact (ih he).errVal hU hE
  | funcRef _ _ ih => exact .funcRef (ih he) hcw
  | allI hv => subst he; cases hv
  | proj h₁ hR hT =>
    cases he
    exact (field_typ h₁ hw hR).sub ⟨hT, Stage.le_refl _⟩
  | dproj h₁ hc hk hl hts hH hT =>
    cases he
    exact (dict_field_ctx .drec h₁ hc hl hts hH hw).sub ⟨hT, Stage.pure_le _⟩
  | _ => cases he


/-- **The copy of a typed source term with a projection of a dictionary replaced by its field is
typed** as the term is (`proj_typ`). -/
theorem _root_.Flick.Typ.unproj {c : Nat} {r w : Tm} {l : Label} (hw : r.field l = some w)
    (hdh : ∀ x, ¬ (Tm.drec c r).Has x) (hwh : ∀ x, ¬ w.Has x) (hdc : (Tm.drec c r).Closed)
    (hwc : w.Closed) (hv : Value w) {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    e.Src → Typ S Ψ Θ Γ (e.unproj (.drec c r) l w) J := by
  have noIns : ∀ {e : Tm}, e.NoIns → (e.unproj (.drec c r) l w).NoIns := fun h h' =>
    h ((Tm.has_unproj hdh hwh _ _).mp h')
  have fits : ∀ {θ : Atom → Ty} {b : Tm}, Fits θ (b.unproj (.drec c r) l w) → Fits θ b := by
    intro θ b; simp only [Fits, Tm.has_unproj hdh hwh]; exact id
  induction h with
  | conv _ he ih => intro hs; exact .conv (ih hs) he
  | var hi hts hH hT => intro _; exact .var hi hts hH hT
  | allVar hi hk hc => intro _; exact .allVar hi hk hc
  | allI hv' _ ih => intro hs; exact .allI (homo_unproj.value hv') (ih hs)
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
  | proj h₁ hf hT ih =>
    intro hs; simp only [Tm.unproj]
    split
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact proj_typ hw hwc (.proj h₁ hf hT)
    · exact .proj (ih hs) hf hT
  | update _ hf _ ih₁ ih₂ => intro hs; exact .update (ih₁ hs.1) hf (ih₂ hs.2)
  | match_ _ _ hc ih₁ ih₂ =>
    intro hs
    exact .match_ (ih₁ hs.1) (ih₂ hs.2) (by rw [Tm.unguarded_unproj hv]; exact hc.map homo_unproj)
  | anil => intro _; exact .anil
  | acons hp _ _ ih₁ ih₂ => intro hs; exact .acons hp (ih₁ hs.1) (ih₂ hs.2)
  | aref hK hU hn hfr hlc hpA _ _ ihA ihr =>
    intro hs
    exact .aref hK hU (noIns hn) (fun i h => hfr i ((Tm.free_unproj hdc hwc _ _).mp h))
      (fun l h => hlc l ((Tm.has_unproj hdh hwh _ _).mp h)) (fun θ hθ hu => hpA θ (fits hθ) hu)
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
    intro hs; exact .funcRef (ih hs) (fun i hi => hc i ((Tm.free_unproj hdc hwc _ _).mp hi))
  | tryR _ _ hφ hs' ih₁ ih₂ => intro hs; exact .tryR (ih₁ hs.1) (ih₂ hs.2) hφ hs'
  | tryP _ _ ih₁ ih₂ => intro hs; exact .tryP (ih₁ hs.1) (ih₂ hs.2)
  | handle hv' _ hU hE _ hc ha hφ ih₁ ih₂ =>
    intro hs; exact .handle (homo_unproj.value hv') (ih₁ hs.1) hU hE (ih₂ hs.2) hc ha hφ
  | hnil hH => intro _; exact .hnil hH
  | hcons hp _ _ hH ih₁ ih₂ => intro hs; exact .hcons hp (ih₁ hs.1) (ih₂ hs.2) hH
  | hguard hp _ _ _ hH ih₁ ih₂ ih₃ =>
    intro hs; exact .hguard hp (ih₁ hs.1) (ih₂ hs.2.1) (ih₃ hs.2.2) hH
  | scope hn hF _ hφ' hφ hT ih => intro hs; exact .scope (noIns hn) hF (ih hs) hφ' hφ hT
  | drec hc hk _ hn hT ih => intro hs; exact .drec hc hk (ih hs) (noIns hn) hT
  | dnil => intro _; exact .dnil
  | dcons _ _ ih₁ ih₂ => intro hs; exact .dcons (ih₁ hs.1) (ih₂ hs.2)
  | dproj h₁ hc hk hl hts hH hT ih =>
    intro hs; simp only [Tm.unproj]
    split
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact proj_typ hw hwc (.dproj h₁ hc hk hl hts hH hT)
    · exact .dproj (ih hs) hc hk hl hts hH hT
  | perform hus hop hT => intro _; exact .perform hus hop hT
  | hanil => intro _; exact .hanil
  | hatail hus hop _ _ ih₁ ih₂ => intro hs; exact .hatail hus hop (ih₁ hs.1) (ih₂ hs.2)
  | haabort hus hop _ _ ih₁ ih₂ => intro hs; exact .haabort hus hop (ih₁ hs.1) (ih₂ hs.2)
  | hactl hus hop _ _ ih₁ ih₂ => intro hs; exact .hactl hus hop (ih₁ hs.1) (ih₂ hs.2)
  | hdl hus _ hn _ hψ _ hφ₀ hOb hc hφ hT ih₁ ih₂ ih₃ =>
    intro hs
    exact .hdl hus (ih₁ hs.1) (noIns hn) (ih₂ hs.2.1) hψ (ih₃ hs.2.2) hφ₀ hOb
      ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_unproj hv]; exact hc' o c a b ho⟩ hφ hT
  | glob hσ hts hH hT => intro _; exact .glob hσ hts hH hT
  | _ => intro hs; exact hs.elim


theorem Ctx.eq_of_sz {e₁ e₂ C₁ C₂ : Tm} (h : Ctx e₁ e₂ C₁ C₂) : C₁.sz < e₁.sz → C₂ = C₁ := by
  induction h <;> intro hs <;> (try simp only [Tm.sz] at hs)
  all_goals first
    | omega
    | rfl
    | (congr 1 <;> first | rfl | (apply_assumption <;> omega))

/-- A source term is related to its copy with a projection replaced by its field, the
projection and the field in the holes. -/
theorem Ctx.of_unproj {d w : Tm} {l : Label} : ∀ {e : Tm}, e.Src → Ctx (.proj d l) w e (e.unproj d l w) := by
  intro e
  induction e with
  | proj e₀ l₀ ih =>
    intro hs; simp only [Tm.unproj]
    split
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact .hole
    · exact .proj (ih hs)
  | _ =>
    intro hs
    simp only [Tm.Src] at hs <;> simp only [Tm.unproj] <;> first
      | exact hs.elim
      | (constructor <;> simp_all)

/-- Replacing a projection by its field in both programs a context builds, when the holes are
larger than the dictionary, so none stands inside it. -/
theorem Ctx.unproj {d w e₁ e₂ C₁ C₂ : Tm} {l : Label} (h : Ctx e₁ e₂ C₁ C₂) (hw : w.Src)
    (h₁ : d.sz < e₁.sz) (h₂ : d.sz < e₂.sz) :
    Ctx (e₁.unproj d l w) (e₂.unproj d l w) (C₁.unproj d l w) (C₂.unproj d l w) := by
  induction h with
  | hole => exact .hole
  | @proj b b' l₀ hb ih =>
    simp only [Tm.unproj]
    by_cases hp : b = d ∧ l₀ = l
    · obtain ⟨rfl, rfl⟩ := hp
      obtain rfl := hb.eq_of_sz h₁
      rw [if_pos ⟨rfl, rfl⟩]; exact Ctx.refl hw
    · have hp' : ¬ (b' = d ∧ l₀ = l) := fun ⟨hb', hl⟩ => by
        subst hb'; exact hp ⟨hb.symm.eq_of_sz h₂, hl⟩
      rw [if_neg hp, if_neg hp']; exact .proj ih
  | _ => (try simp only [Tm.unproj]) <;> constructor <;> assumption

theorem Prog.unproj {root : Roots} {c : Nat} {r w C : Tm} {l : Label} (p : Prog S root C)
    (hs : C.Src) (hw : r.field l = some w) (hdh : ∀ x, ¬ (Tm.drec c r).Has x)
    (hwh : ∀ x, ¬ w.Has x) (hdc : (Tm.drec c r).Closed) (hwc : w.Closed) (hv : Value w) :
    Prog S root (C.unproj (.drec c r) l w) := by
  obtain ⟨hroot, hrs, hb, t, φ, ht, hyf, hφ⟩ := p
  exact ⟨hroot, hrs, fun q h => hb q ((Tm.has_unproj hdh hwh _ _).mp h), t, φ,
    ht.unproj hw hdh hwh hdc hwc hv hs, hyf, hφ⟩

/-- **Projecting a method from a dictionary record** keeps the literals a typed program ends with,
when the method is a value: the pairs of methods relate the program to its copy both ways. -/
theorem Ends.unproj {root : Roots} {c : Nat} {r w C : Tm} {l : Label} (p : Prog S root C)
    (hs : C.Src) (hw : r.field l = some w) (hv : Value w) (hdh : ∀ x, ¬ (Tm.drec c r).Has x)
    (hdc : (Tm.drec c r).Closed) (hds : (Tm.drec c r).Src) (o : Lit) :
    Ends root C o ↔ Ends root (C.unproj (.drec c r) l w) o := by
  have hwh : ∀ x, ¬ w.Has x := fun x h => hdh x (Tm.has_of_field (r := .drec c r) hw h)
  have hwc : w.Closed := fun j hj => hdc j (Tm.free_of_field (r := .drec c r) hw hj)
  have hws : w.Src := Tm.Src.field (r := .drec c r) hds hw
  have p' := p.unproj hs hw hdh hwh hdc hwc hv
  have hs' := Tm.Src.unproj (d := .drec c r) (l := l) hws hs
  have hc : Ctx (.proj (.drec c r) l) w C (C.unproj (.drec c r) l w) := Ctx.of_unproj hs
  have hA : ∀ {x : Pos}, Sim (World.empty root True True) x (.proj (.drec c r) l) w :=
    .projA trivial trivial hw hv hv (Sim.refl hws _ (by decide))
  have hC : ∀ {x : Pos}, Sim (World.empty root True True) x w (.proj (.drec c r) l) :=
    .projC trivial trivial hw hv hv (show Tm.Src r from hds).noIns (Sim.refl hws _ (by decide))
  exact ⟨Ends.sim (hc.sim_of (fun _ _ _ => hA) hws (by decide) p.noLzTop p'.noLzTop) p p'
      hs.noSettle hs'.noSettle,
    Ends.sim (hc.symm.sim_of (fun _ _ _ => hC) hds (by decide) p'.noLzTop p.noLzTop) p' p
      hs'.noSettle hs.noSettle⟩

/-- **Eta-reduction of a method**: `fun x -> show x` and `show` are contextually equivalent,
`show` the method `l` of the dictionary of an instance without premises, a global `i` that every
typed root gives a record `drec c r` as its body, when the method is a value there. A method that is
no value runs when it is projected, while `fun x -> show x` is made at once. -/
theorem eta_meth {S : Sig} {i : Nat} {l : Label}
    (hi : ∀ root, RootTy S root → ∃ c r w, root.glob i = some (.drec c r) ∧ r.field l = some w ∧
      Value w) :
    CtxEquiv S (.lam (.app (.proj (.glob i) l) (.var 0))) (.proj (.glob i) l) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨c, r, w, hgi, hw, hv⟩ := hi root p₁.1
  have hds : (Tm.drec c r).Src := p₁.2.1.2 i _ hgi
  have hdc := p₁.glob_closed hgi
  have hdh : ∀ x, ¬ (Tm.drec c r).Has x := (p₁.1.glob _ _ hgi).1
  have hws : w.Src := Tm.Src.field (r := .drec c r) hds hw
  have hwc : w.Closed := fun j hj => hdc j (Tm.free_of_field (r := .drec c r) hw hj)
  have s₁ : C₁.Src := hc.symm.src
    (show Tm.Src (.lam (.app (.proj (.glob i) l) (.var 0))) from ⟨trivial, trivial⟩)
  have s₂ : C₂.Src := hc.src (show Tm.Src (.proj (.glob i) l) from trivial)
  rw [Ends.inl p₁ s₁ hgi .drec, Ends.inl p₂ s₂ hgi .drec]
  have q₁ := p₁.inl s₁ hgi .drec
  have q₂ := p₂.inl s₂ hgi .drec
  have t₁ := Tm.Src.inl (g := i) hds s₁
  have t₂ := Tm.Src.inl (g := i) hds s₂
  rw [Ends.unproj q₁ t₁ hw hv hdh hdc hds, Ends.unproj q₂ t₂ hw hv hdh hdc hds]
  have hc' := (hc.inl (g := i) hds).unproj (d := .drec c r) (l := l) hws
    (by simp [Tm.inl, Tm.sz] <;> omega) (by simp [Tm.inl, Tm.sz] <;> omega)
  simp [Tm.inl, Tm.unproj] at hc'
  have hwh : ∀ x, ¬ w.Has x := fun x h => hdh x (Tm.has_of_field (r := .drec c r) hw h)
  exact eta (f := w) (.inr hv) hws root _ _ (by rw [hwc.rename]; exact hc')
    (q₁.unproj t₁ hw hdh hwh hdc hwc hv) (q₂.unproj t₂ hw hdh hwh hdc hwc hv) o

end Flick.Equiv
