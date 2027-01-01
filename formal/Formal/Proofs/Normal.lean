import Formal.Proofs.Reduce

/-!
# Normal forms of λPT

`norm` reduces with a budget of steps, so `refl` compares normal forms,
without their annotations (`same_normal_form`).
-/

namespace Flick.PT

/-! ## Annotations -/

/-- The term without its annotations: evaluation and typing read none. -/
def Tm.erase : Tm → Tm
  | .var n => .var n
  | .glob g _ => .glob g []
  | .lam _ b => .lam .unit b.erase
  | .app f x => .app f.erase x.erase
  | .unit => .unit
  | .pair x y => .pair x.erase y.erase
  | .split e c => .split e.erase c.erase
  | .inl x _ => .inl x.erase .unit
  | .inr _ x => .inr .unit x.erase
  | .case e l r => .case e.erase l.erase r.erase
  | .let_ e c => .let_ e.erase c.erase
  | .nil _ => .nil .unit
  | .cons x y => .cons x.erase y.erase
  | .rec_ l n f => .rec_ l.erase n.erase f.erase

/-- A typed term is equal to its erasure. -/
theorem Typed.erase {P : Prog} (hP : P.WF) {Γ : List Ty} {e : Tm} {t : Ty}
    (h : Typed P.schemes Γ e t) : Equiv P.bodies Γ e e.erase t := by
  have hG := hP.globOK
  induction h with
  | var hn => exact compat_var hn
  | glob hg => exact compat_glob₂ _ _ _ hG hg
  | lam _ ih => exact compat_lam ih
  | app _ _ ihf ihx => exact compat_app ihf ihx
  | unit => exact compat_unit
  | pair _ _ ihx ihy => exact compat_pair ihx ihy
  | split _ _ ihe ihc => exact compat_split ihe ihc
  | inl _ ih => exact compat_inl ih
  | inr _ ih => exact compat_inr ih
  | case _ _ _ ihe ihl ihr => exact compat_case ihe ihl ihr
  | let_ _ _ ihe ihc => exact compat_let ihe ihc
  | nil => exact compat_nil
  | cons _ _ ihx ihy => exact compat_cons ihx ihy
  | rec_ _ _ _ ihl ihn ihf => exact compat_rec ihl ihn ihf

/-! ## Many steps, and the normalizer -/

inductive Steps (G : List Tm) : Tm → Tm → Prop where
  | refl {e : Tm} : Steps G e e
  | step {e e₁ e₂ : Tm} : Step G e e₁ → Steps G e₁ e₂ → Steps G e e₂

theorem Steps.sound {P : Prog} (hP : P.WF) {e e' : Tm} (h : Steps P.bodies e e') :
    ∀ {Γ : List Ty} {t : Ty}, Typed P.schemes Γ e t →
      Typed P.schemes Γ e' t ∧ Equiv P.bodies Γ e e' t := by
  induction h with
  | refl => intro Γ t ht; exact ⟨ht, fundamental hP.globOK ht⟩
  | step s _ ih =>
    intro Γ t ht
    obtain ⟨ht', hq⟩ := ih (s.typed hP ht)
    exact ⟨ht', (s.sound hP ht).trans hq⟩

/-- A step of an application, given the steps of its parts: β first. -/
def appStep (sf sx : Option Tm) (f x : Tm) : Option Tm :=
  match f with
  | .lam _ b => some (b.inst x)
  | _ =>
    match sf with
    | some f' => some (.app f' x)
    | none => sx.map (.app f)

def pairStep (sx sy : Option Tm) (x y : Tm) : Option Tm :=
  match sx with
  | some x' => some (.pair x' y)
  | none => sy.map (.pair x)

def splitStep (se sc : Option Tm) (e c : Tm) : Option Tm :=
  match e with
  | .pair x y => some (c.inst2 x y)
  | _ =>
    match se with
    | some e' => some (.split e' c)
    | none => sc.map (.split e)

def caseStep (se sl sr : Option Tm) (e l r : Tm) : Option Tm :=
  match e with
  | .inl x _ => some (l.inst x)
  | .inr _ x => some (r.inst x)
  | _ =>
    match se with
    | some e' => some (.case e' l r)
    | none =>
      match sl with
      | some l' => some (.case e l' r)
      | none => sr.map (.case e l)

def consStep (sx sy : Option Tm) (x y : Tm) : Option Tm :=
  match sx with
  | some x' => some (.cons x' y)
  | none => sy.map (.cons x)

def recStep (sl sn sf : Option Tm) (l n f : Tm) : Option Tm :=
  match l with
  | .nil _ => some n
  | .cons x y => some (.app (.app (.app f x) y) (.rec_ y n f))
  | _ =>
    match sl with
    | some l' => some (.rec_ l' n f)
    | none =>
      match sn with
      | some n' => some (.rec_ l n' f)
      | none => sf.map (.rec_ l n)

/-- A step of the leftmost outermost redex, where there is one. -/
def step? (G : List Tm) : Tm → Option Tm
  | .var _ | .unit | .nil _ => none
  | .glob g _ => G[g]?
  | .let_ e c => some (c.inst e)
  | .lam a b => (step? G b).map (.lam a)
  | .app f x => appStep (step? G f) (step? G x) f x
  | .pair x y => pairStep (step? G x) (step? G y) x y
  | .split e c => splitStep (step? G e) (step? G c) e c
  | .inl x b => (step? G x).map (.inl · b)
  | .inr a x => (step? G x).map (.inr a)
  | .case e l r => caseStep (step? G e) (step? G l) (step? G r) e l r
  | .cons x y => consStep (step? G x) (step? G y) x y
  | .rec_ l n f => recStep (step? G l) (step? G n) (step? G f) l n f

theorem step?_sound {G : List Tm} : ∀ {e e' : Tm}, step? G e = some e' → Step G e e' := by
  intro e
  induction e with
  | var | unit | nil => intro e' h; simp [step?] at h
  | glob g l => intro e' h; exact .glob h
  | let_ e c _ _ => intro e' h; simp only [step?] at h; cases h; exact .let_
  | lam a b ih =>
    intro e' h; simp only [step?, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h; exact .lam (ih hb)
  | app f x ihf ihx =>
    intro e' h; simp only [step?, appStep] at h
    split at h
    · cases h; exact .beta
    · split at h
      · rename_i f' hf; cases h; exact .appL (ihf hf)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨x', hx, rfl⟩ := h; exact .appR (ihx hx)
  | pair x y ihx ihy =>
    intro e' h; simp only [step?, pairStep] at h
    split at h
    · rename_i x' hx; cases h; exact .pairL (ihx hx)
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨y', hy, rfl⟩ := h; exact .pairR (ihy hy)
  | split e c ihe ihc =>
    intro e' h; simp only [step?, splitStep] at h
    split at h
    · cases h; exact .split
    · split at h
      · rename_i e₁ he; cases h; exact .splitE (ihe he)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨c', hc, rfl⟩ := h; exact .splitC (ihc hc)
  | inl x b ih =>
    intro e' h; simp only [step?, Option.map_eq_some_iff] at h
    obtain ⟨x', hx, rfl⟩ := h; exact .inl (ih hx)
  | inr a x ih =>
    intro e' h; simp only [step?, Option.map_eq_some_iff] at h
    obtain ⟨x', hx, rfl⟩ := h; exact .inr (ih hx)
  | case e l r ihe ihl ihr =>
    intro e' h; simp only [step?, caseStep] at h
    split at h
    · cases h; exact .caseL
    · cases h; exact .caseR
    · split at h
      · rename_i e₁ he; cases h; exact .caseE (ihe he)
      · split at h
        · rename_i l' hl; cases h; exact .caseL' (ihl hl)
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨r', hr, rfl⟩ := h; exact .caseR' (ihr hr)
  | cons x y ihx ihy =>
    intro e' h; simp only [step?, consStep] at h
    split at h
    · rename_i x' hx; cases h; exact .consL (ihx hx)
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨y', hy, rfl⟩ := h; exact .consR (ihy hy)
  | rec_ l n f ihl ihn ihf =>
    intro e' h; simp only [step?, recStep] at h
    split at h
    · cases h; exact .recN
    · cases h; exact .recC
    · split at h
      · rename_i l' hl; cases h; exact .recL (ihl hl)
      · split at h
        · rename_i n' hn; cases h; exact .recN' (ihn hn)
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨f', hf, rfl⟩ := h; exact .recF (ihf hf)

/-- At most `k` steps of the leftmost outermost redex. -/
def norm (G : List Tm) : Nat → Tm → Tm
  | 0, e => e
  | k + 1, e =>
    match step? G e with
    | some e' => norm G k e'
    | none => e

theorem norm_steps {G : List Tm} : ∀ (k : Nat) (e : Tm), Steps G e (norm G k e)
  | 0, _ => .refl
  | k + 1, e => by
    simp only [norm]
    split
    · rename_i e' h; exact .step (step?_sound h) (norm_steps k e')
    · exact .refl

/-- What `norm` gives is equal to the term, and typed as it is. -/
theorem norm_sound {P : Prog} (hP : P.WF) {Γ : List Ty} {e : Tm} {t : Ty}
    (ht : Typed P.schemes Γ e t) (k : Nat) :
    Typed P.schemes Γ (norm P.bodies k e) t ∧ Equiv P.bodies Γ e (norm P.bodies k e) t :=
  (norm_steps k e).sound hP ht

/-- Two typed terms with one erased normal form are equal. -/
theorem same_normal_form {P : Prog} (hP : P.WF) {Γ : List Ty} {e₁ e₂ : Tm} {t : Ty}
    (h₁ : Typed P.schemes Γ e₁ t) (h₂ : Typed P.schemes Γ e₂ t) (k : Nat)
    (h : (norm P.bodies k e₁).erase = (norm P.bodies k e₂).erase) : Equiv P.bodies Γ e₁ e₂ t := by
  obtain ⟨t₁, q₁⟩ := norm_sound hP h₁ k
  obtain ⟨t₂, q₂⟩ := norm_sound hP h₂ k
  have r₁ := q₁.trans (t₁.erase hP)
  have r₂ := q₂.trans (t₂.erase hP)
  rw [h] at r₁
  exact r₁.trans r₂.symm

end Flick.PT
