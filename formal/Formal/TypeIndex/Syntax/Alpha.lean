import Formal.TypeIndex.Syntax.Subst

namespace Flick.TypeIndex

/-! ## Binder-Name Erasure and α-Equivalence -/

mutual
  /-- Replaces every surface binder-name hint in `p` with `""`. -/
  def eraseNamesPat : Pat → Pat
    | .any => .any
    | .var _ => .var ""
    | .or p₁ p₂ => .or (eraseNamesPat p₁) (eraseNamesPat p₂)
    | .ctor tag fs => .ctor tag (eraseNamesPatList fs)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n

  def eraseNamesPatList : List Pat → List Pat
    | [] => []
    | p :: ps => eraseNamesPat p :: eraseNamesPatList ps
end

mutual
  @[simp] theorem eraseNamesPat_binds (p : Pat) : (eraseNamesPat p).binds = p.binds := by
    cases p with
    | var _ | any | or _ _ | sym _ | chr _ | int _ => rfl
    | ctor tag fs => simp [eraseNamesPat, Pat.binds, eraseNamesPatList_binds]

  @[simp] theorem eraseNamesPatList_binds (ps : List Pat) :
      patListBinds (eraseNamesPatList ps) = patListBinds ps := by
    cases ps with
    | nil => rfl
    | cons p ps => simp [eraseNamesPatList, patListBinds, eraseNamesPat_binds, eraseNamesPatList_binds]
end

@[simp] theorem eraseNamesPatList_length (ps : List Pat) :
    (eraseNamesPatList ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [eraseNamesPatList, ih]

mutual
  /-- Replaces every surface binder-name hint in `t` with `""`. -/
  def eraseNames : Term → Term
    | .var i => .var i
    | .ctor c args => .ctor c (eraseNamesList args)
    | .call n args => .call n (eraseNamesList args)
    | .prim op args => .prim op (eraseNamesList args)
    | .lam _ dom body => .lam "" dom (eraseNames body)
    | .app f a => .app (eraseNames f) (eraseNames a)
    | .letIn _ val body => .letIn "" (eraseNames val) (eraseNames body)
    | .if_ c y n => .if_ (eraseNames c) (eraseNames y) (eraseNames n)
    | .match_ s arms => .match_ (eraseNames s) (eraseNamesArms arms)
    | .sym s => .sym s
    | .chr c => .chr c
    | .int n => .int n
    | .recClosed fs => .recClosed (eraseNamesFields fs)

  def eraseNamesList : List Term → List Term
    | [] => []
    | t :: ts => eraseNames t :: eraseNamesList ts

  def eraseNamesArms : List (Pat × Term) → List (Pat × Term)
    | [] => []
    | (p, b) :: rest => (eraseNamesPat p, eraseNames b) :: eraseNamesArms rest

  def eraseNamesFields : List (String × Term) → List (String × Term)
    | [] => []
    | (l, t) :: rest => (l, eraseNames t) :: eraseNamesFields rest
end

@[simp] theorem eraseNamesList_length (ts : List Term) :
    (eraseNamesList ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [eraseNamesList, ih]

mutual
  /-- Structural α-equivalence of patterns modulo binder hints. -/
  inductive AlphaEquivPat : Pat → Pat → Prop where
    | any : AlphaEquivPat .any .any
    | var (h₁ h₂ : String) : AlphaEquivPat (.var h₁) (.var h₂)
    | or {l₁ r₁ l₂ r₂} :
        AlphaEquivPat l₁ l₂ → AlphaEquivPat r₁ r₂ → AlphaEquivPat (.or l₁ r₁) (.or l₂ r₂)
    | ctor {tag fs₁ fs₂} :
        AlphaEquivPatList fs₁ fs₂ → AlphaEquivPat (.ctor tag fs₁) (.ctor tag fs₂)
    | sym (s : List Char) : AlphaEquivPat (.sym s) (.sym s)
    | chr (c : Char) : AlphaEquivPat (.chr c) (.chr c)
    | int (n : Int) : AlphaEquivPat (.int n) (.int n)

  inductive AlphaEquivPatList : List Pat → List Pat → Prop where
    | nil : AlphaEquivPatList [] []
    | cons {p₁ p₂ ps₁ ps₂} :
        AlphaEquivPat p₁ p₂ → AlphaEquivPatList ps₁ ps₂ →
        AlphaEquivPatList (p₁ :: ps₁) (p₂ :: ps₂)
end

mutual
  /-- Structural α-equivalence of de Bruijn index terms modulo binder hints. -/
  inductive AlphaEquiv : Term → Term → Prop where
    | var (i : Nat) : AlphaEquiv (.var i) (.var i)
    | ctor {c args₁ args₂} :
        AlphaEquivList args₁ args₂ → AlphaEquiv (.ctor c args₁) (.ctor c args₂)
    | call {name args₁ args₂} :
        AlphaEquivList args₁ args₂ → AlphaEquiv (.call name args₁) (.call name args₂)
    | prim {op args₁ args₂} :
        AlphaEquivList args₁ args₂ → AlphaEquiv (.prim op args₁) (.prim op args₂)
    | lam {h₁ h₂ dom b₁ b₂} :
        AlphaEquiv b₁ b₂ → AlphaEquiv (.lam h₁ dom b₁) (.lam h₂ dom b₂)
    | app {f₁ f₂ a₁ a₂} :
        AlphaEquiv f₁ f₂ → AlphaEquiv a₁ a₂ → AlphaEquiv (.app f₁ a₁) (.app f₂ a₂)
    | letIn {h₁ h₂ v₁ v₂ b₁ b₂} :
        AlphaEquiv v₁ v₂ → AlphaEquiv b₁ b₂ → AlphaEquiv (.letIn h₁ v₁ b₁) (.letIn h₂ v₂ b₂)
    | if_ {c₁ c₂ y₁ y₂ n₁ n₂} :
        AlphaEquiv c₁ c₂ → AlphaEquiv y₁ y₂ → AlphaEquiv n₁ n₂ →
        AlphaEquiv (.if_ c₁ y₁ n₁) (.if_ c₂ y₂ n₂)
    | match_ {s₁ s₂ arms₁ arms₂} :
        AlphaEquiv s₁ s₂ → AlphaEquivArms arms₁ arms₂ →
        AlphaEquiv (.match_ s₁ arms₁) (.match_ s₂ arms₂)
    | sym (s : List Char) : AlphaEquiv (.sym s) (.sym s)
    | chr (c : Char) : AlphaEquiv (.chr c) (.chr c)
    | int (n : Int) : AlphaEquiv (.int n) (.int n)
    | recClosed {fs₁ fs₂} :
        AlphaEquivFields fs₁ fs₂ → AlphaEquiv (.recClosed fs₁) (.recClosed fs₂)

  inductive AlphaEquivList : List Term → List Term → Prop where
    | nil : AlphaEquivList [] []
    | cons {t₁ t₂ ts₁ ts₂} :
        AlphaEquiv t₁ t₂ → AlphaEquivList ts₁ ts₂ →
        AlphaEquivList (t₁ :: ts₁) (t₂ :: ts₂)

  inductive AlphaEquivArms : List (Pat × Term) → List (Pat × Term) → Prop where
    | nil : AlphaEquivArms [] []
    | cons {p₁ p₂ b₁ b₂ r₁ r₂} :
        AlphaEquivPat p₁ p₂ → AlphaEquiv b₁ b₂ → AlphaEquivArms r₁ r₂ →
        AlphaEquivArms ((p₁, b₁) :: r₁) ((p₂, b₂) :: r₂)

  inductive AlphaEquivFields : List (String × Term) → List (String × Term) → Prop where
    | nil : AlphaEquivFields [] []
    | cons {l t₁ t₂ r₁ r₂} :
        AlphaEquiv t₁ t₂ → AlphaEquivFields r₁ r₂ →
        AlphaEquivFields ((l, t₁) :: r₁) ((l, t₂) :: r₂)
end

mutual
  theorem eraseNamesPat_eq_of_alpha {p₁ p₂ : Pat} (h : AlphaEquivPat p₁ p₂) :
      eraseNamesPat p₁ = eraseNamesPat p₂ := by
    cases h with
    | any | var _ _ | sym _ | chr _ | int _ => rfl
    | or hl hr =>
      simp [eraseNamesPat, eraseNamesPat_eq_of_alpha hl, eraseNamesPat_eq_of_alpha hr]
    | ctor hfs =>
      simp [eraseNamesPat, eraseNamesPatList_eq_of_alpha hfs]

  theorem eraseNamesPatList_eq_of_alpha {ps₁ ps₂ : List Pat}
      (h : AlphaEquivPatList ps₁ ps₂) :
      eraseNamesPatList ps₁ = eraseNamesPatList ps₂ := by
    cases h with
    | nil => rfl
    | cons hp hps =>
      simp [eraseNamesPatList, eraseNamesPat_eq_of_alpha hp, eraseNamesPatList_eq_of_alpha hps]
end

mutual
  theorem alphaPat_of_eraseNames_eq (p₁ p₂ : Pat)
      (h : eraseNamesPat p₁ = eraseNamesPat p₂) : AlphaEquivPat p₁ p₂ := by
    cases p₁ with
    | any => cases p₂ <;> simp [eraseNamesPat] at h; exact .any
    | var h₁ => cases p₂ <;> simp [eraseNamesPat] at h; exact .var h₁ _
    | or l₁ r₁ =>
      cases p₂ <;> simp [eraseNamesPat] at h
      rename_i l₂ r₂
      exact .or (alphaPat_of_eraseNames_eq l₁ l₂ h.1) (alphaPat_of_eraseNames_eq r₁ r₂ h.2)
    | ctor t₁ fs₁ =>
      cases p₂ <;> simp [eraseNamesPat] at h
      rename_i t₂ fs₂
      obtain ⟨rfl, hfs⟩ := h
      exact .ctor (alphaPatList_of_eraseNames_eq fs₁ fs₂ hfs)
    | sym s₁ => cases p₂ <;> simp [eraseNamesPat] at h; subst h; exact .sym s₁
    | chr c₁ => cases p₂ <;> simp [eraseNamesPat] at h; subst h; exact .chr c₁
    | int n₁ => cases p₂ <;> simp [eraseNamesPat] at h; subst h; exact .int n₁

  theorem alphaPatList_of_eraseNames_eq (ps₁ ps₂ : List Pat)
      (h : eraseNamesPatList ps₁ = eraseNamesPatList ps₂) : AlphaEquivPatList ps₁ ps₂ := by
    cases ps₁ with
    | nil => cases ps₂ <;> simp [eraseNamesPatList] at h; exact .nil
    | cons p₁ r₁ =>
      cases ps₂ <;> simp [eraseNamesPatList] at h
      rename_i p₂ r₂
      exact .cons (alphaPat_of_eraseNames_eq p₁ p₂ h.1)
        (alphaPatList_of_eraseNames_eq r₁ r₂ h.2)
end

mutual
  theorem eraseNames_eq_of_alpha {t₁ t₂ : Term} (h : AlphaEquiv t₁ t₂) :
      eraseNames t₁ = eraseNames t₂ := by
    cases h with
    | var _ | sym _ | chr _ | int _ => rfl
    | ctor hargs => simp [eraseNames, eraseNamesList_eq_of_alpha hargs]
    | call hargs => simp [eraseNames, eraseNamesList_eq_of_alpha hargs]
    | prim hargs => simp [eraseNames, eraseNamesList_eq_of_alpha hargs]
    | lam hb => simp [eraseNames, eraseNames_eq_of_alpha hb]
    | app hf ha => simp [eraseNames, eraseNames_eq_of_alpha hf, eraseNames_eq_of_alpha ha]
    | letIn hv hb => simp [eraseNames, eraseNames_eq_of_alpha hv, eraseNames_eq_of_alpha hb]
    | if_ hc hy hn =>
      simp [eraseNames, eraseNames_eq_of_alpha hc, eraseNames_eq_of_alpha hy, eraseNames_eq_of_alpha hn]
    | match_ hs harms =>
      simp [eraseNames, eraseNames_eq_of_alpha hs, eraseNamesArms_eq_of_alpha harms]
    | recClosed hfs => simp [eraseNames, eraseNamesFields_eq_of_alpha hfs]

  theorem eraseNamesList_eq_of_alpha {ts₁ ts₂ : List Term}
      (h : AlphaEquivList ts₁ ts₂) :
      eraseNamesList ts₁ = eraseNamesList ts₂ := by
    cases h with
    | nil => rfl
    | cons ht hts =>
      simp [eraseNamesList, eraseNames_eq_of_alpha ht, eraseNamesList_eq_of_alpha hts]

  theorem eraseNamesArms_eq_of_alpha {arms₁ arms₂ : List (Pat × Term)}
      (h : AlphaEquivArms arms₁ arms₂) :
      eraseNamesArms arms₁ = eraseNamesArms arms₂ := by
    cases h with
    | nil => rfl
    | cons hp hb hrest =>
      simp [eraseNamesArms, eraseNamesPat_eq_of_alpha hp, eraseNames_eq_of_alpha hb,
        eraseNamesArms_eq_of_alpha hrest]

  theorem eraseNamesFields_eq_of_alpha {fs₁ fs₂ : List (String × Term)}
      (h : AlphaEquivFields fs₁ fs₂) :
      eraseNamesFields fs₁ = eraseNamesFields fs₂ := by
    cases h with
    | nil => rfl
    | cons ht hrest =>
      simp [eraseNamesFields, eraseNames_eq_of_alpha ht, eraseNamesFields_eq_of_alpha hrest]
end

mutual
  theorem alpha_of_eraseNames_eq (t₁ t₂ : Term)
      (h : eraseNames t₁ = eraseNames t₂) : AlphaEquiv t₁ t₂ := by
    cases t₁ with
    | var i₁ => cases t₂ <;> simp [eraseNames] at h; subst h; exact .var i₁
    | ctor c₁ args₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i c₂ args₂
      obtain ⟨rfl, hargs⟩ := h
      exact .ctor (alphaList_of_eraseNames_eq args₁ args₂ hargs)
    | call n₁ args₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i n₂ args₂
      obtain ⟨rfl, hargs⟩ := h
      exact .call (alphaList_of_eraseNames_eq args₁ args₂ hargs)
    | prim op₁ args₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i op₂ args₂
      obtain ⟨rfl, hargs⟩ := h
      exact .prim (alphaList_of_eraseNames_eq args₁ args₂ hargs)
    | lam _ d₁ b₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i _ d₂ b₂
      obtain ⟨rfl, hb⟩ := h
      exact .lam (alpha_of_eraseNames_eq b₁ b₂ hb)
    | app f₁ a₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i f₂ a₂
      exact .app (alpha_of_eraseNames_eq f₁ f₂ h.1) (alpha_of_eraseNames_eq a₁ a₂ h.2)
    | letIn _ v₁ b₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i _ v₂ b₂
      exact .letIn (alpha_of_eraseNames_eq v₁ v₂ h.1) (alpha_of_eraseNames_eq b₁ b₂ h.2)
    | if_ c₁ y₁ n₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i c₂ y₂ n₂
      exact .if_ (alpha_of_eraseNames_eq c₁ c₂ h.1) (alpha_of_eraseNames_eq y₁ y₂ h.2.1)
        (alpha_of_eraseNames_eq n₁ n₂ h.2.2)
    | match_ s₁ arms₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i s₂ arms₂
      exact .match_ (alpha_of_eraseNames_eq s₁ s₂ h.1)
        (alphaArms_of_eraseNames_eq arms₁ arms₂ h.2)
    | sym s₁ => cases t₂ <;> simp [eraseNames] at h; subst h; exact .sym s₁
    | chr c₁ => cases t₂ <;> simp [eraseNames] at h; subst h; exact .chr c₁
    | int n₁ => cases t₂ <;> simp [eraseNames] at h; subst h; exact .int n₁
    | recClosed fs₁ =>
      cases t₂ <;> simp [eraseNames] at h
      rename_i fs₂
      exact .recClosed (alphaFields_of_eraseNames_eq fs₁ fs₂ h)
  termination_by structural t₁

  theorem alphaList_of_eraseNames_eq (ts₁ ts₂ : List Term)
      (h : eraseNamesList ts₁ = eraseNamesList ts₂) : AlphaEquivList ts₁ ts₂ := by
    cases ts₁ with
    | nil => cases ts₂ <;> simp [eraseNamesList] at h; exact .nil
    | cons t₁ r₁ =>
      cases ts₂ <;> simp [eraseNamesList] at h
      rename_i t₂ r₂
      exact .cons (alpha_of_eraseNames_eq t₁ t₂ h.1) (alphaList_of_eraseNames_eq r₁ r₂ h.2)
  termination_by structural ts₁

  theorem alphaArms_of_eraseNames_eq (arms₁ arms₂ : List (Pat × Term))
      (h : eraseNamesArms arms₁ = eraseNamesArms arms₂) : AlphaEquivArms arms₁ arms₂ := by
    cases arms₁ with
    | nil => cases arms₂ <;> simp [eraseNamesArms] at h; exact .nil
    | cons a₁ r₁ =>
      obtain ⟨p₁, b₁⟩ := a₁
      cases arms₂ with
      | nil => simp [eraseNamesArms] at h
      | cons a₂ r₂ =>
        obtain ⟨p₂, b₂⟩ := a₂
        simp only [eraseNamesArms, List.cons.injEq, Prod.mk.injEq] at h
        exact .cons (alphaPat_of_eraseNames_eq p₁ p₂ h.1.1)
          (alpha_of_eraseNames_eq b₁ b₂ h.1.2)
          (alphaArms_of_eraseNames_eq r₁ r₂ h.2)
  termination_by structural arms₁

  theorem alphaFields_of_eraseNames_eq (fs₁ fs₂ : List (String × Term))
      (h : eraseNamesFields fs₁ = eraseNamesFields fs₂) : AlphaEquivFields fs₁ fs₂ := by
    cases fs₁ with
    | nil => cases fs₂ <;> simp [eraseNamesFields] at h; exact .nil
    | cons f₁ r₁ =>
      obtain ⟨l₁, t₁⟩ := f₁
      cases fs₂ with
      | nil => simp [eraseNamesFields] at h
      | cons f₂ r₂ =>
        obtain ⟨l₂, t₂⟩ := f₂
        simp only [eraseNamesFields, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, ht⟩, hr⟩ := h
        exact .cons (alpha_of_eraseNames_eq t₁ t₂ ht)
          (alphaFields_of_eraseNames_eq r₁ r₂ hr)
  termination_by structural fs₁
end

/-- `AlphaEquiv` coincides with equality of binder-erased de Bruijn representations. -/
theorem eraseNames_alpha_eq {t₁ t₂ : Term} :
    AlphaEquiv t₁ t₂ ↔ eraseNames t₁ = eraseNames t₂ :=
  ⟨eraseNames_eq_of_alpha, alpha_of_eraseNames_eq t₁ t₂⟩

theorem AlphaEquiv.refl (t : Term) : AlphaEquiv t t :=
  alpha_of_eraseNames_eq t t rfl

theorem AlphaEquiv.symm {t₁ t₂ : Term} (h : AlphaEquiv t₁ t₂) : AlphaEquiv t₂ t₁ :=
  alpha_of_eraseNames_eq t₂ t₁ (eraseNames_eq_of_alpha h).symm

theorem AlphaEquiv.trans {t₁ t₂ t₃ : Term}
    (h₁₂ : AlphaEquiv t₁ t₂) (h₂₃ : AlphaEquiv t₂ t₃) : AlphaEquiv t₁ t₃ :=
  alpha_of_eraseNames_eq t₁ t₃ ((eraseNames_eq_of_alpha h₁₂).trans (eraseNames_eq_of_alpha h₂₃))


end Flick.TypeIndex
