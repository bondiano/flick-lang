import Formal

/-!
# Tactics of a certificate

A certificate (`docs/formal/certificates.md`) types a closed program of the model's generator
with every type written out: capture rows are finite sets, written as predicates
`fun x => x = e₁ ∨ …`, the rows of a type row terms, and those of a judgment the predicates
they stand for (`Ty.asRow`). Its side conditions are inclusions and equalities of such sets,
under substitution too (`Row.substT`, `Caps.substT` are existentials). These tactics close them the
way `elide_eq` does (`Live/Elide.lean`): split an element by its constructor, an atom into
`.v n` or `.r p`, and leave the rest to `simp_all` and `omega`. Each is kernel-checked: a
tactic that fails is a certificate that fails, never an assumption.
-/

namespace Flick

/-- The one fact `Outlives C₀ s₀`. -/
def Facts.single (C₀ : Caps) (s₀ : Ty) : Facts := fun C s => C = C₀ ∧ s = s₀

@[simp] theorem Facts.single_substT (C₀ : Caps) (s₀ : Ty) (σ : Atom → Ty) :
    (Facts.single C₀ s₀).substT σ = Facts.single (C₀.substT σ) (s₀.substT σ) := by
  funext C s
  simp only [Facts.substT, Facts.single, eq_iff_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

@[simp] theorem Facts.bnd_substT (i : Nat) (D : Caps) (σ : Atom → Ty) :
    (Facts.bnd i D).substT σ = Facts.single (Caps.substT σ (· = .v i)) (.caps (D.substT σ)) := by
  funext C s
  simp only [Facts.substT, Facts.bnd, Facts.single, eq_iff_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, by simp [Ty.substT]⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, by simp [Ty.substT]⟩

theorem Facts.single_congr {C C' : Caps} {t t' : Ty} (hC : C = C') (ht : t = t') :
    Facts.single C t = Facts.single C' t' := by
  subst hC; subst ht; rfl

theorem Facts.union_congr {A A' B B' : Facts} (hA : A = A') (hB : B = B') :
    Facts.union A B = Facts.union A' B' := by
  subst hA; subst hB; rfl

/-- Substitutions that put the same for each atom of `C` agree on it; `o` they never move. -/
theorem Caps.substT_congr {C : Caps} {σ σ' : Atom → Ty}
    (h : ∀ b, C b → b.substTy σ = b.substTy σ') : C.substT σ = C.substT σ' := by
  funext a
  simp only [Caps.substT, eq_iff_iff]
  exact ⟨fun ⟨b, hb, hr⟩ => ⟨b, hb, h b hb ▸ hr⟩, fun ⟨b, hb, hr⟩ => ⟨b, hb, (h b hb).symm ▸ hr⟩⟩

theorem Row.ofCaps_owner : Row.ofCaps (fun x => x = .o) = Row.none := by
  funext x; cases x <;> simp [Row.ofCaps, Row.none]

theorem Stage.use_owner (φ : Stage) : Stage.use φ (fun x => x = .o) = φ := by
  cases φ with
  | pure => rfl
  | rt r e =>
    simp only [Stage.use, Row.ofCaps_owner]
    congr 1
    funext x
    simp [Row.union, Row.none]

theorem Row.Sub.of_none (r : Row) : Row.Sub Row.none r := fun _ h => h.elim

theorem Caps.Sub.of_empty (C : Caps) : Caps.Sub Caps.none C := fun _ h => h.elim

theorem Caps.none_ne_owner : (Caps.none = fun x => x = .o) = False :=
  eq_false fun h => (congrFun h .o).mpr rfl

theorem Caps.none_apply (a : Atom) : Caps.none a = False := rfl

theorem Caps.substT_none (σ : Atom → Ty) : Caps.substT σ Caps.none = Caps.none := by
  funext a; simp [Caps.substT, Caps.none]

theorem Caps.substT_atom (σ : Atom → Ty) (b : Atom) :
    Caps.substT σ (fun x => x = b) = (b.substTy σ).reach := by
  funext a; simp [Caps.substT]

theorem Caps.substT_or (σ : Atom → Ty) (A B : Caps) :
    Caps.substT σ (fun x => A x ∨ B x) = fun x => A.substT σ x ∨ B.substT σ x := by
  funext a; simp [Caps.substT, or_and_right, exists_or]

end Flick

namespace Flick.Cert

/-- The simp set of the finite sets of a certificate: elements, atoms, reach, substitution. -/
macro "cert_simp" : tactic => `(tactic| (simp_all [Row.union, Row.ofCaps, Row.plain, Row.single,
  Row.inst, Ty.tcon, Elem.nm₀, Row.none, Row.substT, Ty.substT, Caps.substT, Atom.substTy,
  Atom.substRow, Caps.none, Ty.reach, instT,
  liftT, Ty.up, Ty.ren, Atom.up, Atom.ty, Ty.asRow, Ty.asStage, Row.err, Row.scope, Row.disch,
  Row.back, Row.nameClose, Row.less, Row.obs, shiftV, and_assoc] <;> omega))

/-- `h : x ∈ A` of a finite set `A`, split into one goal for each element `A` names. Only a
disjunction is split: `rcases` of an `∃` over atoms would split the witness, its `Nat`, and so
on without end. -/
macro "split_mem " h:ident : tactic => `(tactic| (
  (try simp only [Row.union, Row.ofCaps, Row.single, Row.inst, Elem.nm₀, Row.none, Caps.none,
    Ty.reach, Row.scope, Row.disch, Ty.asRow] at $h:ident)
  repeat' (obtain $h:ident | $h:ident := ($h:ident : _ ∨ _))))

/-- `C = C'` or `C ⊆ C'` of finite sets of atoms. -/
macro "caps_set" : tactic => `(tactic| first
  | rfl
  | exact Caps.Sub.refl _
  | exact Caps.Sub.of_empty _
  | (funext x; rcases x with n | p | _ <;> cert_simp)
  | (simp only [Caps.Sub]; intro x hx; rcases x with n | p | _ <;> split_mem hx <;> cert_simp))

/-- `r = r'` or `r ⊆ r'` of finite rows. -/
macro "row_set" : tactic => `(tactic| first
  | rfl
  | exact Row.Sub.refl _
  | exact Row.Sub.of_none _
  | (funext x
     rcases x with ⟨_, _⟩ | a | ⟨_, _, a⟩ | ⟨a, _⟩ | ⟨v, _, a⟩ <;> (try cases a) <;> (try cases v) <;>
       cert_simp)
  | (simp only [Row.Sub]
     intro x hx
     rcases x with ⟨_, _⟩ | a | ⟨_, _, a⟩ | ⟨a, _⟩ | ⟨v, _, a⟩ <;> (try cases a) <;> (try cases v) <;>
       split_mem hx <;> cert_simp))

/-- `φ ≤ φ'` of concrete stages, `Stage.use` unfolded. -/
macro "stage_le" : tactic => `(tactic| first
  | exact Stage.le_refl _
  | (simp only [Ty.asStage, Stage.use, Stage.le, Stage.use_none, Stage.use_owner] <;>
     first
     | trivial
     | exact Stage.le_refl _
     | (refine ⟨?_, ?_⟩ <;> row_set)))

/-- `σ.inst ts = T` of a concrete scheme at a concrete instance. An arrow of the scheme without
captures is not one that admits the owner element, which `Caps.none_ne_owner` refutes before
the sets of the other arrows are compared: `inst_le` goes on to compare them by `≤`. -/
macro "inst_eq" : tactic => `(tactic| (
  simp only [Scheme.inst, Scheme.mono, Scheme.up, Scheme.substT, liftT_zero, Ty.up_def, Ty.substT,
    Ty.isStage, ite_true, Ty.spine, Lit.base]
  try simp [instT, liftT, Ty.up, Ty.ren, Ty.substT, Ty.isStage, Ty.spine, shiftV, Lit.base,
    Caps.none_ne_owner]
  all_goals first
    | caps_set
    | row_set
    | ((repeat' apply And.intro) <;> first | caps_set | row_set)))

/-- `s.Closed s.k` of a concrete scheme: two substitutions that agree on its variables agree
on it, rows and capture rows compared point by point, its facts by their parts. -/
macro "closed_tac" : tactic => `(tactic| (
  intro σ σ' hσ
  refine ⟨?_, ?_⟩
  · simp [Ty.substT, Ty.isStage, Ty.spine, hσ]
    all_goals first
      | (funext x
         rcases x with ⟨_, _⟩ | a | ⟨_, _, a⟩ | ⟨a, _⟩ | ⟨v, _, a⟩ <;>
           simp [Row.substT, Caps.substT, Atom.substTy, Atom.substRow, hσ, and_assoc])
      | ((repeat' apply And.intro) <;> funext x <;>
         rcases x with ⟨_, _⟩ | a | ⟨_, _, a⟩ | ⟨a, _⟩ | ⟨v, _, a⟩ <;>
           simp [Row.substT, Caps.substT, Atom.substTy, Atom.substRow, hσ, and_assoc])
  · simp only [Facts.single_substT, Facts.bnd_substT, Facts.union_substT, Facts.none_substT]
    repeat' (first | apply Facts.union_congr | apply Facts.single_congr)
    all_goals first
      | rfl
      | (apply Caps.substT_congr; intro b hb
         repeat' (obtain hb | hb := (hb : _ ∨ _))
         all_goals (subst hb; simp [Atom.substTy, hσ]))
      | (congr 1; apply Caps.substT_congr; intro b hb
         repeat' (obtain hb | hb := (hb : _ ∨ _))
         all_goals (subst hb; simp [Atom.substTy, hσ]))
      | simp [Ty.substT, hσ]))

theorem Ty.unspine_eq : ∀ {a : Ty} {T : Name} {us : List Ty}, a.unspine = some (T, us) →
    a = Ty.tcon T us
  | .adt _, _, _, h => by simp [Ty.unspine] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .tapp f x, T, us, h => by
    simp only [Ty.unspine, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T', vs, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Ty.unspine_eq hf]; simp [Ty.tcon]

/-- The premises of `LeLive.data` for the arguments from the `j`-th on, one by one. -/
def DataArgs (S : Sig) (T : Name) : Nat → List Ty → List Ty → Prop
  | j, u :: us, u' :: us' => Caps.Sub u.reach u'.reach ∧
      (S.hidden T ≠ some j → (S.var T j = .pos → LeLive S u u') ∧
        (S.var T j = .neg → LeLive S u' u) ∧ (S.var T j = .inv → u = u')) ∧
      DataArgs S T (j + 1) us us'
  | _, [], [] => True
  | _, _, _ => False

theorem DataArgs.at {T : Name} : ∀ {n : Nat} {us us' : List Ty}, DataArgs S T n us us' →
    us.length = us'.length ∧ ∀ j u u', us[j]? = some u → us'[j]? = some u' →
      Caps.Sub u.reach u'.reach ∧ (S.hidden T ≠ some (n + j) →
        (S.var T (n + j) = .pos → LeLive S u u') ∧ (S.var T (n + j) = .neg → LeLive S u' u) ∧
        (S.var T (n + j) = .inv → u = u'))
  | _, [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | n, u :: us, u' :: us', ⟨hr, hv, h⟩ => by
    obtain ⟨hl, hs⟩ := DataArgs.at h
    refine ⟨by simp [hl], fun j x x' hx hx' => ?_⟩
    rcases j with _ | j
    · simp at hx hx'; subst hx; subst hx'; exact ⟨hr, hv⟩
    · simp at hx hx'
      have := hs j x x' hx hx'
      rwa [show n + 1 + j = n + (j + 1) by omega] at this
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

/-- `LeLive.data` of two concrete spines of the same type. -/
theorem LeLive.data_of {a b : Ty} {T : Name} {us us' : List Ty} (ha : a.unspine = some (T, us))
    (hb : b.unspine = some (T, us')) (h : DataArgs S T 0 us us') : LeLive S a b := by
  obtain ⟨hl, hs⟩ := h.at
  refine .data hl (fun j u u' x x' => (hs j u u' x x').1)
    (fun j u u' x x' hh hv => ?_) (fun j u u' x x' hh hv => ?_) (fun j u u' x x' hh hv => ?_)
    (Ty.unspine_eq ha) (Ty.unspine_eq hb)
  all_goals have := (hs j u u' x x').2 (by simpa using hh); simp only [Nat.zero_add] at this
  · exact this.1 hv
  · exact this.2.1 hv
  · exact (this.2.2 hv) ▸ Ty.Equiv.refl

/-- Closes a goal under `h : S.var T j = s` where `T` of the signature has no such variance;
`GenSig.lean`, which knows the variances, gives its rule. -/
syntax "var_absurd" : tactic

/-- The premises of `LeLive.dict` for the arguments from the `j`-th on, one by one. -/
def DictArgs (S : Sig) (c : Nat) : Nat → List Ty → List Ty → Prop
  | j, u :: us, u' :: us' =>
      (S.dictVar c j = .pos → LeLive S u u') ∧
      (S.dictVar c j = .neg → LeLive S u' u ∧ Caps.Sub u.reach u'.reach) ∧
      ((S.dictVar c j = .inv ∨ S.dictVar c j = .bi) → u = u') ∧
      DictArgs S c (j + 1) us us'
  | _, [], [] => True
  | _, _, _ => False

theorem DictArgs.at {c : Nat} : ∀ {n : Nat} {us us' : List Ty}, DictArgs S c n us us' →
    us.length = us'.length ∧ ∀ j u u', us[j]? = some u → us'[j]? = some u' →
      (S.dictVar c (n + j) = .pos → LeLive S u u') ∧
      (S.dictVar c (n + j) = .neg → LeLive S u' u ∧ Caps.Sub u.reach u'.reach) ∧
      ((S.dictVar c (n + j) = .inv ∨ S.dictVar c (n + j) = .bi) → u = u')
  | _, [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | n, u :: us, u' :: us', ⟨hp, hn, hi, h⟩ => by
    obtain ⟨hl, hs⟩ := DictArgs.at h
    refine ⟨by simp [hl], fun j x x' hx hx' => ?_⟩
    rcases j with _ | j
    · simp at hx hx'; subst hx; subst hx'; exact ⟨hp, hn, hi⟩
    · simp at hx hx'
      have := hs j x x' hx hx'
      rwa [show n + 1 + j = n + (j + 1) by omega] at this
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

/-- `LeLive.dict` of two concrete dictionaries of the same class. -/
theorem LeLive.dict_of {c : Nat} {us us' : List Ty} (h : DictArgs S c 0 us us') :
    LeLive S (.dict c (Ty.spine us)) (.dict c (Ty.spine us')) := by
  obtain ⟨hl, hs⟩ := h.at
  refine .dict hl (fun j u u' x x' hv => ?_) (fun j u u' x x' hv => ?_)
    (fun j u u' x x' hv => ?_) (fun j u u' x x' hv => ?_)
  all_goals have := hs j u u' x x'; simp only [Nat.zero_add] at this
  · exact this.1 hv
  · exact (this.2.1 hv).1
  · exact (this.2.1 hv).2
  · exact (this.2.2 hv) ▸ Ty.Equiv.refl

/-- Closes a goal under `h : S.dictVar c j = s` (or disjunction) where class `c` of the
signature has no such variance; `GenSig.lean` gives its rule. -/
syntax "dict_var_absurd" : tactic

/-- `LeLive t t'` of concrete types: the same type, an arrow or a computation whose stage
and reach widen, a record whose fields do, data whose arguments do by their variances, or
a dictionary whose arguments do by the class's variances.
A constructor's type `Sig.ctorTy` is written out first. An invariant argument that is a
capture row, as the one data with hidden storage takes, is equal by its set: an instance
writes it `Caps.substT σ C`, the type it is compared with as the set that comes to. -/
syntax "le_live" : tactic
macro_rules
  | `(tactic| le_live) => `(tactic| first
    | exact LeLive.refl
    | (unfold Sig.ctorTy
       simp only [Ty.arrows, Ty.tcon, List.map, List.foldl, Ty.substT, Ty.isStage, ite_true]
       le_live)
    | (refine LeLive.arrow ?_ ?_ ?_ ?_ <;> first | le_live | stage_le | caps_set)
    | (refine LeLive.eff ?_ ?_ ?_ <;> first | le_live | stage_le | caps_set)
    | (refine LeLive.rcons' ?_ ?_ <;> le_live)
    | (refine LeLive.dict_of ?_
       simp only [DictArgs]
       repeat' (first | apply And.intro | intro (_ : Sig.dictVar _ _ _ = _) |
         intro (_ : Sig.dictVar _ _ _ = _ ∨ _))
       all_goals first | trivial | exact Caps.Sub.refl _ | rfl | le_live | caps_set |
         dict_var_absurd)
    | (refine LeLive.data_of rfl rfl ?_
       simp only [DataArgs]
       repeat' (first | apply And.intro | intro (_ : _ ≠ _) | intro (_ : Sig.var _ _ _ = _))
       all_goals first | trivial | exact Caps.Sub.refl _ | rfl | le_live | caps_set |
         exact congrArg Ty.caps (by caps_set) | var_absurd))

theorem le_of_eq {S : Sig} {a b : Ty} (h : a = b) : LeLive S a b := h ▸ .refl

/-- `LeLive S (σ.inst ts) T` of a concrete scheme at a concrete instance: the instance is `T`
(`inst_eq`), or else it is written out, its capture sets computed (`Caps.substT_atom`), and
compared as `le_live` does, rows and stages by what they stand for. -/
macro "inst_le" : tactic => `(tactic| first
  | (apply Cert.le_of_eq; inst_eq)
  | (simp only [Scheme.inst, Scheme.mono, Scheme.up, Scheme.substT, liftT_zero, Ty.up_def,
      Ty.substT, Ty.isStage, ite_true, Ty.spine, Lit.base, instT, liftT, Ty.up, Ty.ren, shiftV,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.lt_irrefl, dite_true, dite_false, List.getElem_cons_zero, List.getElem_cons_succ,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Caps.substT_none, Caps.substT_atom,
      Caps.substT_or, Atom.substTy, Ty.reach, Caps.none_apply, or_false, false_or]; le_live))

/-- The row outside a handler of `E ū` fits its body (`Row.hBody`): `E` in it only at `ū`, its
variables without `E`. -/
macro "body_row" : tactic => `(tactic| (
  intro x hx
  rcases x with ⟨_, _⟩ | a | ⟨_, _, a⟩ | ⟨a, _⟩ | ⟨v, _, a⟩ <;> (try cases a) <;> (try cases v) <;>
    split_mem hx <;> simp_all [Row.hBody, Sig.answers, Ty.tcon, Ty.asRow, Row.union, Row.inst,
      Row.ofCaps, Row.none, Caps.none]))

/-- `φ₀.ObOut o` of a concrete stage with no obligation about `o`. -/
macro "ob_out" : tactic => `(tactic| (
  refine ⟨fun N c a h => ?_, fun v G a h => ?_⟩ <;>
    simp_all [Stage.svc, Row.Named, Row.single, Row.inst, Row.none, Row.union]))

/-- `Outl Θ C s` of concrete sets: each atom of `C` is reached by `s` or is in a fact about
`s` of `Θ`. -/
theorem outl_declared {Θ : Facts} {C : Caps} {s : Ty}
    (h : ∀ k, C k → s.reach k ∨ ∃ D, Θ D s ∧ D k) : Outl Θ C s := by
  intro k hk
  rcases h k hk with hs | ⟨D, hD, hd⟩
  · exact .inl hs
  · exact Outl.fact hD k hd

macro "outl" : tactic => `(tactic| (
  apply Cert.outl_declared
  intro k hk
  rcases k with n | p | _ <;>
    simp_all [Facts.union, Flick.Facts.single, Facts.none, Facts.bnd, Facts.substT, Ty.substT,
      shiftV, Ty.reach, Caps.substT, Atom.substTy, Caps.none, instT, liftT, Ty.up, Ty.ren, Atom.up,
      Atom.ty,
      or_and_right, exists_or] <;>
      omega))

/-- `σ.Holds Θ ts`: each fact of the scheme at the instance, shifted under binders or not. -/
macro "holds" : tactic => `(tactic| first
  | exact Cert.holds_none _
  | (intro C r h
     simp only [Scheme.up, Scheme.substT, Scheme.mono, liftT_zero, Flick.Facts.single_substT,
       Flick.Facts.bnd_substT, Facts.union_substT, Facts.none_substT, Facts.union,
       Flick.Facts.single, Facts.none] at h
     repeat' (first | (obtain ⟨rfl, rfl⟩ := h) | (rcases h with h | h))
     all_goals outl))

/-- `Const.ok` of a cell's constant: what the content reaches is in the capacity. -/
macro "cell_ok" : tactic => `(tactic| (
  intro k hk
  left
  rcases k with n | p | _ <;> cert_simp))

end Flick.Cert
