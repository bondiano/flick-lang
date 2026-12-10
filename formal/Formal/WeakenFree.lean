import Formal.Weaken

/-!
# Renaming the free variables of a typed term

`Typ.rename` renames along a map `ξ : Γ → Γ'` defined on every variable of `Γ`. A judgment reads
only the variables free in its term, so a map defined on those is enough (`Typ.renameF`), and a
closed term is typed in the empty context wherever it is typed (`Typ.strengthen`).
-/

namespace Flick

variable {S : Sig}

/-- A renaming `ξ : Γ → Γ'` of the variables free in `e`. -/
def RenOn (Γ Γ' : List Scheme) (ξ : Nat → Nat) (e : Tm) : Prop :=
  ∀ (i : Nat) t, e.Free i → Γ[i]? = some t → Γ'[ξ i]? = some t

namespace RenOn
variable {Γ Γ' : List Scheme} {ξ : Nat → Nat} {e : Tm}

theorem sub {d : Tm} (h : RenOn Γ Γ' ξ e) (hd : ∀ i, d.Free i → e.Free i) : RenOn Γ Γ' ξ d :=
  fun i t hi => h i t (hd i hi)

theorem map (h : RenOn Γ Γ' ξ e) (f : Scheme → Scheme) : RenOn (Γ.map f) (Γ'.map f) ξ e := by
  intro i t he hi
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨s, hs, rfl⟩ := hi
  exact ⟨s, h _ _ he hs, rfl⟩

theorem up (h : RenOn Γ Γ' ξ e) (k : Nat) :
    RenOn (Γ.map (Scheme.up k)) (Γ'.map (Scheme.up k)) ξ e :=
  h.map _

theorem lift {d : Tm} (h : RenOn Γ Γ' ξ e) (Δ : List Scheme) {n} (hn : Δ.length = n)
    (hd : ∀ i, d.Free (i + n) → e.Free i) : RenOn (Δ ++ Γ) (Δ ++ Γ') (liftR n ξ) d := by
  intro i t hi hΓ
  subst hn
  unfold liftR
  split
  · rw [List.getElem?_append_left (by omega)] at hΓ ⊢; exact hΓ
  · rw [List.getElem?_append_right (by omega)] at hΓ ⊢
    have he := hd (i - Δ.length) (by rwa [Nat.sub_add_cancel (by omega)])
    simpa using h _ _ he hΓ

/-- The renamed body of an arm stays within the renamed context. -/
theorem frees_lift {b : Tm} {n : Nat} (h : RenOn Γ Γ' ξ e) (hf : ∀ i, b.Free i → i < n + Γ.length)
    (hd : ∀ i, b.Free (i + n) → e.Free i) :
    ∀ i, (b.rename (liftR n ξ)).Free i → i < n + Γ'.length := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Tm.free_rename _ b i hi
  unfold liftR
  split
  · omega
  · have hlt : j - n < Γ.length := by have := hf j hj; omega
    have he := hd (j - n) (by rwa [Nat.sub_add_cancel (by omega)])
    have := getElem?_lt (h _ _ he (List.getElem?_eq_getElem hlt))
    omega

end RenOn

/-- **A typed term renamed along a map of its free variables** is typed. -/
theorem Typ.renameF {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ {Γ' ξ}, RenOn Γ Γ' ξ e → Typ S Ψ Θ Γ' (e.rename ξ) J := by
  induction h with
  | conv _ he ih => intro _ _ hξ; exact .conv (ih hξ) he
  | var hi hts hH hT => intro _ _ hξ; exact .var (hξ _ _ rfl hi) hts hH hT
  | allVar hi hk hc => intro _ _ hξ; exact .allVar (hξ _ _ rfl hi) hk hc
  | allI hv _ ih => intro _ _ hξ; exact .allI hv.rename (ih (hξ.up _))
  | lam hb hn hT ih =>
    intro _ _ hξ
    exact .lam (ih (hξ.lift [_] rfl fun _ h => h)) (hn.rename _) hT
  | app _ _ hψ hT ih₁ ih₂ =>
    intro _ _ hξ; exact .app (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h)) hψ hT
  | let_ _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .let_ (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.lift [_] rfl fun _ h => .inr h))
  | letGen _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .letGen (ih₁ ((hξ.sub fun _ h => .inl h).up _)) (ih₂ (hξ.lift [_] rfl fun _ h => .inr h))
  | letrec hf hn _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .letrec (ih₁ (hξ.lift [_, _] rfl fun _ h => .inl h)) (hn.rename _)
      (ih₂ (hξ.lift [_] rfl fun _ h => .inr h))
  | fix hf hn hT ih =>
    intro _ _ hξ
    exact .fix (ih (hξ.lift [_, _] rfl fun _ h => h)) (hn.rename _) hT
  | lit => intro _ _ _; exact .lit
  | loc hl => intro _ _ _; exact .loc hl
  | const hc hT => intro _ _ _; exact .const hc hT
  | ctor hK hk hH hT => intro _ _ _; exact .ctor hK hk hH hT
  | rnil => intro _ _ _; exact .rnil
  | rcons hR hl _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .rcons hR hl (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h))
  | proj _ hf hT ih => intro _ _ hξ; exact .proj (ih hξ) hf hT
  | update _ hf _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .update (ih₁ (hξ.sub fun _ h => .inl h)) hf (ih₂ (hξ.sub fun _ h => .inr h))
  | match_ _ _ hc ih₁ ih₂ =>
    intro _ ξ hξ
    exact .match_ (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h))
      (by rw [Tm.unguarded_rename]; exact hc.map (Homo.rename ξ))
  | anil => intro _ _ _; exact .anil
  | acons hp _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .acons hp (ih₁ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inl h))
      (ih₂ (hξ.sub fun _ h => .inr h))
  | aref hK hU hn hfr hlc hpA _ _ ihA ihr =>
    intro _ _ hξ
    exact .aref hK hU (hn.rename _) (hξ.frees_lift hfr fun _ h => .inl h)
      (fun l h => hlc l ((Tm.has_rename _ _ _).mp h))
      (fun θ hθ hu => hpA θ ((Fits.rename_iff _ _ _).mp hθ) hu)
      (fun θ hθ hu => ihA θ ((Fits.rename_iff _ _ _).mp hθ) hu
        (((hξ.up _).map _).lift _ (hpA θ ((Fits.rename_iff _ _ _).mp hθ) hu).spine_binds
          fun _ h => .inl h))
      (ihr (hξ.sub fun _ h => .inr h))
  | aguard hp _ _ _ ih₁ ih₂ ih₃ =>
    intro _ _ hξ
    exact .aguard hp (ih₁ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inl h))
      (ih₂ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inr (.inl h)))
      (ih₃ (hξ.sub fun _ h => .inr (.inr h)))
  | todo => intro _ _ _; exact .todo
  | task he hψ hn hT ih => intro _ _ hξ; exact .task (ih hξ) hψ (hn.rename _) hT
  | await _ hφ hT ih => intro _ _ hξ; exact .await (ih hξ) hφ hT
  | lazy _ hψ hn hφ ih => intro _ _ hξ; exact .lazy (ih hξ) hψ (hn.rename _) hφ
  | force _ hφ hT ih => intro _ _ hξ; exact .force (ih hξ) hφ hT
  | lazyLoc hl => intro _ _ _; exact .lazyLoc hl
  | settle hl _ hψ hφ hT ih => intro _ _ hξ; exact .settle hl (ih hξ) hψ hφ hT
  | raise _ hφ ih => intro _ _ hξ; exact .raise (ih hξ) hφ
  | raiseAdt _ hU hφ ih => intro _ _ hξ; exact .raiseAdt (ih hξ) hU hφ
  | errVal _ hU hE ih => intro _ _ hξ; exact .errVal (ih hξ) hU hE
  | funcRef _ hc ih =>
    intro _ _ hξ
    have h := ih hξ
    rw [hc.rename] at h ⊢
    exact .funcRef h hc
  | tryR _ _ hφ hs ih₁ ih₂ =>
    intro _ _ hξ; exact .tryR (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h)) hφ hs
  | tryP _ _ ih₁ ih₂ =>
    intro _ _ hξ; exact .tryP (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h))
  | handle hv _ hU hE _ hc ha hφ ih₁ ih₂ =>
    intro _ ξ hξ
    exact .handle hv.rename (ih₁ (hξ.sub fun _ h => .inl h)) hU hE (ih₂ (hξ.sub fun _ h => .inr h))
      hc ha hφ
  | hnil hH => intro _ _ _; exact .hnil hH
  | hcons hp _ _ hH ih₁ ih₂ =>
    intro _ _ hξ
    exact .hcons hp (ih₁ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inl h))
      (ih₂ (hξ.sub fun _ h => .inr h)) hH
  | hguard hp _ _ _ hH ih₁ ih₂ ih₃ =>
    intro _ _ hξ
    exact .hguard hp (ih₁ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inl h))
      (ih₂ (hξ.lift _ (by simpa using hp.binds) fun _ h => .inr (.inl h)))
      (ih₃ (hξ.sub fun _ h => .inr (.inr h))) hH
  | scope hn hF _ hφ' hφ hT ih =>
    intro _ _ hξ
    exact .scope (hn.rename _) hF (ih ((hξ.up 1).lift [_] rfl fun _ h => h)) hφ' hφ hT
  | inside hF _ hφ' ht hε hφ hT ih => intro _ _ hξ; exact .inside hF (ih hξ) hφ' ht hε hφ hT
  | cap => intro _ _ _; exact .cap
  | own => intro _ _ _; exact .own
  | drec hc hk hr hn hT ih => intro _ _ hξ; exact .drec hc hk (ih hξ) (hn.rename _) hT
  | dnil => intro _ _ _; exact .dnil
  | dcons _ _ ih₁ ih₂ =>
    intro _ _ hξ; exact .dcons (ih₁ ((hξ.sub fun _ h => .inl h).up _)) (ih₂ (hξ.sub fun _ h => .inr h))
  | dproj _ hc hk hl hts hH hT ih => intro _ _ hξ; exact .dproj (ih hξ) hc hk hl hts hH hT
  | perform hus hop hT => intro _ _ _; exact .perform hus hop hT
  | hanil => intro _ _ _; exact .hanil
  | hatail hus hop _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .hatail hus hop (ih₁ (hξ.lift [_] rfl fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h))
  | haabort hus hop _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .haabort hus hop (ih₁ (hξ.lift [_] rfl fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h))
  | hactl hus hop _ _ ih₁ ih₂ =>
    intro _ _ hξ
    exact .hactl hus hop (ih₁ (hξ.lift [_, _] rfl fun _ h => .inl h))
      (ih₂ (hξ.sub fun _ h => .inr h))
  | hdl hus _ hn _ hψ _ hφ₀ hOb hc hφ hT ih₁ ih₂ ih₃ =>
    intro _ ξ hξ
    exact .hdl hus (ih₁ ((hξ.sub fun _ h => .inl h).up 1)) (hn.rename ξ)
      (ih₂ (hξ.sub fun _ h => .inr (.inl h))) hψ (ih₃ (hξ.sub fun _ h => .inr (.inr h))) hφ₀ hOb
      ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_rename]; exact hc' o c a b ho⟩ hφ hT
  | hwith hus hℓ _ _ hψ _ hφ₀ hc hφ hT ha ih₁ ih₂ ih₃ =>
    intro _ ξ hξ
    exact .hwith hus hℓ (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr (.inl h))) hψ
      (ih₃ (hξ.sub fun _ h => .inr (.inr h))) hφ₀ ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_rename]; exact hc' o c a b ho⟩ hφ hT ha
  | hctl hus hℓ _ _ hψ hop hc htl hE hk hno hp hφ₀ _ hl hcm hφ hT ha ih₁ ih₂ _ ih₄ =>
    intro _ ξ hξ
    subst hk
    rw [Tm.rename, (plug_hole_closed hp).rename]
    exact .hctl hus hℓ (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr (.inl h))) hψ hop
      hc htl hE rfl hno hp hφ₀ (ih₄ (hξ.sub fun _ h => .inr (.inr (.inl h)))) hl
      ⟨hcm.1, fun h => hcm.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_rename]; exact hc' o c a b ho⟩ hφ hT ha
  | hkeep hus hℓ _ _ hφ₀ hc hle hφ hT ih₁ ih₂ =>
    intro _ ξ hξ
    exact .hkeep hus hℓ (ih₁ (hξ.sub fun _ h => .inl h)) (ih₂ (hξ.sub fun _ h => .inr h)) hφ₀
      ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_rename]; exact hc' o c a b ho⟩ hle hφ hT
  | hkarm hus hℓ _ hop hE hk hno hp hφ₀ hc _ hle hφ hT ih₁ _ ih₃ =>
    intro _ ξ hξ
    subst hk
    rw [Tm.rename, (plug_hole_closed hp).rename]
    exact .hkarm hus hℓ (ih₁ (hξ.sub fun _ h => .inl h)) hop hE rfl hno hp hφ₀
      ⟨hc.1, fun h => hc.2 fun hc' => h fun o c a b ho => by
        rw [Tm.armOf_rename]; exact hc' o c a b ho⟩ (ih₃ (hξ.sub fun _ h => .inr (.inl h))) hle hφ hT
  | hres hℓ _ hA ha hp hl hcp hφ hT ih₁ _ =>
    intro _ ξ hξ
    subst ha
    rw [Tm.rename, (plug_hole_closed hp).rename]
    exact .hres hℓ (ih₁ (hξ.sub fun _ h => .inr h)) hA rfl hp hl hcp hφ hT
  | hdone _ ih => intro _ _ hξ; exact .hdone (ih hξ)
  | unw hℓ _ hφ ih => intro _ _ hξ; exact .unw hℓ (ih hξ) hφ
  | kont hl hC hT => intro _ _ _; exact .kont hl hC hT
  | glob hg hts hH hT => intro _ _ _; exact .glob hg hts hH hT

/-- **A closed term is typed in the empty context** wherever it is typed. -/
theorem Typ.strengthen {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) (hc : e.Closed) : Typ S Ψ Θ [] e J := by
  have := h.renameF (Γ' := []) (ξ := id) fun i _ he => (hc i he).elim
  rwa [hc.rename] at this

end Flick
