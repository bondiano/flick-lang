import Formal.Revision.Image

/-!
# A run is carried over

`RunWith.carry`: a run of one program has a run on the other side, of the closed code and at the
images of its values, and the result there is the image of the result. The two sides may compute
differently as long as `Change.Fits` holds: what has a value in the one arithmetic has it in the
other.
-/

namespace Flick.Contract

/-- What `RunWith.carry` asks of the two sides. -/
structure Change.Fits (C : Change) (ρ ρ' : Rules) (P Q : Program) : Prop where
  ctor : ∀ c d, C.ctor c = C.ctor d → c = d
  arity : ∀ c, (C.ctor c).arity = c.arity
  result : ∀ {a b n r}, C.arith a b → a.result n = some r → b.result n = some r
  keep : C.keep = true → Q = P ∧ C.ctor = id ∧ C.arith ρ.code ρ'.code ∧
    ∀ {a b}, C.arith a b → C.arith (ρ.under a) (ρ'.under b)
  /-- The code that stands in place of a name is computed as the code around it. -/
  unfold : C.keep = false → ∀ {a b}, C.arith a b → C.arith ρ.code b ∧ C.arith (ρ.under a) b

variable {P Q : Program} {C : Change} {ρ ρ' : Rules}

/-- **A run is carried over.** -/
theorem RunWith.carry (hC : C.Fits ρ ρ' P Q) {j j' : Job} {v : Val} (h : RunWith ρ P j v)
    (hj : JobImage P C ρ.code j j') : ∃ w, RunWith ρ' Q j' w ∧ Image P C ρ.code v w := by
  induction h generalizing j' with
  | var hx =>
    cases hj with | term ha he hc =>
    cases hc
    obtain ⟨w, hw, h⟩ := he _ (.head _) _ hx
    exact ⟨w, .var hw, h⟩
  | int => cases hj with | term ha he hc => cases hc; exact ⟨_, .int, .int⟩
  | bool => cases hj with | term ha he hc => cases hc; exact ⟨_, .bool, .bool⟩
  | unit => cases hj with | term ha he hc => cases hc; exact ⟨_, .unit, .unit⟩
  | con => cases hj with | term ha he hc => cases hc; exact ⟨_, .con, .con .nil⟩
  | lam =>
    cases hj with | term ha he hc =>
    cases hc with | lam hc =>
    obtain ⟨f, h, h'⟩ := he.choose
    exact ⟨_, .lam, .clo f ha hc h h'⟩
  | add _ _ hr ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | add h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    cases h₁'; cases h₂'
    exact ⟨_, .add h₁ h₂ (hC.result ha hr), .int⟩
  | sub _ _ hr ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | sub h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    cases h₁'; cases h₂'
    exact ⟨_, .sub h₁ h₂ (hC.result ha hr), .int⟩
  | neg _ hr ih =>
    cases hj with | term ha he hc =>
    cases hc with | neg h =>
    obtain ⟨_, h, h'⟩ := ih (.term ha he h)
    cases h'
    exact ⟨_, .neg h (hC.result ha hr), .int⟩
  | cmp _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | cmp h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    cases h₁'; cases h₂'
    exact ⟨_, .cmp h₁ h₂, .bool⟩
  | boolEq _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | boolEq h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    cases h₁'; cases h₂'
    exact ⟨_, .boolEq h₁ h₂, .bool⟩
  | tagEq _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | tagEq h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    cases h₁'; cases h₂'
    refine ⟨_, .tagEq h₁ h₂, ?_⟩
    rw [show ∀ c d, (C.ctor c == C.ctor d) = (c == d) from fun c d => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨hC.ctor c d, fun h => h ▸ rfl⟩]
    exact .bool
  | not _ ih =>
    cases hj with | term ha he hc =>
    cases hc with | not h =>
    obtain ⟨_, h, h'⟩ := ih (.term ha he h)
    cases h'
    exact ⟨_, .not h, .bool⟩
  | and _ ih =>
    cases hj with | term ha he hc =>
    cases hc with | and h₁ h₂ =>
    obtain ⟨w, h, h'⟩ := ih (.term ha (he.mono (by simp [Term.vars])) (.ite h₁ h₂ .bool))
    exact ⟨w, .and h, h'⟩
  | or _ ih =>
    cases hj with | term ha he hc =>
    cases hc with | or h₁ h₂ =>
    obtain ⟨w, h, h'⟩ := ih (.term ha (he.mono (by simp [Term.vars])) (.ite h₁ .bool h₂))
    exact ⟨w, .or h, h'⟩
  | @ite _ _ b _ _ _ _ _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | ite h₁ h₂ h₃ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    cases h₁'
    cases b
    · obtain ⟨w, h, h'⟩ := ih₂ (.term ha he.right.right h₃)
      exact ⟨w, .ite h₁ h, h'⟩
    · obtain ⟨w, h, h'⟩ := ih₂ (.term ha he.right.left h₂)
      exact ⟨w, .ite h₁ h, h'⟩
  | bind _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | bind h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨w, h₂, h₂'⟩ := ih₂ (.term ha (.cons h₁' he.right) h₂)
    exact ⟨w, .bind h₁ h₂, h₂'⟩
  | case _ _ ih₁ ih₂ =>
    cases hj with | term ha he hc =>
    cases hc with | case h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨w, h₂, h₂'⟩ := ih₂ (.arms ha he.right h₁' h₂)
    exact ⟨w, .case h₁ h₂, h₂'⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    cases hj with | term ha he hc =>
    cases hc with | app h₁ h₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term ha he.left h₁)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term ha he.right h₂)
    obtain ⟨w, h₃, h₃'⟩ := ih₃ (.apply h₁' h₂')
    exact ⟨w, .app h₁ h₂ h₃, h₃'⟩
  | @fn f g a env hg hp =>
    cases hj with | term ha he hc =>
    cases hc with
    | keep hk =>
      obtain ⟨rfl, -⟩ := hC.keep hk
      exact ⟨_, .fn hg hp, .fn hk .nil⟩
    | unfold hk hd hc =>
      simp only [Program.code?, hg, Option.some.injEq] at hd
      subst hd
      rcases hps : g.params with _ | ⟨p, ps⟩
      · exact absurd hps hp
      · simp only [hps, lams, List.map_cons, List.foldr_cons] at hc
        cases hc with | lam hc =>
        exact ⟨_, .lam, .code (env := []) (fun _ => .unit) hk (hC.unfold hk ha).1
          (by simp [Val.view, hg, hps, bindAll, lams]) hc (by simp) (by simp)⟩
  | const hg hp _ ih =>
    cases hj with | term ha he hc =>
    cases hc with
    | keep hk =>
      obtain ⟨rfl, hκ, hcode, -⟩ := hC.keep hk
      obtain ⟨w, h, h'⟩ := ih (.term hcode .nil (.refl hk hκ _))
      exact ⟨w, .const hg hp h, h'⟩
    | unfold hk hd hc =>
      simp only [Program.code?, hg, hp, List.map_nil, lams, List.foldr_nil,
        Option.some.injEq] at hd
      subst hd
      exact ih (.term (hC.unfold hk ha).1 .nil hc)
  | value hf ht _ ih =>
    cases hj with | term ha he hc =>
    cases hc with
    | keep hk =>
      obtain ⟨rfl, hκ, -, hunder⟩ := hC.keep hk
      obtain ⟨w, h, h'⟩ := ih (.term (hunder ha) .nil (.refl hk hκ _))
      exact ⟨w, .value hf ht h, h'⟩
    | unfold hk hd hc =>
      simp only [Program.code?, hf, ht, Option.some.injEq] at hd
      subst hd
      exact ih (.term (hC.unfold hk ha).2 .nil hc)
  | method ht _ ih =>
    cases hj with | term ha he hc =>
    cases hc with
    | keep hk =>
      obtain ⟨rfl, hκ, -, hunder⟩ := hC.keep hk
      obtain ⟨w, h, h'⟩ := ih (.term (hunder ha) .nil (.refl hk hκ _))
      exact ⟨w, .method ht h, h'⟩
    | unfold hk hd hc =>
      simp only [Program.code?, ht, Option.some.injEq] at hd
      subst hd
      exact ih (.term (hC.unfold hk ha).2 .nil hc)
  | operator ht _ ih =>
    cases hj with | term ha he hc =>
    cases hc with
    | keep hk =>
      obtain ⟨rfl, hκ, -⟩ := hC.keep hk
      obtain ⟨w, h, h'⟩ := ih (.term ha .nil (.refl hk hκ _))
      exact ⟨w, .operator ht h, h'⟩
    | unfold hk hd hc =>
      simp only [Program.code?, ht, Option.some.injEq] at hd
      subst hd
      exact ih (.term ha .nil hc)
  | beta h ih =>
    cases hj with | apply hf hu =>
    cases hf with
    | stand => cases h with | var h => simp [List.lookup_cons] at h
    | clo f ha hc he he' =>
      obtain ⟨w, h, h'⟩ := ih (.term ha (.cons hu (.of he he')) hc)
      exact ⟨w, .beta h, h'⟩
  | fill h =>
    cases hj with | apply hf hu =>
    cases hf with | con hs =>
    exact ⟨_, .fill (by rw [hC.arity, ← hs.length]; exact h), .con (hs.snoc hu)⟩
  | more hg h =>
    cases hj with | apply hf hu =>
    cases hf with
    | fn hk hs =>
      obtain ⟨rfl, -⟩ := hC.keep hk
      exact ⟨_, .more hg (hs.length ▸ h), .fn hk (hs.snoc hu)⟩
    | code f hk ha hv hc he he' =>
      obtain ⟨x, rest, hd, heq⟩ := Val.view_fn hg hv
      simp only [Prod.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_map, List.length_cons] at hlen
      rcases rest with _ | ⟨y, rest⟩
      · simp at hlen; omega
      simp only [lams, List.foldr_cons] at hc
      cases hc with | lam hc =>
      obtain ⟨f', h₁, h₂⟩ := (EnvImage.cons hu (.of he he')).choose
      refine ⟨_, .beta .lam, .code f' hk ha ?_ hc h₁ h₂⟩
      simp only [Val.view, hg, drop_snoc hd, bindAll_snoc hd]; rfl
  | call hg h _ ih =>
    cases hj with | apply hf hu =>
    cases hf with
    | fn hk hs =>
      obtain ⟨rfl, hκ, hcode, -⟩ := hC.keep hk
      obtain ⟨w, hw, h'⟩ := ih (.term hcode (.bindAll _ (hs.snoc hu) .nil) (.refl hk hκ _))
      exact ⟨w, .call hg (hs.length ▸ h) hw, h'⟩
    | code f hk ha hv hc he he' =>
      obtain ⟨x, rest, hd, heq⟩ := Val.view_fn hg hv
      simp only [Prod.mk.injEq, true_and] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_map, List.length_cons] at hlen
      rcases rest with _ | ⟨y, rest⟩
      · obtain ⟨w, hw, h'⟩ := ih (.term ha
          (by rw [bindAll_snoc hd]; exact .cons hu (.of he he')) (by simpa [lams] using hc))
        exact ⟨w, .beta hw, h'⟩
      · simp at hlen; omega
  | hit hp _ ih =>
    cases hj with | arms ha he hv hc =>
    cases hc with | cons hc _ =>
    obtain ⟨cs, hcs, hn, hs⟩ := Pat.hit_image hC.ctor hp hv
    obtain ⟨w, h, h'⟩ := ih (.term ha
      (he.left.append (cs := cs.reverse) (by simp [hn]) (by simpa using hs.reverse)) hc)
    exact ⟨w, .hit hcs h, h'⟩
  | miss hp _ ih =>
    cases hj with | arms ha he hv hc =>
    cases hc with | cons _ hc =>
    obtain ⟨w, h, h'⟩ := ih (.arms ha he.right hv hc)
    exact ⟨w, .miss (Pat.miss_image hC.ctor hp hv) h, h'⟩

end Flick.Contract
