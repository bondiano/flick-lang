import Formal.TypeIndex.Positivity.Strict
import Formal.TypeIndex.Positivity.AdmitDef

namespace Flick.TypeIndex

private theorem matchPat_subterms_bound :
    ∀ {p : Pat} {t : Term} {bs : List Term},
      matchPat p t = .yes bs → ∀ u ∈ bs, termSize u ≤ termSize t
  | .any, _, _, h, u, hu => by simp [matchPat] at h; subst h; cases hu
  | .var _, t, _, h, u, hu => by
    simp [matchPat] at h; subst h
    simp at hu; subst hu; exact Nat.le_refl _
  | .or p₁ p₂, t, bs, h, u, hu => by
    simp only [matchPat] at h
    cases h₁ : matchPat p₁ t <;> cases h₂ : matchPat p₂ t <;>
      simp [h₁, h₂] at h <;> subst h <;> cases hu
  | .ctor tag fs, t, bs, h, u, hu => by
    cases t <;> simp [matchPat] at h
    rename_i c args
    split at h
    · have hlt := matchPatList_subterms_lt c h u hu
      exact Nat.le_of_lt hlt
    · cases h
  | .sym s, t, bs, h, u, hu => by
    cases t <;> simp [matchPat] at h
    split at h <;> cases h; cases hu
  | .chr c, t, bs, h, u, hu => by
    cases t <;> simp [matchPat] at h
    split at h <;> cases h; cases hu
  | .int n, t, bs, h, u, hu => by
    cases t <;> simp [matchPat] at h
    split at h <;> cases h; cases hu
where
  matchPatList_subterms_lt (c : Ctor) :
      ∀ {ps : List Pat} {ts : List Term} {bs : List Term},
        matchPatList ps ts = .yes bs → ∀ u ∈ bs, termSize u < termSize (.ctor c ts)
    | [], [], bs, h, u, hu => by simp [matchPatList] at h; subst h; cases hu
    | [], _ :: _, _, h, _, _ => by simp [matchPatList] at h
    | _ :: _, [], _, h, _, _ => by simp [matchPatList] at h
    | p :: ps, t :: ts, bs, h, u, hu => by
      simp only [matchPatList] at h
      cases hp : matchPat p t <;> cases hps : matchPatList ps ts <;>
        simp [hp, hps] at h
      subst h
      rcases List.mem_append.mp hu with hu1 | hu2
      · have hle := matchPat_subterms_bound hp u hu1
        have hlt : termSize t < termSize (.ctor c (t :: ts)) :=
          termSize_mem_lt c (List.mem_cons_self ..)
        omega
      · have hlt := matchPatList_subterms_lt c hps u hu2
        simp only [termSize, termListSize] at hlt ⊢
        omega

/-- Matching a constructor pattern against a `.param` or `.below` scrutinee
produces bindings strictly smaller than `paramVal`, preserving `EnvSound`. -/
theorem matchPat_preserves_envSound {paramVal scrutVal : Term} {scrutTag : SizeTag}
    {tags : List SizeTag} {vals bs : List Term} {p : Pat}
    (hEnv : EnvSound paramVal tags vals)
    (hScrutParam : scrutTag = .param → termSize scrutVal ≤ termSize paramVal)
    (hScrutBelow : scrutTag = .below → termSize scrutVal < termSize paramVal)
    (hMatch : matchPat p scrutVal = .yes bs) :
    EnvSound paramVal ((patBindTags scrutTag p).reverse ++ tags) (bs.reverse ++ vals) := by
  have hBindsLen : bs.length = p.binds := matchPat_binds_length hMatch
  have hTagLen : (patBindTags scrutTag p).reverse.length = bs.reverse.length := by
    simp [hBindsLen]
  refine ⟨by simp [List.length_append, hTagLen, hEnv.len_eq], ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < (patBindTags scrutTag p).reverse.length
    · rw [List.getElem?_append_left hlt] at hi
      have hltV : i < bs.reverse.length := by omega
      rw [List.getElem?_append_left hltV]
      cases p with
      | var _ =>
        simp only [patBindTags, List.reverse_cons, List.reverse_nil, List.nil_append] at hi hlt
        have hi0 : i = 0 := by simp at hlt; omega
        subst hi0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [matchPat, Matched.yes.injEq] at hMatch
        subst hMatch
        exact ⟨scrutVal, rfl, hScrutParam hi⟩
      | ctor _ fs =>
        exfalso
        have hmem := List.mem_of_getElem? hi
        rw [List.mem_reverse] at hmem
        cases scrutTag <;>
          (simp only [patBindTags] at hmem;
           obtain ⟨_, hEq⟩ := List.mem_replicate.mp hmem;
           cases hEq)
      | any | or _ _ | sym _ | chr _ | int _ =>
        simp [patBindTags] at hlt
    · have hge : (patBindTags scrutTag p).reverse.length ≤ i := by omega
      have hgeV : bs.reverse.length ≤ i := by omega
      rw [List.getElem?_append_right hge] at hi
      rw [List.getElem?_append_right hgeV, ← hTagLen]
      exact hEnv.param_le _ hi
  · intro i hi
    by_cases hlt : i < (patBindTags scrutTag p).reverse.length
    · rw [List.getElem?_append_left hlt] at hi
      have hltV : i < bs.reverse.length := by omega
      rw [List.getElem?_append_left hltV]
      cases p with
      | var _ =>
        simp only [patBindTags, List.reverse_cons, List.reverse_nil, List.nil_append] at hi hlt
        have hi0 : i = 0 := by simp at hlt; omega
        subst hi0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [matchPat, Matched.yes.injEq] at hMatch
        subst hMatch
        exact ⟨scrutVal, rfl, hScrutBelow hi⟩
      | ctor tag fs =>
        have hscrut : scrutTag = .param ∨ scrutTag = .below := by
          have hmem := List.mem_of_getElem? hi
          rw [List.mem_reverse] at hmem
          cases scrutTag with
          | param => exact .inl rfl
          | below => exact .inr rfl
          | itself =>
            simp only [patBindTags] at hmem
            obtain ⟨_, hEq⟩ := List.mem_replicate.mp hmem
            cases hEq
          | unknown =>
            simp only [patBindTags] at hmem
            obtain ⟨_, hEq⟩ := List.mem_replicate.mp hmem
            cases hEq
        have hBound : termSize scrutVal ≤ termSize paramVal := by
          rcases hscrut with rfl | rfl
          · exact hScrutParam rfl
          · exact Nat.le_of_lt (hScrutBelow rfl)
        cases scrutVal <;> simp [matchPat] at hMatch
        rename_i c args
        split at hMatch
        · have hv : bs.reverse[i]? = some bs.reverse[i] := List.getElem?_eq_getElem hltV
          have hmem : bs.reverse[i] ∈ bs :=
            List.mem_reverse.mp (List.getElem_mem hltV)
          have hsubLt := matchPat_subterms_bound.matchPatList_subterms_lt c hMatch _ hmem
          exact ⟨bs.reverse[i], hv, Nat.lt_of_lt_of_le hsubLt hBound⟩
        · cases hMatch
      | any | or _ _ | sym _ | chr _ | int _ =>
        simp [patBindTags] at hlt
    · have hge : (patBindTags scrutTag p).reverse.length ≤ i := by omega
      have hgeV : bs.reverse.length ≤ i := by omega
      rw [List.getElem?_append_right hge] at hi
      rw [List.getElem?_append_right hgeV, ← hTagLen]
      exact hEnv.below_lt _ hi

/-- Matching `Some (c, rest)` on `Symbol.Uncons s` when `termSize (.sym s) ≤ termSize paramVal`
places `rest` in `.below` with `termSize (.sym rest) < termSize paramVal`. -/
theorem uncons_preserves_envSound {paramVal : Term} {s rest : List Char} {ch : Char}
    {scrutTag : SizeTag} {tags : List SizeTag} {vals bs : List Term} {p : Pat}
    (hEnv : EnvSound paramVal tags vals)
    (hTag : scrutTag = .param ∨ scrutTag = .below)
    (hBound : termSize (.sym s) ≤ termSize paramVal)
    (hUncons : Flick.TypeLiterals.uncons s = some (ch, rest))
    (hMatch :
      matchPat p (.ctor (.some (.tuple .char .symbol))
        [.ctor (.pair .char .symbol) [.chr ch, .sym rest]]) = .yes bs) :
    EnvSound paramVal ((unconsArmTags scrutTag p).reverse ++ tags) (bs.reverse ++ vals) := by
  have hRestLt : termSize (.sym rest) < termSize paramVal :=
    Nat.lt_of_lt_of_le (termSize_symbolUncons_lt hUncons) hBound
  have hBindsLen : bs.length = p.binds := matchPat_binds_length hMatch
  have hTagLen : (unconsArmTags scrutTag p).reverse.length = bs.reverse.length := by
    simp [unconsArmTags_length, hBindsLen]
  have hCan : (scrutTag == .param || scrutTag == .below) = true := by
    rcases hTag with rfl | rfl <;> rfl
  refine ⟨by simp [List.length_append, hTagLen, hEnv.len_eq], ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < (unconsArmTags scrutTag p).reverse.length
    · rw [List.getElem?_append_left hlt] at hi
      exfalso
      -- `unconsArmTags` never assigns `.param`
      have hmem : SizeTag.param ∈ (unconsArmTags scrutTag p).reverse :=
        List.mem_of_getElem? hi
      rw [List.mem_reverse] at hmem
      simp only [unconsArmTags, hCan, ↓reduceIte] at hmem
      split at hmem
      · simp at hmem
      · simp at hmem
      · obtain ⟨_, hEq⟩ := List.mem_replicate.mp hmem; cases hEq
    · have hge : (unconsArmTags scrutTag p).reverse.length ≤ i := by omega
      have hgeV : bs.reverse.length ≤ i := by omega
      rw [List.getElem?_append_right hge] at hi
      rw [List.getElem?_append_right hgeV, ← hTagLen]
      exact hEnv.param_le _ hi
  · intro i hi
    by_cases hlt : i < (unconsArmTags scrutTag p).reverse.length
    · rw [List.getElem?_append_left hlt] at hi
      have hltV : i < bs.reverse.length := by omega
      rw [List.getElem?_append_left hltV]
      simp only [unconsArmTags, hCan, ↓reduceIte] at hi hlt
      split at hi
      · -- p = Some (var, var): bs = [.chr ch, .sym rest], reverse = [.sym rest, .chr ch]
        simp only [matchPat, Ctor.tag, BEq.beq, matchPatList] at hMatch
        injection hMatch with hBs
        subst hBs
        cases i with
        | zero => exact ⟨.sym rest, rfl, hRestLt⟩
        | succ j =>
          cases j with
          | zero => simp at hi
          | succ k => simp at hlt; omega
      · -- p = Some (_, var): bs = [.sym rest], reverse = [.sym rest]
        simp only [matchPat, Ctor.tag, BEq.beq, matchPatList] at hMatch
        injection hMatch with hBs
        subst hBs
        cases i with
        | zero => exact ⟨.sym rest, rfl, hRestLt⟩
        | succ j => simp at hlt
      · have hmem := List.mem_of_getElem? hi
        rw [List.mem_reverse] at hmem
        obtain ⟨_, hEq⟩ := List.mem_replicate.mp hmem
        cases hEq
    · have hge : (unconsArmTags scrutTag p).reverse.length ≤ i := by omega
      have hgeV : bs.reverse.length ≤ i := by omega
      rw [List.getElem?_append_right hge] at hi
      rw [List.getElem?_append_right hgeV, ← hTagLen]
      exact hEnv.below_lt _ hi

/-- **Soundness of structural recursion admission (`admitsRec_sound`)**:
at any recursive call site (direct `.call selfName` or through a local alias
tagged `.itself`) admitted by `admitsExpr` under an environment satisfying
`EnvSound paramVal tags vals`, the applied spine has exact length `arity` and
its `paramIdx`-th argument denotes a value strictly smaller than `paramVal` in
`termSize`. -/
theorem admitsRec_sound {selfName : String} {arity paramIdx : Nat}
    {paramVal : Term} {tags : List SizeTag} {vals : List Term}
    (hEnv : EnvSound paramVal tags vals) :
    (∀ args pending,
      admitsExpr selfName arity paramIdx tags pending (.call selfName args) = true →
      (args ++ pending).length = arity ∧
        ∃ i v, (args ++ pending)[paramIdx]? = some (.var i) ∧
          vals[i]? = some v ∧ termSize v < termSize paramVal) ∧
    (∀ i pending,
      tags[i]? = some .itself →
      admitsExpr selfName arity paramIdx tags pending (.var i) = true →
      pending.length = arity ∧
        ∃ j v, pending[paramIdx]? = some (.var j) ∧
          vals[j]? = some v ∧ termSize v < termSize paramVal) := by
  refine ⟨?_, ?_⟩
  · intro args pending hAdmit
    simp only [admitsExpr, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hAdmit
    obtain ⟨⟨hlen, hbelow⟩, _⟩ := hAdmit
    refine ⟨hlen, ?_⟩
    simp only [isBelowVar] at hbelow
    cases harg : (args ++ pending)[paramIdx]? with
    | none => simp [harg] at hbelow
    | some u =>
      cases u with
      | var i =>
        simp only [harg, beq_iff_eq] at hbelow
        obtain ⟨v, hv, hlt⟩ := hEnv.below_lt i hbelow
        exact ⟨i, v, rfl, hv, hlt⟩
      | _ => simp [harg] at hbelow
  · intro i pending hTag hAdmit
    simp only [admitsExpr, hTag, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hAdmit
    obtain ⟨hlen, hbelow⟩ := hAdmit
    refine ⟨hlen, ?_⟩
    simp only [isBelowVar] at hbelow
    cases harg : pending[paramIdx]? with
    | none => simp [harg] at hbelow
    | some u =>
      cases u with
      | var j =>
        simp only [harg, beq_iff_eq] at hbelow
        obtain ⟨v, hv, hlt⟩ := hEnv.below_lt j hbelow
        exact ⟨j, v, rfl, hv, hlt⟩
      | _ => simp [harg] at hbelow

end Flick.TypeIndex
