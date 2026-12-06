import Formal.TypeIndex.Syntax

/-!
# Strict Positivity of `kind` Declarations, `Symbol.Uncons` View, and Structural Descent

Mechanizes the static termination and positivity checks of the type-level index
fragment (`docs/formal/type-level.md`):
- Strictly positive `kind` declarations (`StrictlyPos`, `checkKindDecls`,
  `checkKindDecls_sound`), rejecting direct negative arrows (`Bad -> Truth`),
  indirect negative occurrences through non-positive parameters (`Contra Bad`),
  and nested self-recursion (`Bad (Bad a)`).
- Strict length and size decrease of `Flick.TypeLiterals.uncons`
  (`symbolUncons_length_lt`, `termSize_symbolUncons_lt`).
- Structural recursion admission (`SizeTag`, `admitsRec`, `admitsRec_sound`),
  including constructor subterm descent, the `Symbol.Uncons` view, and local
  function aliases (`SizeTag.itself`).
-/

namespace Flick.TypeIndex

/-! ## `Symbol.Uncons` View and Term Size -/

/-- **Strict length decrease of `Symbol.Uncons`**: unconsing a symbol produces a
strictly shorter tail (`Formal/TypeLiterals.lean`). -/
theorem symbolUncons_length_lt {s rest : List Char} {c : Char}
    (h : Flick.TypeLiterals.uncons s = some (c, rest)) :
    rest.length < s.length := by
  cases s with
  | nil => cases h
  | cons d t =>
    simp only [Flick.TypeLiterals.uncons, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

mutual
  /-- Well-founded structural size of closed data values, counting constructor
  spines and symbol lengths. -/
  def termSize : Term → Nat
    | .ctor _ args => 1 + termListSize args
    | .sym s => 1 + s.length
    | _ => 1

  def termListSize : List Term → Nat
    | [] => 0
    | t :: ts => termSize t + termListSize ts
end

theorem termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize] <;> omega

theorem termSize_le_list {t : Term} {ts : List Term} (h : t ∈ ts) :
    termSize t ≤ termListSize ts := by
  induction ts with
  | nil => cases h
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [termListSize]
    · have hle := ih hmem
      simp [termListSize]
      omega

/-- Every field of a rigid constructor term is strictly smaller in `termSize`. -/
theorem termSize_mem_lt {t : Term} {args : List Term} (c : Ctor) (h : t ∈ args) :
    termSize t < termSize (.ctor c args) := by
  have hle := termSize_le_list h
  simp [termSize]
  omega

/-- Unconsing a symbol strictly decreases `termSize`. -/
theorem termSize_symbolUncons_lt {s rest : List Char} {c : Char}
    (h : Flick.TypeLiterals.uncons s = some (c, rest)) :
    termSize (.sym rest) < termSize (.sym s) := by
  have hlt := symbolUncons_length_lt h
  simp [termSize]
  omega

/-! ## Strict Positivity of `kind` Declarations -/

/-- A declared index `kind` with parameter names and constructor field kinds. -/
structure KindDecl where
  name : String
  params : List String
  ctors : List (String × List IndexKind)
  deriving DecidableEq, Repr

/-- Boolean test for whether `pred` holds on `k` or any component kind inside `k`. -/
def mentionsKind (pred : IndexKind → Bool) : IndexKind → Bool
  | .type => pred .type
  | .nat => pred .nat
  | .int => pred .int
  | .char => pred .char
  | .symbol => pred .symbol
  | .constraint => pred .constraint
  | .truth => pred .truth
  | .named n => pred (.named n)
  | .kvar v => pred (.kvar v)
  | .row a => pred (.row a) || mentionsKind pred a
  | .list a => pred (.list a) || mentionsKind pred a
  | .option a => pred (.option a) || mentionsKind pred a
  | .tuple a b => pred (.tuple a b) || mentionsKind pred a || mentionsKind pred b
  | .app a b => pred (.app a b) || mentionsKind pred a || mentionsKind pred b
  | .arrow a b => pred (.arrow a b) || mentionsKind pred a || mentionsKind pred b
  | .fun a b => pred (.fun a b) || mentionsKind pred a || mentionsKind pred b

/-- Propositional counterpart of `mentionsKind`. -/
inductive MentionsKind (P : IndexKind → Prop) : IndexKind → Prop where
  | here {k} : P k → MentionsKind P k
  | row {a} : MentionsKind P a → MentionsKind P (.row a)
  | list {a} : MentionsKind P a → MentionsKind P (.list a)
  | option {a} : MentionsKind P a → MentionsKind P (.option a)
  | tupleL {a b} : MentionsKind P a → MentionsKind P (.tuple a b)
  | tupleR {a b} : MentionsKind P b → MentionsKind P (.tuple a b)
  | appL {a b} : MentionsKind P a → MentionsKind P (.app a b)
  | appR {a b} : MentionsKind P b → MentionsKind P (.app a b)
  | arrowL {a b} : MentionsKind P a → MentionsKind P (.arrow a b)
  | arrowR {a b} : MentionsKind P b → MentionsKind P (.arrow a b)
  | funL {a b} : MentionsKind P a → MentionsKind P (.fun a b)
  | funR {a b} : MentionsKind P b → MentionsKind P (.fun a b)

theorem mentionsKind_iff (pred : IndexKind → Bool) (k : IndexKind) :
    mentionsKind pred k = true ↔ MentionsKind (fun x => pred x = true) k := by
  induction k with
  | type | nat | int | char | symbol | constraint | truth | named _ | kvar _ =>
    simp only [mentionsKind]
    exact ⟨fun hp => .here hp, fun h => by cases h; assumption⟩
  | row a iha =>
    simp only [mentionsKind, Bool.or_eq_true, iha]
    exact ⟨fun h => h.elim (fun hp => .here hp) .row,
      fun h => by cases h with | here hp => exact .inl hp | row hm => exact .inr hm⟩
  | list a iha =>
    simp only [mentionsKind, Bool.or_eq_true, iha]
    exact ⟨fun h => h.elim (fun hp => .here hp) .list,
      fun h => by cases h with | here hp => exact .inl hp | list hm => exact .inr hm⟩
  | option a iha =>
    simp only [mentionsKind, Bool.or_eq_true, iha]
    exact ⟨fun h => h.elim (fun hp => .here hp) .option,
      fun h => by cases h with | here hp => exact .inl hp | option hm => exact .inr hm⟩
  | tuple a b iha ihb =>
    simp only [mentionsKind, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro ((hp | ha) | hb)
      · exact .here hp
      · exact .tupleL ha
      · exact .tupleR hb
    · intro h
      cases h with
      | here hp => exact .inl (.inl hp)
      | tupleL ha => exact .inl (.inr ha)
      | tupleR hb => exact .inr hb
  | app a b iha ihb =>
    simp only [mentionsKind, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro ((hp | ha) | hb)
      · exact .here hp
      · exact .appL ha
      · exact .appR hb
    · intro h
      cases h with
      | here hp => exact .inl (.inl hp)
      | appL ha => exact .inl (.inr ha)
      | appR hb => exact .inr hb
  | arrow a b iha ihb =>
    simp only [mentionsKind, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro ((hp | ha) | hb)
      · exact .here hp
      · exact .arrowL ha
      · exact .arrowR hb
    · intro h
      cases h with
      | here hp => exact .inl (.inl hp)
      | arrowL ha => exact .inl (.inr ha)
      | arrowR hb => exact .inr hb
  | «fun» a b iha ihb =>
    simp only [mentionsKind, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro ((hp | ha) | hb)
      · exact .here hp
      · exact .funL ha
      · exact .funR hb
    · intro h
      cases h with
      | here hp => exact .inl (.inl hp)
      | funL ha => exact .inl (.inr ha)
      | funR hb => exact .inr hb

mutual
  /-- Checks that every occurrence matching `pred` in `k` is strictly positive
  with respect to `posOf` (`posOf cname idx` indicates whether parameter `idx`
  of container kind `cname` is strictly positive). -/
  def strictlyPos (posOf : String → Nat → Bool) (pred : IndexKind → Bool) : IndexKind → Bool
    | .type | .nat | .int | .char | .symbol | .constraint | .truth
    | .named _ | .kvar _ => true
    | .row a | .list a | .option a => strictlyPos posOf pred a
    | .tuple a b => strictlyPos posOf pred a && strictlyPos posOf pred b
    | .arrow dom cod | .fun dom cod =>
      !mentionsKind pred dom && strictlyPos posOf pred cod
    | .app f arg =>
      !mentionsKind pred (.app f arg) ||
        match strictlyPosApp posOf pred f with
        | some (none, _) => !mentionsKind pred arg
        | some (some cname, idx) =>
          !mentionsKind pred arg || (posOf cname idx && strictlyPos posOf pred arg)
        | none => false

  /-- Checks an application spine head, returning `some (none, arity)` when the
  spine head itself matches `pred` (so no argument may mention `pred`), or
  `some (some cname, idx)` when the spine head is container `cname` at argument
  index `idx`. -/
  def strictlyPosApp (posOf : String → Nat → Bool) (pred : IndexKind → Bool) :
      IndexKind → Option (Option String × Nat)
    | .named cname =>
      if pred (.named cname) then some (none, 0)
      else some (some cname, 0)
    | .app g prevArg =>
      match strictlyPosApp posOf pred g with
      | some (none, idx) =>
        if !mentionsKind pred prevArg then some (none, idx + 1) else none
      | some (some cname, idx) =>
        let okPrev := !mentionsKind pred prevArg || (posOf cname idx && strictlyPos posOf pred prevArg)
        if okPrev then some (some cname, idx + 1) else none
      | none => none
    | _ => none
end

mutual
  /-- Declarative strict positivity relation for `P` under container parameter
  positivity `posOf`. -/
  inductive StrictlyPos (posOf : String → Nat → Bool) (P : IndexKind → Prop) :
      IndexKind → Prop where
    | baseType : StrictlyPos posOf P .type
    | baseNat : StrictlyPos posOf P .nat
    | baseInt : StrictlyPos posOf P .int
    | baseChar : StrictlyPos posOf P .char
    | baseSymbol : StrictlyPos posOf P .symbol
    | baseConstraint : StrictlyPos posOf P .constraint
    | baseTruth : StrictlyPos posOf P .truth
    | named (n : String) : StrictlyPos posOf P (.named n)
    | kvar (v : String) : StrictlyPos posOf P (.kvar v)
    | row {a} : StrictlyPos posOf P a → StrictlyPos posOf P (.row a)
    | list {a} : StrictlyPos posOf P a → StrictlyPos posOf P (.list a)
    | option {a} : StrictlyPos posOf P a → StrictlyPos posOf P (.option a)
    | tuple {a b} :
        StrictlyPos posOf P a → StrictlyPos posOf P b → StrictlyPos posOf P (.tuple a b)
    | arrow {dom cod} :
        ¬ MentionsKind P dom → StrictlyPos posOf P cod → StrictlyPos posOf P (.arrow dom cod)
    | «fun» {dom cod} :
        ¬ MentionsKind P dom → StrictlyPos posOf P cod → StrictlyPos posOf P (.fun dom cod)
    | appUnmentioned {f arg} :
        ¬ MentionsKind P (.app f arg) → StrictlyPos posOf P (.app f arg)
    | appSelf {f arg idx} :
        StrictlyPosApp posOf P f none idx →
        ¬ MentionsKind P arg →
        StrictlyPos posOf P (.app f arg)
    | appContainerUnm {f arg cname idx} :
        StrictlyPosApp posOf P f (some cname) idx →
        ¬ MentionsKind P arg →
        StrictlyPos posOf P (.app f arg)
    | appContainerPos {f arg cname idx} :
        StrictlyPosApp posOf P f (some cname) idx →
        posOf cname idx = true →
        StrictlyPos posOf P arg →
        StrictlyPos posOf P (.app f arg)

  inductive StrictlyPosApp (posOf : String → Nat → Bool) (P : IndexKind → Prop) :
      IndexKind → Option String → Nat → Prop where
    | headSelf {cname} :
        P (.named cname) → StrictlyPosApp posOf P (.named cname) none 0
    | headContainer {cname} :
        ¬ P (.named cname) → StrictlyPosApp posOf P (.named cname) (some cname) 0
    | stepSelf {g prevArg idx} :
        StrictlyPosApp posOf P g none idx →
        ¬ MentionsKind P prevArg →
        StrictlyPosApp posOf P (.app g prevArg) none (idx + 1)
    | stepContainerUnm {g prevArg cname idx} :
        StrictlyPosApp posOf P g (some cname) idx →
        ¬ MentionsKind P prevArg →
        StrictlyPosApp posOf P (.app g prevArg) (some cname) (idx + 1)
    | stepContainerPos {g prevArg cname idx} :
        StrictlyPosApp posOf P g (some cname) idx →
        posOf cname idx = true →
        StrictlyPos posOf P prevArg →
        StrictlyPosApp posOf P (.app g prevArg) (some cname) (idx + 1)
end

theorem not_mentions_of_false {pred : IndexKind → Bool} {k : IndexKind}
    (h : (!mentionsKind pred k) = true) :
    ¬ MentionsKind (fun x => pred x = true) k := by
  intro hm
  have ht : mentionsKind pred k = true := (mentionsKind_iff pred k).mpr hm
  rw [ht] at h
  cases h

mutual
  theorem strictlyPos_sound (posOf : String → Nat → Bool) (pred : IndexKind → Bool)
      (k : IndexKind) (h : strictlyPos posOf pred k = true) :
      StrictlyPos posOf (fun x => pred x = true) k := by
    cases k with
    | type => exact .baseType
    | nat => exact .baseNat
    | int => exact .baseInt
    | char => exact .baseChar
    | symbol => exact .baseSymbol
    | constraint => exact .baseConstraint
    | truth => exact .baseTruth
    | named n => exact .named n
    | kvar v => exact .kvar v
    | row a => exact .row (strictlyPos_sound posOf pred a h)
    | list a => exact .list (strictlyPos_sound posOf pred a h)
    | option a => exact .option (strictlyPos_sound posOf pred a h)
    | tuple a b =>
      simp only [strictlyPos, Bool.and_eq_true] at h
      exact .tuple (strictlyPos_sound posOf pred a h.1) (strictlyPos_sound posOf pred b h.2)
    | arrow dom cod =>
      simp only [strictlyPos, Bool.and_eq_true] at h
      exact .arrow (not_mentions_of_false h.1) (strictlyPos_sound posOf pred cod h.2)
    | «fun» dom cod =>
      simp only [strictlyPos, Bool.and_eq_true] at h
      exact .fun (not_mentions_of_false h.1) (strictlyPos_sound posOf pred cod h.2)
    | app f arg =>
      simp only [strictlyPos, Bool.or_eq_true] at h
      rcases h with hunm | hsp
      · exact .appUnmentioned (not_mentions_of_false hunm)
      · cases hhd : strictlyPosApp posOf pred f with
        | none => simp [hhd] at hsp
        | some pair =>
          obtain ⟨optC, idx⟩ := pair
          cases optC with
          | none =>
            simp only [hhd] at hsp
            exact .appSelf (strictlyPosApp_sound posOf pred f none idx hhd)
              (not_mentions_of_false hsp)
          | some cname =>
            simp only [hhd, Bool.or_eq_true, Bool.and_eq_true] at hsp
            rcases hsp with hna | ⟨hflag, harg⟩
            · exact .appContainerUnm (strictlyPosApp_sound posOf pred f (some cname) idx hhd)
                (not_mentions_of_false hna)
            · exact .appContainerPos (strictlyPosApp_sound posOf pred f (some cname) idx hhd)
                hflag (strictlyPos_sound posOf pred arg harg)
  termination_by structural k

  theorem strictlyPosApp_sound (posOf : String → Nat → Bool) (pred : IndexKind → Bool)
      (k : IndexKind) (optC : Option String) (idx : Nat)
      (h : strictlyPosApp posOf pred k = some (optC, idx)) :
      StrictlyPosApp posOf (fun x => pred x = true) k optC idx := by
    cases k with
    | named cname =>
      simp only [strictlyPosApp] at h
      by_cases hp : pred (.named cname) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .headSelf hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .headContainer hp
    | app g prevArg =>
      simp only [strictlyPosApp] at h
      cases hg : strictlyPosApp posOf pred g with
      | none => simp [hg] at h
      | some pair =>
        obtain ⟨optG, idxG⟩ := pair
        cases optG with
        | none =>
          simp only [hg] at h
          split at h
          · rename_i hna
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .stepSelf (strictlyPosApp_sound posOf pred g none idxG hg)
              (not_mentions_of_false hna)
          · cases h
        | some cname =>
          simp only [hg] at h
          split at h
          · rename_i hok
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
            rcases hok with hna | ⟨hflag, hprev⟩
            · exact .stepContainerUnm (strictlyPosApp_sound posOf pred g (some cname) idxG hg)
                (not_mentions_of_false hna)
            · exact .stepContainerPos (strictlyPosApp_sound posOf pred g (some cname) idxG hg)
                hflag (strictlyPos_sound posOf pred prevArg hprev)
          · cases h
    | _ => simp [strictlyPosApp] at h
  termination_by structural k
end

theorem StrictlyPos.arrow_dom_free {posOf P dom cod}
    (h : StrictlyPos posOf P (.arrow dom cod)) : ¬ MentionsKind P dom := by
  cases h with
  | arrow hfree _ => exact hfree

theorem StrictlyPos.fun_dom_free {posOf P dom cod}
    (h : StrictlyPos posOf P (.fun dom cod)) : ¬ MentionsKind P dom := by
  cases h with
  | «fun» hfree _ => exact hfree

theorem StrictlyPos.nonpos_param_free {posOf P cname arg}
    (h : StrictlyPos posOf P (.app (.named cname) arg))
    (hnotSelf : ¬ P (.named cname))
    (hnonpos : posOf cname 0 = false) :
    ¬ MentionsKind P arg := by
  cases h with
  | appUnmentioned hunm =>
    exact fun hm => hunm (.appR hm)
  | appSelf hhd _ =>
    cases hhd with
    | headSelf hp => exact absurd hp hnotSelf
  | appContainerUnm _ hna => exact hna
  | appContainerPos hhd hpos _ =>
    cases hhd with
    | headContainer _ => rw [hnonpos] at hpos; cases hpos

theorem StrictlyPos.nested_self_free {posOf P cname arg}
    (h : StrictlyPos posOf P (.app (.named cname) arg))
    (hself : P (.named cname)) :
    ¬ MentionsKind P arg := by
  cases h with
  | appUnmentioned hunm =>
    exact fun hm => hunm (.appR hm)
  | appSelf _ hna => exact hna
  | appContainerUnm hhd _ =>
    cases hhd with
    | headContainer hnp => exact absurd hself hnp
  | appContainerPos hhd _ _ =>
    cases hhd with
    | headContainer hnp => exact absurd hself hnp

end Flick.TypeIndex
