import Formal.Bytecode.Opt.SeqNext

/-!
# Fused `Option` / `Result` Combinator Chain Definitions (`#2115`, `#2119`)

Models the four core local rewrites of `opt_adt_fuse` at `pc = 0..3` when
`rest` (`pc ≥ 4`) never jumps into `1..3`:

1. `someFold`: constructing a 1-field tagged aggregate (`Some`/`Ok`/`Err v0`)
   and immediately unpacking it via `.projectOwned dst opt 0` rewrites to
   `.literal dst v0 :: .jump 4`.
2. `projDropFold`: constructing a 1-field tagged aggregate (`Result.map` `Err`
   or `Ok` arm), projecting field 0 (`dst ≠ opt`), and immediately dropping `opt`
   rewrites to `.literal dst v0 :: .jump 4`.
3. `noneFold`: constructing a 0-field tagged aggregate (`None`), dropping it,
   and loading a default `defVal` rewrites to `.literal dst defVal :: .jump 4`.
4. `boolFold`: materializing a constant `Bool` (`Option.is_some` /
   `Option.is_none`) into `.branch b0 2 3` over `[.jump thenPc, .jump elsePc]`
   rewrites directly to `.jump (if flag then thenPc else elsePc)`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Recognized `Option` / `Result` combinator chain fusion site at `pc = 0..3`. -/
inductive AdtFuseCand where
  | someFold (a0 : Nat) (v0 : LitVal) (opt tag dst : Nat) (rest : List BInstr)
  | projDropFold (a0 : Nat) (v0 : LitVal) (opt tag dst : Nat) (rest : List BInstr)
  | noneFold (opt tag dst : Nat) (defVal : LitVal) (rest : List BInstr)
  | boolFold (b0 : Nat) (flag : Bool) (thenPc elsePc : Nat) (rest : List BInstr)

def AdtFuseCand.rest : AdtFuseCand → List BInstr
  | .someFold _ _ _ _ _ r => r
  | .projDropFold _ _ _ _ _ r => r
  | .noneFold _ _ _ _ r => r
  | .boolFold _ _ _ _ r => r

/-- Checks that `pc` is not an interior PC `1..3` of an `AdtFuse` site. -/
def avoidsAdtMid (pc : Nat) : Bool :=
  pc != 1 && pc != 2 && pc != 3

/-- Recognizes an `AdtFuse` candidate at `pc = 0..3` of `bf` when no jump in
`rest` (`pc ≥ 4`) enters interior PCs `1..3`. -/
def adtFuseCandidate (bf : BFunction) : Option AdtFuseCand :=
  match bf.code with
  | .literal a0 v0
      :: .construct opt tag [a0_u] [] .aggregate none
      :: .projectOwned dst opt_u 0
      :: .jump 4
      :: rest =>
      if a0 == a0_u && opt == opt_u
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        some (.someFold a0 v0 opt tag dst rest)
      else none
  | .literal a0 v0
      :: .construct opt tag [a0_u] [] .aggregate none
      :: .project dst opt_u 0
      :: .drop opt_u2
      :: rest =>
      if a0 == a0_u && opt == opt_u && opt == opt_u2 && dst != opt
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        some (.projDropFold a0 v0 opt tag dst rest)
      else none
  | .construct opt tag [] [] .aggregate none
      :: .drop opt_u
      :: .literal dst defVal
      :: .jump 4
      :: rest =>
      if opt == opt_u
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        some (.noneFold opt tag dst defVal rest)
      else none
  | .literal b0 (.bool flag)
      :: .branch b0_u 2 3
      :: .jump thenPc
      :: .jump elsePc
      :: rest =>
      if b0 == b0_u && avoidsAdtMid thenPc && avoidsAdtMid elsePc
          && codeAvoidsPc rest 1 && codeAvoidsPc rest 2 && codeAvoidsPc rest 3 then
        some (.boolFold b0 flag thenPc elsePc rest)
      else none
  | _ => none

/-- Rewrites `bf` when `adtFuseCandidate bf` matches, replacing `pc = 0..3`
with the fused direct sequence while keeping every index at `pc ≥ 4` unchanged. -/
def optimizeAdtFuseFn (bf : BFunction) : BFunction :=
  match adtFuseCandidate bf with
  | some (.someFold _ v0 _ _ dst rest) =>
      { bf with code := [.literal dst v0, .jump 4, .jump 4, .jump 4] ++ rest }
  | some (.projDropFold _ v0 _ _ dst rest) =>
      { bf with code := [.literal dst v0, .jump 4, .jump 4, .jump 4] ++ rest }
  | some (.noneFold _ _ dst defVal rest) =>
      { bf with code := [.literal dst defVal, .jump 4, .jump 4, .jump 4] ++ rest }
  | some (.boolFold _ flag thenPc elsePc rest) =>
      let chosen := if flag then thenPc else elsePc
      { bf with code := [.jump chosen, .jump 4, .jump 4, .jump 4] ++ rest }
  | none => bf

def canOptimizeAdtFuse (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.all (fun p => (bp.getFunction p.1).isNone)

/-- Fuses eligible `Option` combinator chains across `bp` (`#2115`). -/
def optimizeAdtFuse (bp : BProgram) : BProgram :=
  if canOptimizeAdtFuse bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeAdtFuseFn bf) }
  else bp

theorem optimizeAdtFuse_shell (bp : BProgram) :
    (optimizeAdtFuse bp).shell = bp.shell := by
  unfold optimizeAdtFuse
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeAdtFuseFn
    cases adtFuseCandidate bf with
    | none => rfl
    | some cand => cases cand <;> rfl
  · rfl

theorem optimizeAdtFuse_globals (bp : BProgram) :
    (optimizeAdtFuse bp).globals = bp.globals := by
  unfold optimizeAdtFuse; split <;> rfl

theorem optimizeAdtFuse_dictPool (bp : BProgram) :
    (optimizeAdtFuse bp).dictPool = bp.dictPool := by
  unfold optimizeAdtFuse; split <;> rfl

theorem optimizeAdtFuse_directFunctions (bp : BProgram) :
    (optimizeAdtFuse bp).directFunctions = bp.directFunctions := by
  unfold optimizeAdtFuse; split <;> rfl

theorem getFunction_optimizeAdtFuse {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) (code : CodeId) :
    (optimizeAdtFuse bp).getFunction code =
      (bp.getFunction code).map optimizeAdtFuseFn := by
  simp only [optimizeAdtFuse, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeAdtFuse (bp : BProgram) (c : CodeId) :
    (optimizeAdtFuse bp).getDirectFunction c = bp.getDirectFunction c := by
  unfold BProgram.getDirectFunction
  rw [optimizeAdtFuse_directFunctions]

theorem directInstrAt_none_of_getFunction_af {bp : BProgram}
    (hcan : canOptimizeAdtFuse bp = true) {code : CodeId} {bf : BFunction}
    (hfn : bp.getFunction code = some bf) (pc : Nat) :
    bp.directInstrAt code pc = none := by
  unfold canOptimizeAdtFuse at hcan
  have hdisj := (Bool.and_eq_true _ _ |>.mp hcan).2
  unfold BProgram.directInstrAt BProgram.getDirectFunction
  generalize bp.directFunctions = dfs at hdisj ⊢
  induction dfs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hdisj
      dsimp only [List.find?]
      cases hhd : hd.1 == code
      · exact ih hdisj.2
      · have heq : hd.1 = code := beq_iff_eq.mp hhd
        have hnone := hdisj.1
        rw [heq, hfn] at hnone
        nomatch hnone

def AdtFuseSpec (bf : BFunction) : AdtFuseCand → Prop
  | .someFold a0 v0 opt tag dst rest =>
      bf.code = .literal a0 v0
        :: .construct opt tag [a0] [] .aggregate none
        :: .projectOwned dst opt 0
        :: .jump 4
        :: rest
  | .projDropFold a0 v0 opt tag dst rest =>
      bf.code = .literal a0 v0
        :: .construct opt tag [a0] [] .aggregate none
        :: .project dst opt 0
        :: .drop opt
        :: rest ∧
      dst ≠ opt
  | .noneFold opt tag dst defVal rest =>
      bf.code = .construct opt tag [] [] .aggregate none
        :: .drop opt
        :: .literal dst defVal
        :: .jump 4
        :: rest
  | .boolFold b0 flag thenPc elsePc rest =>
      bf.code = .literal b0 (.bool flag)
        :: .branch b0 2 3
        :: .jump thenPc
        :: .jump elsePc
        :: rest ∧
      avoidsAdtMid thenPc = true ∧ avoidsAdtMid elsePc = true

theorem adtFuseCandidate_spec {bf : BFunction} {cand : AdtFuseCand}
    (hc : adtFuseCandidate bf = some cand) :
    AdtFuseSpec bf cand ∧
    codeAvoidsPc cand.rest 1 = true ∧
    codeAvoidsPc cand.rest 2 = true ∧
    codeAvoidsPc cand.rest 3 = true := by
  unfold adtFuseCandidate at hc
  split at hc
  · split at hc
    · rename_i a0 v0 opt tag a0u dst optu rest heq hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, ha1⟩, ha2⟩, ha3⟩
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨heq, ha1, ha2, ha3⟩
    · nomatch hc
  · split at hc
    · rename_i a0 v0 opt tag a0u dst optu optu2 rest heq hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩, ha1⟩, ha2⟩, ha3⟩
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨⟨heq, hne⟩, ha1, ha2, ha3⟩
    · nomatch hc
  · split at hc
    · rename_i opt tag optu dst defVal rest heq hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, ha1⟩, ha2⟩, ha3⟩
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨heq, ha1, ha2, ha3⟩
    · nomatch hc
  · split at hc
    · rename_i b0 flag b0u thenPc elsePc rest heq hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨rfl, ht⟩, he⟩, ha1⟩, ha2⟩, ha3⟩
      simp only [Option.some.injEq] at hc; subst hc
      exact ⟨⟨heq, ht, he⟩, ha1, ha2, ha3⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..3` of an `AdtFuse` site in `bp`. -/
def IsAdtFuseMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (1 ≤ pc ∧ pc ≤ 3) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ adtFuseCandidate bf = some cand

theorem not_adtFuseMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsAdtFuseMidPc bp c 0 := by
  rintro ⟨⟨h, _⟩, _⟩; omega

theorem not_adtFuseMid_of_avoids {bp : BProgram} {c : CodeId} {pc : Nat}
    (hav : avoidsAdtMid pc = true) : ¬ IsAdtFuseMidPc bp c pc := by
  rintro ⟨⟨h1, h3⟩, _⟩
  unfold avoidsAdtMid at hav
  simp only [Bool.and_eq_true, bne_iff_ne] at hav
  omega

end Flick.Bytecode
