import Formal.Bytecode.Opt.SafePcs

/-!
# Closed Dictionary Pooling Transformation & Structural Lemmas (#981, Commit 1)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- True when `instr` is not already a `#981` post-base instruction. -/
def isBaseOrFusedNonPool : BInstr → Bool
  | .loadPool .. | .closureSpec .. | .move .. | .jump ..
  | .guardInlined .. | .unpackOwned .. | .performScalar ..
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

/-- True when `instr` never jumps to target `badPc`. -/
def instrAvoidsPc (badPc : Nat) : BInstr → Bool
  | .branch _ t e | .compareBranch _ _ _ t e | .matchBranch _ _ t e
  | .listGetBranch _ _ _ t e | .stringCharCodeAtBranch _ _ _ t e =>
      t != badPc && e != badPc
  | .compareOrdBranch _ _ l e g | .seqNextBranch _ _ l e g
  | .hamtGetBranch _ _ _ l e g =>
      l != badPc && e != badPc && g != badPc
  | .switchTag _ arms defPc =>
      defPc != badPc && arms.all (fun a => a.2.2.2 != badPc)
  | .loadPool _ _ h | .unpackOwned _ _ _ h | .tryCall _ _ _ _ _ _ _ _ h
  | .callDirect _ _ _ _ h | .tailCallDirect _ _ _ _ h => h != badPc
  | .closureSpec _ _ _ _ _ _ _ h => h == 0 || h != badPc
  | .jump t => t != badPc
  | .guardInlined _ m => m != badPc
  | _ => true

/-- True when no instruction in `code` jumps to `badPc`. -/
def codeAvoidsPc (code : List BInstr) (badPc : Nat) : Bool :=
  code.all (instrAvoidsPc badPc)

/-- Extracts `(tmp, v, dst, lbl, isG, rest)` when `bf` begins with a closed
`[.literal tmp v, .dictionary dst [(lbl, tmp, isG)]]` pair and avoids jumping
to interior `pc = 1`. -/
def poolCandidate (bf : BFunction) : Option (Nat × LitVal × Nat × Nat × Bool × List BInstr) :=
  match bf.code with
  | .literal tmp v :: .dictionary dst [(lbl, slot, isG)] :: rest =>
      if tmp == slot && codeAvoidsPc bf.code 1 then
        some (tmp, v, dst, lbl, isG, rest)
      else none
  | _ => none

/-- Rewrites a single function when `poolCandidate bf` succeeds. -/
def poolFunction (pool : List BPoolEntry) (bf : BFunction) :
    BFunction × List BPoolEntry × Bool :=
  match poolCandidate bf with
  | some (tmp, v, dst, lbl, isG, rest) =>
      let poolId := pool.length
      let entry : BPoolEntry := ⟨.dictionary [(lbl, isG, .imm v)], []⟩
      let code' := .loadPool dst poolId 2 :: .dictionary dst [(lbl, tmp, isG)] :: rest
      ({ bf with code := code' }, pool ++ [entry], true)
  | none => (bf, pool, false)

/-- Eligible pre-pooling image: unique function IDs, empty pool, and no prior `.loadPool`. -/
def canPoolClosedDicts (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.dictPool.isEmpty &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isBaseOrFusedNonPool)

/-- Folds `poolFunction` across a function table, accumulating `dictPool`. -/
def poolClosedDictsGo :
    List (CodeId × BFunction) → List BPoolEntry → List (CodeId × BFunction) × List BPoolEntry
  | [], pool => ([], pool)
  | (c, bf) :: rest, pool =>
      let (bf', pool', _) := poolFunction pool bf
      let (rest', poolFinal) := poolClosedDictsGo rest pool'
      ((c, bf') :: rest', poolFinal)

/-- Optimize closed dictionary constructions across functions in `bp`. -/
def poolClosedDicts (bp : BProgram) : BProgram :=
  if canPoolClosedDicts bp then
    let (fns', pool') := poolClosedDictsGo bp.functions bp.dictPool
    { bp with functions := fns', dictPool := pool' }
  else bp

theorem takeLocal_setLocal_self (f : Frame) (l : Local) (v : Val) :
    (f.setLocal l v).takeLocal l = some (v, f) := by
  cases f; simp [Frame.setLocal, Frame.takeLocal, Frame.takeLocal.removeFirst]

theorem evalPoolNode_singleton_imm (pool extra : List BPoolEntry) (h : Heap)
    (lbl : Nat) (isG : Bool) (v : LitVal) :
    let entry : BPoolEntry := ⟨.dictionary [(lbl, isG, .imm v)], []⟩
    let full := pool ++ [entry] ++ extra
    evalPoolNode (full.length + 1) full h pool.length =
      some (h.alloc (.dict [(lbl, isG, litVal v)])) := by
  intro entry full
  unfold evalPoolNode
  have hget : full[pool.length]? = some entry := by
    simp [full, List.append_assoc]
  rw [hget]
  simp [entry, evalPoolNode.evalDict]

theorem poolCandidate_spec {bf : BFunction}
    {tmp : Nat} {v : LitVal} {dst lbl : Nat} {isG : Bool} {rest : List BInstr}
    (hc : poolCandidate bf = some (tmp, v, dst, lbl, isG, rest)) :
    bf.code = .literal tmp v :: .dictionary dst [(lbl, tmp, isG)] :: rest ∧
    codeAvoidsPc bf.code 1 = true := by
  unfold poolCandidate at hc
  split at hc
  · rename_i t₀ v₀ d₀ l₀ s₀ g₀ r₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hav⟩ := hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
      exact ⟨heq, hav⟩
    · nomatch hc
  · nomatch hc

theorem poolGo_shell (fns : List (CodeId × BFunction)) (pool : List BPoolEntry) :
    (poolClosedDictsGo fns pool).1.map
        (fun (c, f) => (c, { params := List.range f.params, body := default : Function })) =
      fns.map (fun (c, f) => (c, { params := List.range f.params, body := default : Function })) := by
  induction fns generalizing pool with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨_, bf⟩ := hd
      have hparams : (poolFunction pool bf).1.params = bf.params := by
        unfold poolFunction; split <;> rfl
      simp only [poolClosedDictsGo, List.map_cons, hparams, ih]

theorem poolClosedDicts_shell (bp : BProgram) :
    (poolClosedDicts bp).shell = bp.shell := by
  unfold poolClosedDicts
  split
  · simp [BProgram.shell, poolGo_shell]
  · rfl

/-- Specification of each function in `(poolClosedDictsGo fns pool)`. -/
theorem poolGo_spec (fns : List (CodeId × BFunction)) (pool : List BPoolEntry) :
    (∃ suffix, (poolClosedDictsGo fns pool).2 = pool ++ suffix) ∧
    ((fns.map Prod.fst).Nodup →
      ∀ c,
        match (fns.find? fun p => p.1 == c).map Prod.snd,
              ((poolClosedDictsGo fns pool).1.find? fun p => p.1 == c).map Prod.snd with
        | none, none => True
        | some bf, some bf' =>
            (bf = bf' ∧ poolCandidate bf = none) ∨
            ∃ tmp v dst lbl isG rest pre ext,
              poolCandidate bf = some (tmp, v, dst, lbl, isG, rest) ∧
              bf' = { bf with code := .loadPool dst pre.length 2 :: .dictionary dst [(lbl, tmp, isG)] :: rest } ∧
              (poolClosedDictsGo fns pool).2 = pre ++ [⟨.dictionary [(lbl, isG, .imm v)], []⟩] ++ ext
        | _, _ => False) := by
  induction fns generalizing pool with
  | nil =>
      exact ⟨⟨[], by simp [poolClosedDictsGo]⟩, fun _ _ => by simp [poolClosedDictsGo]⟩
  | cons hd tl ih =>
      obtain ⟨c₀, bf₀⟩ := hd
      obtain ⟨⟨sufTl, hpoolTl⟩, hspecTl⟩ := ih (poolFunction pool bf₀).2.1
      have hstepPool : ∃ s₀, (poolFunction pool bf₀).2.1 = pool ++ s₀ := by
        unfold poolFunction
        split
        · exact ⟨[_], rfl⟩
        · exact ⟨[], (List.append_nil pool).symm⟩
      obtain ⟨s₀, hs₀⟩ := hstepPool
      refine ⟨⟨s₀ ++ sufTl, ?_⟩, ?_⟩
      · simp only [poolClosedDictsGo]
        rw [hpoolTl, hs₀, List.append_assoc]
      · intro hnd c
        rw [List.map_cons, List.nodup_cons] at hnd
        by_cases hc : c₀ = c
        · subst hc
          simp only [poolClosedDictsGo, List.find?_cons, beq_self_eq_true, Option.map_some]
          unfold poolFunction
          cases hcand : poolCandidate bf₀ with
          | none => left; exact ⟨rfl, rfl⟩
          | some tup =>
              rcases tup with ⟨tmp, v, dst, lbl, isG, rest⟩
              right
              refine ⟨tmp, v, dst, lbl, isG, rest, pool, sufTl, rfl, rfl, ?_⟩
              unfold poolFunction at hpoolTl
              rw [hcand] at hpoolTl
              exact hpoolTl
        · have hb : (c₀ == c) = false := by simp [hc]
          simp only [poolClosedDictsGo, List.find?_cons, hb]
          exact hspecTl hnd.2 c

/-- True if `(code, pc)` is the interior `pc = 1` of a pooled function in `bp`. -/
def IsPooledMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  pc = 1 ∧ ∃ bf cand, bp.getFunction code = some bf ∧ poolCandidate bf = some cand

theorem not_pooledMid_zero (bp : BProgram) (c : CodeId) : ¬ IsPooledMidPc bp c 0 := by
  rintro ⟨h, _⟩; cases h

theorem instrAvoidsPc_jumpTargets {badPc : Nat} {i : BInstr}
    (h : instrAvoidsPc badPc i = true) :
    ∀ t ∈ i.jumpTargets, t ≠ badPc := by
  cases i with
  | switchTag _ arms defPc =>
      intro t ht
      simp only [instrAvoidsPc, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
      simp only [BInstr.jumpTargets, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨a, ha, rfl⟩
      · exact h.1
      · exact h.2 a ha
  | _ =>
      simp [instrAvoidsPc, BInstr.jumpTargets] at h ⊢ <;> omega

theorem codeAvoidsPc_getElem {code : List BInstr} {badPc pc : Nat} {i : BInstr}
    (havoid : codeAvoidsPc code badPc = true) (hget : code[pc]? = some i) :
    ∀ t ∈ i.jumpTargets, t ≠ badPc := by
  have hmem : i ∈ code := List.mem_of_getElem? hget
  have hall : instrAvoidsPc badPc i = true := (List.all_eq_true.mp havoid) i hmem
  exact instrAvoidsPc_jumpTargets hall

theorem stepInstr_nonPool_eq {bp bp' : BProgram} (hshell : bp'.shell = bp.shell)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hnp : isBaseOrFusedNonPool i = true) :
    stepInstr bp' s f rest i = stepInstr bp s f rest i := by
  cases i <;>
    first
    | rfl
    | (simp only [stepInstr, stepFused, stepOpt, hshell]; done)
    | nomatch hnp

theorem no_loadPool_in_bp {bp : BProgram} (hcan : canPoolClosedDicts bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isBaseOrFusedNonPool i = true := by
  unfold canPoolClosedDicts at hcan
  simp only [Bool.and_eq_true] at hcan
  obtain ⟨⟨_, _⟩, hallFns⟩ := hcan
  unfold BProgram.instrAt BProgram.getFunction at hins
  cases hfnd : bp.functions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.functions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hallFns) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

theorem actionSafe_to_macroCase {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsPooledMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsPooledMidPc bp) x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck =>
      exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
