import Formal.Bytecode.Opt.SafePcs.Ops

/-!
# Interior-PC Exclusion Helpers for Fused Branch Instructions (`#1858`, `#1849`, `#2111`, `#2112`, `#2250`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem listGetBranch_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {lgDst : Option Local} {lgIdx lgLst lgSome lgNone : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (hsome_ok : ¬ Bad code lgSome)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.listGetBranch lgDst lgIdx lgLst lgSome lgNone)) := by
  simp only [stepOpt]
  cases ht : takeLocals f [lgIdx, lgLst] with
  | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      have hpc1 : f1.pc = some (code, pcNext) := (takeLocals_pc ht).trans hfpc
      refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases lgDst with
        | none =>
            intro c pc hp
            simp [jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
        | some d =>
            intro c pc hp
            simp [Frame.setLocal, jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
      · exact hrest g hg

theorem stringCharCodeAtBranch_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {scDst : Option Local} {scIdx scStr scSome scNone : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (hsome_ok : ¬ Bad code scSome)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.stringCharCodeAtBranch scDst scIdx scStr scSome scNone)) := by
  simp only [stepOpt]
  cases ht : takeLocals f [scIdx, scStr] with
  | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      have hpc1 : f1.pc = some (code, pcNext) := (takeLocals_pc ht).trans hfpc
      refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases scDst with
        | none =>
            intro c pc hp
            simp [jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
        | some d =>
            intro c pc hp
            simp [Frame.setLocal, jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
      · exact hrest g hg

theorem compareOrdBranch_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {coLeft coRight coLt coEq coGt : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (hlt_ok : ¬ Bad code coLt)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.compareOrdBranch coLeft coRight coLt coEq coGt)) := by
  simp only [stepOpt]
  cases ht : takeLocals f [coLeft, coRight] with
  | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      have hpc1 : f1.pc = some (code, pcNext) := (takeLocals_pc ht).trans hfpc
      refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro c pc hp
        simp [jump, hpc1] at hp
        obtain ⟨rfl, rfl⟩ := hp; exact hlt_ok
      · exact hrest g hg

theorem seqNextBranch_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {snDst : Option Local} {snIter snSome snNone snFb : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (hsome_ok : ¬ Bad code snSome)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.seqNextBranch snDst snIter snSome snNone snFb)) := by
  simp only [stepOpt]
  cases ht : f.takeLocal snIter with
  | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨v, f1⟩
      have hpc1 : f1.pc = some (code, pcNext) := (takeLocal_pc ht).trans hfpc
      cases v with
      | iter iid =>
          dsimp only
          cases State.getIter { s with frames := f :: rest } iid with
          | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          | some it =>
              rcases it with ⟨_, elems⟩
              cases elems with
              | nil =>
                  refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
                  intro g hg; simp only [List.mem_cons] at hg
                  rcases hg with rfl | hg
                  · cases snDst with
                    | none =>
                        intro c pc hp; simp [jump, hpc1] at hp
                        obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
                    | some d =>
                        intro c pc hp; simp [Frame.setLocal, jump, hpc1] at hp
                        obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
                  · exact hrest g hg
              | cons _ _ =>
                  refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
                  intro g hg; simp only [List.mem_cons] at hg
                  rcases hg with rfl | hg
                  · cases snDst with
                    | none =>
                        intro c pc hp; simp [jump, hpc1] at hp
                        obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
                    | some d =>
                        intro c pc hp; simp [Frame.setLocal, jump, hpc1] at hp
                        obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
                  · exact hrest g hg
      | _ => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩

theorem hamtGetBranch_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {hgDst : Option Local} {hgKey hgMap hgSome hgNone hgFb : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (hsome_ok : ¬ Bad code hgSome)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.hamtGetBranch hgDst hgKey hgMap hgSome hgNone hgFb)) := by
  simp only [stepOpt]
  cases ht : takeLocals f [hgKey, hgMap] with
  | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      have hpc1 : f1.pc = some (code, pcNext) := (takeLocals_pc ht).trans hfpc
      refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases hgDst with
        | none =>
            intro c pc hp
            simp [jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
        | some d =>
            intro c pc hp
            simp [Frame.setLocal, jump, hpc1] at hp
            obtain ⟨rfl, rfl⟩ := hp; exact hsome_ok
      · exact hrest g hg

theorem switchTag_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {stObj : Nat} {stArms : List (Nat × Nat × Nat × Nat)} {stDef : Nat}
    (hfpc : f.pc = some (code, pcNext))
    (htgts : ∀ t ∈ (stDef :: stArms.map (fun a => a.2.2.2)), ¬ Bad code t)
    (hsf : FramesSafe Bad s.frames)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.switchTag stObj stArms stDef)) := by
  simp only [stepOpt]
  cases f.getLocal stObj with
  | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  | some _ =>
      refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases stArms with
        | nil =>
            intro c pc hp; simp [jump, hfpc] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact htgts stDef List.mem_cons_self
        | cons hd tl =>
            rcases hd with ⟨a, b, c0, t⟩
            intro c pc hp; simp [jump, hfpc] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact htgts t (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hrest g hg

end Flick.Bytecode
