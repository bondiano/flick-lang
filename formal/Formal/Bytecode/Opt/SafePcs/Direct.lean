import Formal.Bytecode.Opt.SafePcs.Ops

/-!
# Interior-PC Exclusion Helpers for Fused Opt Instructions (`#981`, `#1819`)

Extracts `pushDirectFrame_safe_in` and the per-opcode safety lemmas for
`performScalar`, `tryCall`, `performUnitMemo`, `callDirect`, `tailCallDirect`,
and `returnMulti` from `SafePcs` / `SafePcs.Base`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem foldl_setLocal_pc (xs : List (Nat × Val)) (f0 : Frame) :
    (xs.foldl (fun acc (dSlot, v) => acc.setLocal dSlot v) f0).pc = f0.pc := by
  induction xs generalizing f0 with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨d, v⟩
      dsimp only [List.foldl]
      rw [ih]
      cases f0; rfl

theorem pushDirectFrame_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram}
    (h0 : ∀ c, (bp.getFunction c).isSome = true → ¬ Bad c 0)
    (h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ Bad c 0)
    {s s' : State} {code : CodeId} {args : List Val} {dest : Dest}
    (hp : pushDirectFrame bp s code args dest = some s')
    (hfs : FramesSafe Bad s.frames)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    StateSafe Bad s' := by
  unfold pushDirectFrame at hp
  have hnotBad : ∀ fn,
      (bp.getFunction code).orElse (fun _ => bp.getDirectFunction code) = some fn →
      ¬ Bad code 0 := by
    intro fn hlookup
    cases h1 : bp.getFunction code with
    | some f1 => exact h0 code (by rw [h1]; rfl)
    | none =>
        rw [h1] at hlookup
        exact h0dir code (by simp [Option.orElse] at hlookup; rw [hlookup]; rfl)
  cases hlu : (bp.getFunction code).orElse (fun _ => bp.getDirectFunction code) with
  | none => rw [hlu] at hp; nomatch hp
  | some fn =>
      rw [hlu] at hp; dsimp only [directEnterFrame] at hp
      cases hc : (fn.params != args.length) with
      | true => rw [hc] at hp; simp at hp
      | false =>
          rw [hc] at hp; simp at hp; subst hp
          refine ⟨?_, trivial, hcs, hfbs⟩
          intro g hg; simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro c pc hpc
            simp only [Option.some.injEq, Prod.mk.injEq] at hpc
            obtain ⟨rfl, rfl⟩ := hpc
            exact hnotBad fn hlu
          · exact hfs g hg

theorem performScalar_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {pDst pEff pOp pArg : Nat}
    (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (hf : FrameSafe Bad f)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.performScalar pDst pEff pOp pArg)) := by
  have htop : ∀ (f1 : Frame) (dst : Local) (v : Val), FrameSafe Bad f1 →
      FramesSafe Bad (f1.setLocal dst v :: rest) := by
    intro f1 dst v hf1 g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc; exact hf1 c pc (by cases f1; exact hpc)
    · exact hrest g hg
  simp only [stepOpt]
  cases hfast : scalarPerformFast bp { s with frames := f :: rest } f rest pDst pEff pOp pArg with
  | none => exact stepOp_safe_in h0 hf hrest hms hcs hfbs
  | some sFast =>
      dsimp only
      unfold scalarPerformFast at hfast
      cases ht : f.takeLocal pArg with
      | none => rw [ht] at hfast; nomatch hfast
      | some p =>
          rcases p with ⟨vArg, f1⟩
          cases vArg with
          | int _ =>
              have hf1 : FrameSafe Bad f1 := by
                intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
              rw [ht] at hfast; dsimp only at hfast
              repeat' (
                first
                | contradiction
                | (injection hfast with hEq; rw [← hEq]
                   exact actionSafe_pure ⟨htop f1 pDst _ hf1, trivial, hcs, hfbs⟩)
                | (split at hfast))
          | _ => rw [ht] at hfast; nomatch hfast

theorem tryCall_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {tDst tBody tCallee : Nat} {tPre : Bool}
    {tGuards : List (Nat × Nat)} {tArgs : List Nat}
    {tSel : Nat} {tSelCaps : List Nat} {tHit : Nat}
    (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (hfpc : f.pc = some (code, pcNext))
    (hhit_ok : ¬ Bad code tHit)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest
      (.tryCall tDst tBody tCallee tPre tGuards tArgs tSel tSelCaps tHit)) := by
  have hjump : ∀ (f1 : Frame) (t : Nat), f1.pc = f.pc → ¬ Bad code t →
      FramesSafe Bad (jump f1 t :: rest) := by
    intro f1 t hpc1 ht g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc
      simp only [jump, hpc1, hfpc] at hpc
      injection hpc with hpair
      injection hpair with h1 h2
      subst h1; subst h2; exact ht
    · exact hrest g hg
  simp only [stepOpt]
  cases htf : tryCallFast bp { s with frames := f :: rest } f rest
      tDst tBody tCallee tPre tGuards tArgs tSel tSelCaps tHit with
  | none => exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
  | some sFast =>
      dsimp only
      unfold tryCallFast at htf
      split at htf
      · cases tArgs with
        | nil => nomatch htf
        | cons a0 as0 =>
            cases as0 with
            | cons _ _ => nomatch htf
            | nil =>
                dsimp only at htf
                cases ht : f.takeLocal a0 with
                | none => rw [ht] at htf; nomatch htf
                | some p =>
                    rcases p with ⟨vArg, f1⟩
                    rw [ht] at htf; dsimp only at htf
                    have hjmp : FramesSafe Bad (jump f1 tHit :: rest) :=
                      hjump f1 tHit (takeLocal_pc ht) hhit_ok
                    repeat' (
                      first
                      | contradiction
                      | exact actionSafe_pure
                          (pushCallFrame_safe_in h0 rfl htf hjmp hcs hfbs)
                      | (split at htf))
      · contradiction

theorem performUnitMemo_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {pDst pEff pOp pUnit : Nat}
    (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (hf : FrameSafe Bad f)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.performUnitMemo pDst pEff pOp pUnit)) := by
  have htop : ∀ (f1 : Frame) (dst : Local) (v : Val), FrameSafe Bad f1 →
      FramesSafe Bad (f1.setLocal dst v :: rest) := by
    intro f1 dst v hf1 g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc; exact hf1 c pc (by cases f1; exact hpc)
    · exact hrest g hg
  simp only [stepOpt]
  cases hfast : unitMemoPerformFast bp { s with frames := f :: rest } f rest pDst pEff pOp pUnit with
  | none => exact stepOp_safe_in h0 hf hrest hms hcs hfbs
  | some sFast =>
      dsimp only
      unfold unitMemoPerformFast at hfast
      cases ht : f.takeLocal pUnit with
      | none => rw [ht] at hfast; nomatch hfast
      | some p =>
          rcases p with ⟨vArg, f1⟩
          cases vArg with
          | unit =>
              have hf1 : FrameSafe Bad f1 := by
                intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
              rw [ht] at hfast; dsimp only at hfast
              repeat' (
                first
                | contradiction
                | (injection hfast with hEq; rw [← hEq]
                   exact actionSafe_pure ⟨htop f1 pDst _ hf1, trivial, hcs, hfbs⟩)
                | (split at hfast))
          | _ => rw [ht] at hfast; nomatch hfast

theorem directCall_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat}
    {dDsts : List Local} {dCode : CodeId} {dArgs : List Local}
    {dGuards : List (Nat × Nat)} {dHit : Nat} {isTail : Bool}
    (h0fn : ∀ c, (bp.getFunction c).isSome = true → ¬ Bad c 0)
    (h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ Bad c 0)
    (hfpc : f.pc = some (code, pcNext))
    (hhit_ok : ¬ Bad code dHit)
    (hframes : FramesSafe Bad (f :: rest))
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad
      (match directCallFast bp { s with frames := f :: rest } f rest
          dDsts dCode dArgs dGuards dHit isTail with
       | some sFast => .pure .op_call sFast
       | none => .pure .op_call { s with frames := f :: rest }) := by
  have hjump : ∀ (f1 : Frame) (t : Nat), f1.pc = f.pc → ¬ Bad code t →
      FramesSafe Bad (jump f1 t :: rest) := by
    intro f1 t hpc1 ht g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc
      simp only [jump, hpc1, hfpc] at hpc
      injection hpc with hpair
      injection hpair with h1 h2
      subst h1; subst h2; exact ht
    · exact hrest g hg
  cases hdf : directCallFast bp { s with frames := f :: rest } f rest
      dDsts dCode dArgs dGuards dHit isTail with
  | none => exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
  | some sFast =>
      dsimp only
      unfold directCallFast at hdf
      dsimp only at hdf
      split at hdf
      · nomatch hdf
      · cases ht : takeLocals f dArgs with
        | none => rw [ht] at hdf; nomatch hdf
        | some p =>
            rcases p with ⟨vs, f1⟩
            rw [ht] at hdf; dsimp only at hdf
            have hjmp : FramesSafe Bad (jump f1 dHit :: rest) :=
              hjump f1 dHit (takeLocals_pc ht) hhit_ok
            split at hdf
            · nomatch hdf
            · split at hdf
              · exact actionSafe_pure (pushDirectFrame_safe_in h0fn h0dir hdf hrest hcs hfbs)
              · cases dDsts with
                | nil => nomatch hdf
                | cons d0 ds0 =>
                    cases ds0 with
                    | nil =>
                        exact actionSafe_pure (pushDirectFrame_safe_in h0fn h0dir hdf hjmp hcs hfbs)
                    | cons _ _ =>
                        exact actionSafe_pure (pushDirectFrame_safe_in h0fn h0dir hdf hjmp hcs hfbs)

theorem returnMulti_step_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame} {rVals : List Local}
    (hsf : FramesSafe Bad s.frames)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOpt bp s f rest (.returnMulti rVals)) := by
  simp only [stepOpt]
  cases ht : takeLocals f rVals with
  | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  | some p =>
      rcases p with ⟨vs, f1⟩
      unfold returnMultiFrom
      by_cases h1 : (!(vs.all (fun v => !isReuseTokenVal s.heap v))) = true
      · simp only [h1, ↓reduceIte, State.halt]
        exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!f1.locals.isEmpty) = true
        · simp only [h2, ↓reduceIte, State.halt]
          exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          dsimp only [releaseFrameResources, State.halt]
          cases f1.dest with
          | bindMulti dsts =>
              dsimp only [deliverMultiToFrame, State.halt]
              cases rest with
              | nil => exact actionSafe_pure ⟨hrest, trivial, hcs, hfbs⟩
              | cons caller rest' =>
                  dsimp only
                  split
                  · refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
                    intro g hg; simp only [List.mem_cons] at hg
                    rcases hg with rfl | hg
                    · intro c pc hpc
                      rw [foldl_setLocal_pc] at hpc
                      exact hrest caller List.mem_cons_self c pc hpc
                    · exact hrest g (List.mem_cons_of_mem _ hg)
                  · exact actionSafe_pure ⟨hrest, trivial, hcs, hfbs⟩
          | _ => exact actionSafe_pure ⟨hrest, trivial, hcs, hfbs⟩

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

end Flick.Bytecode
