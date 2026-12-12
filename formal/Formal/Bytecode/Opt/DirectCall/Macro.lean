import Formal.Bytecode.Opt.DirectCall.Stage

/-!
# Entry Macro-Step Lemma for Direct Calls & Tail Calls (`pc = 0 -> 7`) (`#1819`)

Proves that at `pc = 0` of a function matching `directCallCandidate bp bf`,
8 pure steps in `bp` match 5 pure steps in `optimizeDirectCalls bp`, reaching
the exact same state `sFinal` with `StateSafe (IsDirectCallMidPc bp) sFinal`
(both non-tail `callDirect` and in-place frame-reusing `tailCallDirect`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 800000 in
theorem directCall_entry_macro {bp : BProgram}
    (hcan : canOptimizeDirectCalls bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : DirectCallCand}
    (hs : StateSafe (IsDirectCallMidPc bp) s)
    (hrest_s : FramesSafe (IsDirectCallMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : directCallCandidate bp bf = some cand) :
    MacroCase bp (optimizeDirectCalls bp)
      (fun x y => x = y ∧ StateSafe (IsDirectCallMidPc bp) x) s s := by
  let bp' := optimizeDirectCalls bp
  have hfn' : bp'.getFunction code = some (optimizeDirectCallFn bp bf) := by
    rw [getFunction_optimizeDirectCalls hcan code, hfn]; rfl
  obtain ⟨hbf_code, _, _, hne01,
          ⟨wrapFn, hwrap, hwrap_p, hwrap_c⟩,
          ⟨implFn, himpl, himpl_p⟩, _⟩ := directCallCandidate_spec hcand

  have hsh_wrap : bp.shell.getFunction cand.wrapCode =
      some { params := [0, 1], body := default } := by
    rw [shell_getFunction_eq, hwrap]; simp [hwrap_p]; rfl
  have hsh_impl : bp.shell.getFunction cand.implCode =
      some { params := [0, 1], body := default } := by
    rw [shell_getFunction_eq, himpl]; simp [himpl_p]; rfl
  have hbc : bp.shell.bytecode = true := rfl
  have himpl' : bp'.getFunction cand.implCode = some (optimizeDirectCallFn bp implFn) := by
    rw [getFunction_optimizeDirectCalls hcan cand.implCode, himpl]; rfl
  have himpl'_p : (optimizeDirectCallFn bp implFn).params = 2 := by
    unfold optimizeDirectCallFn
    cases directCallCandidate bp implFn <;> exact himpl_p

  have hins6 : bp.instrAt code 6 =
      some (if cand.isTail then .tailCall cand.dst cand.wrapCode [cand.a0, cand.a1]
            else .call cand.dst cand.wrapCode [cand.a0, cand.a1]) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hwrap0 : bp.instrAt cand.wrapCode 0 = some (.tailCall 2 cand.implCode [0, 1]) := by
    simp [BProgram.instrAt, hwrap, hwrap_c]
  have hins'4 : bp'.instrAt code 4 =
      some (if cand.isTail then .tailCallDirect [cand.dst] cand.implCode [cand.a0, cand.a1] [] 7
            else .callDirect [cand.dst] cand.implCode [cand.a0, cand.a1] [] 7) := by
    simp [BProgram.instrAt, hfn', optimizeDirectCallFn, hcand]

  let fr6b := stagedDirectFrame fr code 6 cand
  let s6b : State := { s with frames := fr6b :: rest }
  have hnt6b : ¬ s6b.isTerminal := by rintro ⟨_, hout⟩; simp [s6b, hm] at hout
  have hfr6b_pc : fr6b.pc = some (code, 6) := rfl
  have hfr6b_adv : { fr6b with pc := some (code, 7) } =
      stagedDirectFrame fr code 7 cand := by cases fr; rfl

  let fr4o := stagedDirectFrame fr code 4 cand
  let s4o : State := { s with frames := fr4o :: rest }
  have hnt4o : ¬ s4o.isTerminal := by rintro ⟨_, hout⟩; simp [s4o, hm] at hout
  have hfr4o_pc : fr4o.pc = some (code, 4) := rfl
  have hfr4o_adv : { fr4o with pc := some (code, 5) } =
      stagedDirectFrame fr code 5 cand := by cases fr; rfl

  have htake_args : ∀ (p : Nat),
      takeLocals (stagedDirectFrame fr code p cand) [cand.a0, cand.a1] =
        some ([litVal cand.v0, litVal cand.v1], { fr with pc := some (code, p) }) := by
    intro p
    simp only [stagedDirectFrame, takeLocals, takeLocal_setLocal_ne _ _ _ _ hne01,
               takeLocal_setLocal_self, Option.map_some]
  have htake_wrap : ∀ (dest : Dest),
      takeLocals
        { block := default, atIdx := 0,
          locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
          vars := [], iters := [], dest := dest, evidence := s.currentEvidence,
          pc := some (cand.wrapCode, 1) } [0, 1] =
        some ([litVal cand.v0, litVal cand.v1],
          { block := default, atIdx := 0, locals := [],
            vars := [], iters := [], dest := dest, evidence := s.currentEvidence,
            pc := some (cand.wrapCode, 1) }) := by
    intro dest
    simp [takeLocals, Frame.takeLocal, Frame.takeLocal.removeFirst]
  have hjmp_fr : jump { fr with pc := some (code, 5) } 7 = { fr with pc := some (code, 7) } := by
    cases fr; rfl

  have hsafe_nonTail :
      FramesSafe (IsDirectCallMidPc bp)
        ({ block := default, atIdx := 0,
           locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
           vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
           pc := some (cand.implCode, 0) }
         :: { fr with pc := some (code, 7) } :: rest) := by
    intro g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · intro c pc hpc0
      simp only [Option.some.injEq, Prod.mk.injEq] at hpc0
      obtain ⟨rfl, rfl⟩ := hpc0
      exact not_directCallMid_zero bp cand.implCode
    · intro c pc hpc7
      simp only [Option.some.injEq, Prod.mk.injEq] at hpc7
      obtain ⟨rfl, rfl⟩ := hpc7
      rintro ⟨h16, _⟩; omega
    · exact hrest_s g hg

  have hsafe_tailReuse :
      FramesSafe (IsDirectCallMidPc bp)
        ({ block := default, atIdx := 0,
           locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
           vars := [], iters := [], dest := fr.dest, evidence := s.currentEvidence,
           pc := some (cand.implCode, 0) } :: rest) := by
    intro g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hpc0
      simp only [Option.some.injEq, Prod.mk.injEq] at hpc0
      obtain ⟨rfl, rfl⟩ := hpc0
      exact not_directCallMid_zero bp cand.implCode
    · exact hrest_s g hg

  cases htail : cand.isTail with
  | false =>
      let frWrap : Frame :=
        { block := default, atIdx := 0,
          locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
          vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
          pc := some (cand.wrapCode, 0) }
      let s7b : State := { s with mode := .running, frames := frWrap :: { fr with pc := some (code, 7) } :: rest }
      have hs7b : stepByteNoFuel bp s6b = .pure .op_call s7b := by
        simp only [stepByteNoFuel, stepNoFuel, s6b, hm, stepCode, hfr6b_pc, hins6, htail,
                   Bool.false_eq_true, ↓reduceIte, hfr6b_adv, stepInstr, stepOp, htake_args,
                   pushCallFrame, hsh_wrap, Program.enterFrame, hbc, List.length_cons,
                   List.length_nil, bne_self_eq_false, List.zip_cons_cons, List.zip_nil_right,
                   s7b, frWrap]
      have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout
      let frImpl : Frame :=
        { block := default, atIdx := 0,
          locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
          vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
          pc := some (cand.implCode, 0) }
      let sFinal : State := { s with mode := .running, frames := frImpl :: { fr with pc := some (code, 7) } :: rest }
      have hs8b : stepByteNoFuel bp s7b = .pure .op_call sFinal := by
        simp only [stepByteNoFuel, stepNoFuel, s7b, stepCode, frWrap, hwrap0, stepInstr, stepFused,
                   htake_wrap, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
                   pushCallFrame, hsh_impl, Program.enterFrame, hbc, List.length_cons,
                   List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.zip_cons_cons,
                   List.zip_nil_right, sFinal, frImpl]
      have hs'5 : stepByteNoFuel bp' s4o = .pure .op_call sFinal := by
        simp only [stepByteNoFuel, stepNoFuel, s4o, hm, stepCode, hfr4o_pc, hins'4, htail,
                   Bool.false_eq_true, ↓reduceIte, hfr4o_adv, stepInstr, stepFused, stepOpt,
                   directCallFast, himpl', Option.orElse_some, Option.isSome_some,
                   poolGuardsOk, List.all_nil, Bool.and_self, Bool.not_true,
                   htake_args, List.all_cons, isReuseTokenVal_litVal, Bool.not_false,
                   Bool.false_and, pushDirectFrame, directEnterFrame, himpl'_p,
                   List.length_cons, List.length_nil, bne_self_eq_false, List.range,
                   List.range.loop, List.zip_cons_cons, List.zip_nil_right, Option.map_some,
                   hjmp_fr, sFinal, frImpl]
      exact .pure
        (directCall_stage_base hnt hm hfr hpc hfn hcand (.succ hnt6b hs7b (.succ hnt7b hs8b (.zero sFinal))))
        (directCall_stage_opt hcan hnt hm hfr hpc hfn hcand (.succ hnt4o hs'5 (.zero sFinal)))
        ⟨rfl, ⟨hsafe_nonTail, trivial, hs.conts, hs.fibers⟩⟩
  | true =>
      by_cases hempty : (fr.locals.isEmpty && fr.vars.isEmpty && fr.iters.isEmpty) = true
      · let frWrap : Frame :=
          { block := default, atIdx := 0,
            locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
            vars := [], iters := [], dest := fr.dest, evidence := s.currentEvidence,
            pc := some (cand.wrapCode, 0) }
        let s7b : State := { s with mode := .running, frames := frWrap :: rest }
        have hs7b : stepByteNoFuel bp s6b = .pure .op_call s7b := by
          simp only [stepByteNoFuel, stepNoFuel, s6b, hm, stepCode, hfr6b_pc, hins6, htail,
                     ↓reduceIte, hfr6b_adv, stepInstr, stepFused, htake_args, hempty,
                     pushCallFrame, hsh_wrap, Program.enterFrame, hbc, List.length_cons,
                     List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.zip_cons_cons,
                     List.zip_nil_right, s7b, frWrap]
        have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout
        let frImpl : Frame :=
          { block := default, atIdx := 0,
            locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
            vars := [], iters := [], dest := fr.dest, evidence := s.currentEvidence,
            pc := some (cand.implCode, 0) }
        let sFinal : State := { s with mode := .running, frames := frImpl :: rest }
        have hs8b : stepByteNoFuel bp s7b = .pure .op_call sFinal := by
          simp only [stepByteNoFuel, stepNoFuel, s7b, stepCode, frWrap, hwrap0, stepInstr, stepFused,
                     htake_wrap, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
                     pushCallFrame, hsh_impl, Program.enterFrame, hbc, List.length_cons,
                     List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.zip_cons_cons,
                     List.zip_nil_right, sFinal, frImpl]
        have hs'5 : stepByteNoFuel bp' s4o = .pure .op_call sFinal := by
          simp only [stepByteNoFuel, stepNoFuel, s4o, hm, stepCode, hfr4o_pc, hins'4, htail,
                     ↓reduceIte, hfr4o_adv, stepInstr, stepFused, stepOpt,
                     directCallFast, himpl', Option.orElse_some, Option.isSome_some,
                     poolGuardsOk, List.all_nil, Bool.and_self, Bool.not_true,
                     Bool.false_eq_true, htake_args, List.all_cons, isReuseTokenVal_litVal,
                     Bool.not_false, Bool.true_and, hempty,
                     pushDirectFrame, directEnterFrame, himpl'_p, List.length_cons, List.length_nil,
                     bne_self_eq_false, List.range, List.range.loop, List.zip_cons_cons,
                     List.zip_nil_right, Option.map_some, sFinal, frImpl]
        exact .pure
          (directCall_stage_base hnt hm hfr hpc hfn hcand (.succ hnt6b hs7b (.succ hnt7b hs8b (.zero sFinal))))
          (directCall_stage_opt hcan hnt hm hfr hpc hfn hcand (.succ hnt4o hs'5 (.zero sFinal)))
          ⟨rfl, ⟨hsafe_tailReuse, trivial, hs.conts, hs.fibers⟩⟩
      · have hemptyF : (fr.locals.isEmpty && fr.vars.isEmpty && fr.iters.isEmpty) = false :=
          Bool.eq_false_iff.mpr hempty
        let frWrap : Frame :=
          { block := default, atIdx := 0,
            locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
            vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
            pc := some (cand.wrapCode, 0) }
        let s7b : State := { s with mode := .running, frames := frWrap :: { fr with pc := some (code, 7) } :: rest }
        have hs7b : stepByteNoFuel bp s6b = .pure .op_call s7b := by
          simp only [stepByteNoFuel, stepNoFuel, s6b, hm, stepCode, hfr6b_pc, hins6, htail,
                     ↓reduceIte, hfr6b_adv, stepInstr, stepFused, htake_args, hemptyF,
                     Bool.false_eq_true, stepOp,
                     pushCallFrame, hsh_wrap, Program.enterFrame, hbc, List.length_cons,
                     List.length_nil, bne_self_eq_false, List.zip_cons_cons, List.zip_nil_right,
                     s7b, frWrap]
        have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout
        let frImpl : Frame :=
          { block := default, atIdx := 0,
            locals := [(0, litVal cand.v0), (1, litVal cand.v1)],
            vars := [], iters := [], dest := .bind cand.dst, evidence := s.currentEvidence,
            pc := some (cand.implCode, 0) }
        let sFinal : State := { s with mode := .running, frames := frImpl :: { fr with pc := some (code, 7) } :: rest }
        have hs8b : stepByteNoFuel bp s7b = .pure .op_call sFinal := by
          simp only [stepByteNoFuel, stepNoFuel, s7b, stepCode, frWrap, hwrap0, stepInstr, stepFused,
                     htake_wrap, List.isEmpty_nil, Bool.and_self, ↓reduceIte,
                     pushCallFrame, hsh_impl, Program.enterFrame, hbc, List.length_cons,
                     List.length_nil, bne_self_eq_false, Bool.false_eq_true, List.zip_cons_cons,
                     List.zip_nil_right, sFinal, frImpl]
        have hs'5 : stepByteNoFuel bp' s4o = .pure .op_call sFinal := by
          simp only [stepByteNoFuel, stepNoFuel, s4o, hm, stepCode, hfr4o_pc, hins'4, htail,
                     ↓reduceIte, hfr4o_adv, stepInstr, stepFused, stepOpt,
                     directCallFast, himpl', Option.orElse_some, Option.isSome_some,
                     poolGuardsOk, List.all_nil, Bool.and_self, Bool.not_true,
                     Bool.false_eq_true, htake_args, List.all_cons, isReuseTokenVal_litVal,
                     Bool.not_false, Bool.true_and, hemptyF,
                     pushDirectFrame, directEnterFrame, himpl'_p, List.length_cons, List.length_nil,
                     bne_self_eq_false, List.range, List.range.loop, List.zip_cons_cons,
                     List.zip_nil_right, Option.map_some, hjmp_fr, sFinal, frImpl]
        exact .pure
          (directCall_stage_base hnt hm hfr hpc hfn hcand (.succ hnt6b hs7b (.succ hnt7b hs8b (.zero sFinal))))
          (directCall_stage_opt hcan hnt hm hfr hpc hfn hcand (.succ hnt4o hs'5 (.zero sFinal)))
          ⟨rfl, ⟨hsafe_nonTail, trivial, hs.conts, hs.fibers⟩⟩

end Flick.Bytecode
