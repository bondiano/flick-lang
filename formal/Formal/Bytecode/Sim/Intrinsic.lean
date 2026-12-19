import Formal.Bytecode.Sim.Ctx

/-!
# Intrinsics

Both machines run an intrinsic with the same kind on the same operand values;
only the frames differ, so every result is related.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

-- `stepIntrinsic` matches on every intrinsic class and the proof splits each one.
set_option maxHeartbeats 8000000 in
theorem stepIntrinsic_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    (hm : s.mode = .running) (hm' : b.mode = .running) {f g : Frame} {rest grest : List Frame}
    {x : Local} {y : Nat} (hh : StackRel p bp (some (x, y)) (f :: rest) (g :: grest))
    (kind : IntrinsicKind) (vals : List Val) :
    ActRel p bp (stepIntrinsic p s f rest x kind vals) (stepIntrinsic bp.shell b g grest y kind vals) := by
  obtain ⟨FB, MB, CB, FIB, rfl⟩ := ho.parts
  simp only at hm'
  subst hm'
  have hb : ({ s with frames := FB, mode := .running, continuations := CB, fibers := FIB } : State).heap
      = s.heap := rfl
  cases kind
  case fiberSpawn =>
    simp only [stepIntrinsic, ActRel]
    refine store_rel ?_ (by simpa using hm) rfl hh _
    refine ⟨by simp [State.core], by simpa using ho.2.1, ?_⟩
    refine All2.cons ⟨by simp, ?_⟩ ho.2.2
    simp only
    split
    · rename_i cid heq
      split
      · rename_i rc code caps hget
        have hg := translate_getFunction htr code
        rw [shell_getFunction]
        revert hg
        cases hfn : p.getFunction code <;> cases hbf : bp.getFunction code <;>
          intro hg <;> simp only [Option.map] <;> (try exact hg.elim) <;> (try trivial)
        rename_i fn bf
        obtain ⟨site, site', hok⟩ := hg
        obtain ⟨_, hn, -⟩ := transFunction_ok hok
        simp only [List.length_range, hn]
        by_cases h2 : fn.params.length = 2
        · have hlen : fn.params.length = [vals.headD Val.unit, Val.unit].length := by simp [h2]
          simp only [h2, beq_self_eq_true, ite_true]
          refine ⟨?_, none, ⟨rfl, rfl⟩, trivial⟩
          have := enterFrame_rel hbf hok hlen .top .top s.currentEvidence
          rw [hn, h2] at this
          exact this
        · have hne : (fn.params.length == 2) = false := by simp [h2]
          simp only [hne]
          trivial
      · trivial
    · trivial
  case fiberJoin =>
    simp only [stepIntrinsic, faultDrop]
    have hfb := fibers_find ho.2.2
    split
    · rename_i fid
      have hf := hfb fid
      cases h1 : s.fibers.find? (fun fb => fb.id == fid) <;>
        cases h2 : FIB.find? (fun fb => fb.id == fid) <;>
        simp only [h1, h2, OptRel] at hf ⊢ <;> (try exact hf.elim)
      · simp only [ActRel]; exact halt_rel' (by parts_tac) _
      · rename_i fb fb'
        obtain ⟨hfbeq, -⟩ := hf
        rw [hfbeq]
        cases fb.status <;> simp only [ActRel] <;> rel_tac
    · simp only [ActRel]; exact halt_rel' (by parts_tac) _
  case fiberYield =>
    simp only [stepIntrinsic, ActRel, storeTop]
    obtain ⟨hfg, aw', hd, hrest⟩ := hh
    exact ⟨by simp [State.core], ⟨none, hfg.deliver _, aw', hd, hrest⟩, by simpa using ho.2.1,
      by simpa using ho.2.2⟩
  case fiberInterrupt =>
    simp only [stepIntrinsic, faultDrop]
    split
    · simp only [ActRel]
      refine store_rel ?_ (by simpa using hm) rfl hh _
      exact ⟨by simp [State.core], by simpa using ho.2.1, by simpa using fibers_interrupt ho.2.2 _⟩
    · simp only [ActRel]; exact halt_rel' (by parts_tac) _
  case arena op =>
    simp only [stepIntrinsic, stepArena, arenaNext, withBuffer, withBlock, storeTagged, arenaFault,
      arenaClosed, State.liveArena, State.setArena, State.getOwner] <;>
    (repeat' split) <;> simp only [ActRel] <;> rel_tac
  all_goals
    simp only [stepIntrinsic, faultDrop, State.getCell, State.getOwner, State.getLazy] <;>
    (repeat' split) <;> simp only [ActRel] <;> rel_tac

end Flick.Bytecode
