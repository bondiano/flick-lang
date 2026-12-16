import Formal.Bytecode.Sim.Basic

/-!
# Frame operations on related stacks

Delivering a value to the awaiting top frame, releasing a popped frame, and
entering a function: each keeps the simulation relation.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- `b` agrees with `s` outside frames and mode. -/
def Outside (p : Program) (bp : BProgram) (s b : State) : Prop :=
  b.core = s.core ∧ ContsRel p bp s.continuations b.continuations ∧
    FibersRel p bp s.fibers b.fibers

theorem StateRel.outside {p : Program} {bp : BProgram} {s b : State} (h : StateRel p bp s b) :
    Outside p bp s b := ⟨h.1, h.2.2⟩

theorem Outside.with_frames {p : Program} {bp : BProgram} {s b : State} (h : Outside p bp s b)
    (fr fr' : List Frame) (m m' : Mode) :
    Outside p bp { s with frames := fr, mode := m } { b with frames := fr', mode := m' } :=
  ⟨by simpa [State.core] using h.1, h.2⟩

theorem Outside.state {p : Program} {bp : BProgram} {s b : State} (h : Outside p bp s b)
    (hm : ModeRel p bp s.frames b.frames s.mode b.mode) : StateRel p bp s b := ⟨h.1, hm, h.2⟩

/-- Field access through equal cores. -/
theorem Outside.eq {p : Program} {bp : BProgram} {s b : State} (h : Outside p bp s b) :
    b = { s with frames := b.frames, mode := b.mode, continuations := b.continuations, fibers := b.fibers } :=
  core_eq_iff.mp h.1

@[simp] theorem deliverToFrame_continuations (s : State) (b : Option Local) (v : Val) :
    (deliverToFrame s b v).continuations = s.continuations := by
  unfold deliverToFrame; split <;> rfl

@[simp] theorem deliverToFrame_fibers (s : State) (b : Option Local) (v : Val) :
    (deliverToFrame s b v).fibers = s.fibers := by
  unfold deliverToFrame; split <;> rfl

theorem FrameRel.deliver {p : Program} {bp : BProgram} {x : Local} {d : Nat} {f g : Frame}
    (h : FrameRel p bp (some (x, d)) f g) (v : Val) :
    FrameRel p bp none (f.setLocal x v) (g.setLocal d v) := by
  obtain ⟨T, hc, hl⟩ := h
  exact ⟨(x, d) :: T, hc, hl.cons x d v⟩

theorem deliverToFrame_rel {p : Program} {bp : BProgram} {s b : State}
    {aw : Option (Local × Nat)} (ho : Outside p bp s b)
    (hs : StackRel p bp aw s.frames b.frames) (v : Val) :
    StateRel p bp (deliverToFrame s (aw.map Prod.fst) v) (deliverToFrame b (aw.map Prod.snd) v) := by
  obtain ⟨hc, hk, hf⟩ := ho
  cases hfr : s.frames with
  | nil =>
      cases hgr : b.frames with
      | nil =>
          cases aw <;>
            exact ⟨by simpa [deliverToFrame, hfr, hgr, State.core] using hc,
              by simp [deliverToFrame, hfr, hgr, ModeRel], by simpa using hk, by simpa using hf⟩
      | cons => rw [hfr, hgr] at hs; exact hs.elim
  | cons f fs =>
      cases hgr : b.frames with
      | nil => rw [hfr, hgr] at hs; exact hs.elim
      | cons g gs =>
          rw [hfr, hgr] at hs
          obtain ⟨hfg, aw', hd, hrest⟩ := hs
          cases aw with
          | none =>
              refine ⟨by simpa [deliverToFrame, hfr, hgr, State.core] using hc, ?_, by simpa using hk, by simpa using hf⟩
              simp only [deliverToFrame, hfr, hgr, Option.map_none, ModeRel, StackRel]
              exact ⟨hfg, aw', hd, hrest⟩
          | some xd =>
              obtain ⟨x, d⟩ := xd
              refine ⟨by simpa [deliverToFrame, hfr, hgr, State.core] using hc, ?_, by simpa using hk, by simpa using hf⟩
              simp only [deliverToFrame, hfr, hgr, Option.map_some, ModeRel, StackRel]
              exact ⟨hfg.deliver v, aw', hd, hrest⟩

/-- Releasing a frame and its bytecode form has the same effect outside frames. -/
theorem releaseFrameResources_outside {p : Program} {bp : BProgram} {s b : State}
    {aw : Option (Local × Nat)} {f g : Frame} (ho : Outside p bp s b) (hfg : FrameRel p bp aw f g) :
    Outside p bp (releaseFrameResources s f) (releaseFrameResources b g) := by
  obtain ⟨T, ⟨hv, hi, -, -⟩, hl⟩ := hfg
  obtain ⟨hc, hk, hf⟩ := ho
  have hb := core_eq_iff.mp hc
  refine ⟨?_, by simpa [releaseFrameResources] using hk, by simpa [releaseFrameResources] using hf⟩
  rw [hb]
  simp [releaseFrameResources, State.core, State.getVar, State.getIter, hv, hi, hl.vals]

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem enterFrame_rel {p : Program} {bp : BProgram} {c : CodeId} {fn : Function}
    {bf : BFunction} {site site' : Nat} (hbf : bp.getFunction c = some bf)
    (hok : transFunction p fn site = .ok (bf, site')) {args : List Val}
    (hlen : fn.params.length = args.length) (d d' : Dest) (ev : Option OwnerId) :
    FrameRel p bp none (p.enterFrame c fn (fn.params.zip args) d ev)
      (bp.shell.enterFrame c { params := List.range bf.params, body := default }
        ((List.range bf.params).zip args) d' ev) := by
  obtain ⟨_, hn, hcode⟩ := transFunction_ok hok
  refine ⟨fn.params.zip (List.range fn.params.length), ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · refine ⟨c, 0, bf, fn.params.length, site, ?_, hbf, ?_, fresh_params⟩
    · simp [Program.enterFrame, BProgram.shell]
    · simpa [Program.enterFrame] using hcode
  · simp only [Program.enterFrame, LocalsRel, hn]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_fst_zip (by simp [hlen]), List.map_fst_zip (by simp)]
    · rw [List.map_fst_zip (by simp [hlen]), List.map_snd_zip (by simp)]
    · rw [List.map_snd_zip (by simp [hlen]), List.map_snd_zip (by simp [hlen])]

theorem pushCallFrame_rel {p : Program} {bp : BProgram} (htr : translate p = .ok bp)
    {s b : State} {aw : Option (Local × Nat)} (ho : Outside p bp s b)
    (hs : StackRel p bp aw s.frames b.frames) {d d' : Dest} (hd : DestRel d d' aw)
    (c : CodeId) (args : List Val) :
    OptRel (StateRel p bp) (pushCallFrame p s c args d) (pushCallFrame bp.shell b c args d') := by
  have hg := translate_getFunction htr c
  have hb := core_eq_iff.mp ho.1
  unfold pushCallFrame
  rw [shell_getFunction]
  revert hg
  cases hfn : p.getFunction c <;> cases hbf : bp.getFunction c <;> intro hg
  · trivial
  · exact hg.elim
  · exact hg.elim
  · rename_i fn bf
    obtain ⟨site, site', hok⟩ := hg
    obtain ⟨_, hn, -⟩ := transFunction_ok hok
    simp only [Option.map_some, List.length_range, hn]
    by_cases hlen : fn.params.length = args.length
    · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_, by simpa using ho.2.1, by simpa using ho.2.2⟩
      · rw [hb]; simp [State.core]
      · simp only [ModeRel, StackRel]
        refine ⟨?_, aw, hd, hs⟩
        rw [hb]
        have := enterFrame_rel hbf hok hlen d d' s.currentEvidence
        rw [hn, hlen] at this
        exact this
    · have hne : (fn.params.length != args.length) = true := by simp [hlen]
      simp [hne, OptRel]

end Flick.Bytecode
