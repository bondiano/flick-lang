import Formal.Bytecode.Sim.Running

/-!
# One step of the running frame
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem stepRunning_rel (htr : translate p = .ok bp) {s b : State} (h : StateRel p bp s b)
    (hm : s.mode = .running) (hm' : b.mode = .running) :
    ActRel p bp (stepRunning p s) (stepCode bp b) := by
  have ho : Outside p bp s b := h.outside
  have hs : StackRel p bp none s.frames b.frames := by
    have := h.2.1; rw [hm, hm'] at this; exact this
  have hb := ho.eq
  unfold stepRunning stepCode
  cases hfs : s.frames with
  | nil =>
      cases hgs : b.frames with
      | cons => rw [hfs, hgs] at hs; exact hs.elim
      | nil =>
          have hq : b.runQueue = s.runQueue := by rw [hb]
          simp only [hq]
          split
          · exact halt_of ho _
          · exact ⟨by rw [hb]; simp [State.core], ⟨none, trivial⟩, by simpa using ho.2.1,
              by simpa using ho.2.2⟩
  | cons f rest =>
      cases hgs : b.frames with
      | nil => rw [hfs, hgs] at hs; exact hs.elim
      | cons g grest =>
          rw [hfs, hgs] at hs
          obtain ⟨⟨T, ⟨hv, hi, he, c, pc, bf, next, site, hgpc, hbf, hcode, hfresh⟩, hl⟩, aw', hd,
            hrest⟩ := hs
          try simp only [Option.toList, List.nil_append] at hcode hfresh
          simp only [hgpc, BProgram.instrAt, hbf, Option.bind_some]
          cases hins : f.block.instrs[f.atIdx]? with
          | some ins =>
              rw [drop_getElem? hins] at hcode
              simp only
              cases ins with
              | let_ x op =>
                  obtain ⟨bi, T1, site1, htrans, hpc, hcode'⟩ := hcode.let_
                  simp only [hpc]
                  refine stepOp_rel htr (f := { f with atIdx := f.atIdx + 1 })
                    (g := { g with pc := some (c, pc + 1) }) (x := x)
                    ⟨ho, hm, hm', hl, hfresh.1, ?_, ⟨aw', hd, hrest⟩⟩ htrans
                  intro hsub hnd
                  exact ⟨hv, hi, he, c, pc + 1, bf, next + 1, site1, rfl, hbf, hcode',
                    (hfresh.sub hsub hnd).cons x⟩
              | dup l =>
                  obtain ⟨s0, hpeek, hpc, hcode'⟩ := hcode.dup
                  simp only [hpc, stepInstr]
                  obtain ⟨v, hv1, hv2⟩ := getLocal_rel (f := { f with atIdx := f.atIdx + 1 })
                    (g := { g with pc := some (c, pc + 1) }) hpeek hl hfresh.1
                  have hheap : b.heap = s.heap := by rw [hb]
                  simp only [hv1, hv2, hheap]
                  split
                  · exact halt_of ho _
                  · refine ⟨by rw [hb]; simp [storeTop, State.core], ?_, by simpa [storeTop] using ho.2.1,
                      by simpa [storeTop] using ho.2.2⟩
                    simp only [storeTop, hm, hm', ModeRel]
                    exact ⟨⟨(l, next) :: T, ⟨hv, hi, he, c, pc + 1, bf, next + 1, site, rfl, hbf, hcode',
                      hfresh.cons l⟩, hl.cons l next v⟩, aw', hd, hrest⟩
              | drop l =>
                  obtain ⟨s0, T1, htake, hpc, hcode'⟩ := hcode.drop
                  simp only [hpc, stepInstr]
                  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
                    takeLocal_rel (f := { f with atIdx := f.atIdx + 1 })
                      (g := { g with pc := some (c, pc + 1) }) htake hl hfresh.1
                  simp only [hf1, hg1]
                  have hheap : b.heap = s.heap := by rw [hb]
                  refine ⟨by rw [hb]; simp [State.core], ?_, by simpa using ho.2.1,
                    by simpa using ho.2.2⟩
                  simp only [hm, hm', ModeRel]
                  refine ⟨⟨T1, ?_, hl1⟩, aw', ?_, hrest⟩
                  · rw [hfe, hge]
                    exact ⟨hv, hi, he, c, pc + 1, bf, next, site, rfl, hbf, hcode',
                      hfresh.sub hsub1 hnd1⟩
                  · rw [hfe, hge]; exact hd
          | none =>
              rw [drop_getElem?_none hins] at hcode
              simp only
              cases hex : f.block.exit with
              | ret l =>
                  rw [hex] at hcode
                  obtain ⟨s0, T1, htake, hpc⟩ := hcode.ret
                  simp only [hpc, stepInstr]
                  obtain ⟨v, f1, g1, hf1, hg1, hl1, -, -, hfe, hge⟩ :=
                    takeLocal_rel (g := { g with pc := some (c, pc + 1) }) htake hl hfresh.1
                  simp only [hf1, hg1, returnFrom]
                  have hheap : b.heap = s.heap := by rw [hb]
                  rw [show isReuseTokenVal b.heap v = isReuseTokenVal s.heap v by rw [hheap],
                    hl1.isEmpty]
                  split
                  · exact halt_of ho _
                  · split
                    · exact halt_of ho _
                    · refine act_of_pair ?_
                      rw [hrest.evidence]
                      refine stepReturn_rel htr ?_ hrest ?_ v
                      · exact release_evidence_outside (s := { s with frames := rest })
                          (b := { b with frames := grest })
                          ⟨by rw [hb]; simp [State.core], ho.2.1, ho.2.2⟩
                          (f := f1) (g := g1)
                          (by rw [hfe, hge]; exact hv) (by rw [hfe, hge]; exact hi) hl1.vals _
                      · rw [hfe, hge]; exact hd
              | branch cnd tb eb =>
                  rw [hex] at hcode
                  obtain ⟨cs, T1, elsePc, next1, site1, htake, hpc, hthen, helse, hle⟩ := hcode.branch
                  simp only [hpc, stepInstr]
                  obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
                    takeLocal_rel (g := { g with pc := some (c, pc + 1) }) htake hl hfresh.1
                  simp only [hf1, hg1, branchOn]
                  have hheap : b.heap = s.heap := by rw [hb]
                  have hF : Fresh T1 next := hfresh.sub hsub1 hnd1
                  cases v with
                  | bool bv =>
                      cases bv with
                      | true =>
                          refine ⟨by rw [hb]; simp [State.core], ?_, by simpa using ho.2.1,
                            by simpa using ho.2.2⟩
                          simp only [hm, hm', ModeRel]
                          refine ⟨⟨T1, ?_, hl1⟩, aw', ?_, hrest⟩
                          · rw [hfe, hge]
                            exact ⟨hv, hi, he, c, pc + 1, bf, next, site, rfl, hbf, by simpa using hthen, hF⟩
                          · rw [hfe, hge]; exact hd
                      | false =>
                          refine ⟨by rw [hb]; simp [State.core], ?_, by simpa using ho.2.1,
                            by simpa using ho.2.2⟩
                          simp only [hm, hm', ModeRel]
                          refine ⟨⟨T1, ?_, hl1⟩, aw', ?_, hrest⟩
                          · rw [hfe, hge]
                            exact ⟨hv, hi, he, c, elsePc, bf, next1, site1, rfl, hbf,
                              by simpa using helse, hF.mono hle⟩
                          · rw [hfe, hge]; exact hd
                  | _ =>
                      simp only [hheap, ActRel]
                      refine halt_of ?_ _
                      exact ho.of_eq (by core_tac ho) rfl rfl rfl rfl

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

/-- One step of the translated program is related to one step of the memory
program: both stop, take a pure step to related states, or ask the host the
same question and continue to related states on every answer. -/
theorem step_rel (htr : translate p = .ok bp) {s b : State} (h : StateRel p bp s b) :
    ActRel p bp (stepPure p s) (stepByte bp b) := by
  have ho := h.outside
  have hb := ho.eq
  have hfuel : b.fuel = s.fuel := by rw [hb]
  have hmode := h.2.1
  unfold stepPure stepByte stepWith
  rw [hfuel]
  cases hms : s.mode <;> cases hmb : b.mode <;> rw [hms, hmb] at hmode <;>
    simp only [ModeRel] at hmode <;> (try exact hmode.elim) <;> simp only
  all_goals try trivial
  all_goals cases hn : s.fuel
  all_goals simp only [ActRel]
  all_goals try exact halt_of ho _
  case running.running.succ n =>
    exact stepRunning_rel htr ⟨by core_tac ho, by simpa [hms, hmb, ModeRel] using hmode, ho.2.1, ho.2.2⟩
      (by simp) (by simp)
  case unwinding.unwinding.succ n =>
    obtain ⟨rfl, aw, hs⟩ := hmode
    refine stepUnwinding_rel htr (aw := aw) ?_ ?_ _
    · exact ho.of_eq (by core_tac ho) rfl rfl rfl rfl
    · exact hs
  case closing.closing.succ n =>
    obtain ⟨rfl, rfl, rfl, hr⟩ := hmode
    refine stepClosing_rel ?_ ?_ _ _ _
    · exact ho.of_eq (by core_tac ho) rfl rfl rfl rfl
    · exact hr
  case discarding.discarding.succ n =>
    obtain ⟨rfl, hds, hr⟩ := hmode
    refine stepDiscarding_rel htr ?_ hds ?_ _
    · exact ho.of_eq (by core_tac ho) rfl rfl rfl rfl
    · exact hr
  case scheduling.scheduling.succ n =>
    obtain ⟨aw, hs⟩ := hmode
    refine stepScheduling_rel (aw := aw) ?_ ?_
    · exact ho.of_eq (by core_tac ho) rfl rfl rfl rfl
    · exact hs

end Flick.Bytecode
