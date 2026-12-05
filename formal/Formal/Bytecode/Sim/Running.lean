import Formal.Bytecode.Sim.Op

/-!
# The running frame

The memory frame's next instruction or exit and the instruction at the
bytecode frame's program counter are related by the translation, so one step
of each keeps the simulation relation.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem releaseFrameResources_outside' {s b : State} (ho : Outside p bp s b) {f g : Frame}
    (hv : g.vars = f.vars) (hi : g.iters = f.iters) (hvals : g.locals.map Prod.snd = f.locals.map Prod.snd) :
    Outside p bp (releaseFrameResources s f) (releaseFrameResources b g) := by
  obtain ⟨hc, hk, hf⟩ := ho
  have hb := core_eq_iff.mp hc
  refine ⟨?_, by simpa [releaseFrameResources] using hk, by simpa [releaseFrameResources] using hf⟩
  rw [hb]
  simp [releaseFrameResources, State.core, State.getVar, State.getIter, hv, hi, hvals]

theorem release_evidence_outside {s b : State} (ho : Outside p bp s b) {f g : Frame}
    (hv : g.vars = f.vars) (hi : g.iters = f.iters)
    (hvals : g.locals.map Prod.snd = f.locals.map Prod.snd) (e : Option OwnerId) :
    Outside p bp { releaseFrameResources s f with currentEvidence := e }
      { releaseFrameResources b g with currentEvidence := e } := by
  obtain ⟨hc, hk, hf⟩ := ho
  have hb := core_eq_iff.mp hc
  refine ⟨?_, by simpa [releaseFrameResources] using hk, by simpa [releaseFrameResources] using hf⟩
  rw [hb]
  simp [releaseFrameResources, State.core, State.getVar, State.getIter, hv, hi, hvals]

theorem LocalsRel.isEmpty {T : Tokens} {fl gl : List (Local × Val)} (h : LocalsRel T fl gl) :
    gl.isEmpty = fl.isEmpty := by
  have h1 := congrArg List.length h.1
  have h2 := congrArg List.length h.2.1
  simp only [List.length_map] at h1 h2
  cases fl <;> cases gl <;> simp only [List.length_nil, List.length_cons] at h1 h2 <;> simp <;> omega

theorem Fresh.sub {T T1 : Tokens} {next : Nat} (h : Fresh T next)
    (hsub : ∀ z ∈ T1.map Prod.snd, z ∈ T.map Prod.snd) (hnd : (T1.map Prod.snd).Nodup) :
    Fresh T1 next := ⟨hnd, fun z hz => h.2 z (hsub z hz)⟩

theorem Fresh.cons {T : Tokens} {next : Nat} (h : Fresh T next) (l : Local) :
    Fresh ((l, next) :: T) (next + 1) := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => Nat.lt_irrefl _ (h.2 _ hm), h.1⟩
  · intro z hz
    simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.2 z hz)

theorem Fresh.mono {T : Tokens} {next next' : Nat} (h : Fresh T next) (hle : next ≤ next') :
    Fresh T next' := ⟨h.1, fun z hz => Nat.lt_of_lt_of_le (h.2 z hz) hle⟩

theorem drop_getElem? {l : List Instr} {i : Nat} {ins : Instr} (h : l[i]? = some ins) :
    l.drop i = ins :: l.drop (i + 1) := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons hi]
  congr
  exact (List.getElem?_eq_some_iff.mp h).2

theorem drop_getElem?_none {l : List Instr} {i : Nat} (h : l[i]? = none) : l.drop i = [] := by
  simpa using List.getElem?_eq_none_iff.mp h

end Flick.Bytecode
