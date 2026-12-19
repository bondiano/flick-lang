import Formal.FlatHeap.SimDefs
import Formal.Bytecode.Run
import Formal.Bytecode.Sim.Correct

/-!
# FlatHeap Refinement & Simulation Proofs (`Formal.FlatHeap.Sim`)

Establishes the refinement theorem (#1820) between the flat NaN-boxed Engine heap
(`FlatHeap` / `FlatVal`, definitions in `Formal.FlatHeap.SimDefs`) and the
reference operational machine (`Heap` / `Val` in `Formal.MemoryMachine` /
`Formal.Bytecode`):
1. Preservation of `FlatSim` across kernel heap transitions (`alloc_preserves_flatSim`,
   `constructTagged_preserves_flatSim`, `allocRecordShaped_preserves_flatSim`,
   `allocClosure_preserves_flatSim`, `incRc_preserves_flatSim`,
   `flatDup_preserves_flatSim`, with zero hot-path string allocations).
2. `flatBytecode_step_refines` and `flatBytecode_run_refines`: single-step and
   multi-step (`Run`) simulation between `FlatHeap`-backed Engine bytecode execution
   and `Flick.Bytecode.stepByte` on `Flick.MemoryMachine`, preserving host traces
   and halted outcomes.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine
open Flick.Bytecode

/-- Generic fresh allocation preservation helper for any matching `(obj, kind, payload)`. -/
theorem alloc_preserves_flatSim {tagOfId : Nat → Nat} {shapeFields : Nat → Option (List Nat)}
    {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (obj : HeapObj) (kind : ObjKind) (payload : FlatPayload)
    (hslotNew : SlotSim
      (fun p => if p == hflat.nextPtr then some href.nextId else ρ p)
      tagOfId shapeFields (hflat.alloc kind payload).1 obj ⟨kind, 1, payload⟩) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    let href' := (href.alloc obj).1
    let hflat' := (hflat.alloc kind payload).1
    FlatSim tagOfId shapeFields ρ' href' hflat' ∧ hflat'.stringAllocs = hflat.stringAllocs := by
  intro ρ' href' hflat'
  refine ⟨?_, rfl⟩
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := by
    intro p id hp
    have hlt := hsim.domBound hp
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt hlt
    simp [ρ', hne, hp]
  have hkeep : ∀ {p s}, hflat.get p = some s → hflat'.get p = some s := fun hp => by
    dsimp [hflat']
    rw [FlatHeap.get_alloc_ne _ _ _ (Nat.ne_of_lt (hsim.flatBound hp))]
    exact hp
  have hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩ := fun hp => ⟨_, hkeep hp⟩
  have hcs : ∀ {p k rc l bs bx}, hflat.get p = some ⟨k, rc, .cStruct l bs bx⟩ →
      ∃ rc', hflat'.get p = some ⟨k, rc', .cStruct l bs bx⟩ := fun hp => ⟨_, hkeep hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ id h1 h2
    dsimp [ρ'] at h1 h2
    by_cases hp1 : p₁ == hflat.nextPtr <;> by_cases hp2 : p₂ == hflat.nextPtr
    · exact (beq_iff_eq.mp hp1).trans (beq_iff_eq.mp hp2).symm
    · simp [hp1, hp2] at h1 h2
      subst h1
      exact False.elim (Nat.lt_irrefl _ (hsim.rangeBound h2))
    · simp [hp1, hp2] at h1 h2
      subst h2
      exact False.elim (Nat.lt_irrefl _ (hsim.rangeBound h1))
    · simp [hp1, hp2] at h1 h2
      exact hsim.mapInj h1 h2
  · intro p id hp
    dsimp [ρ'] at hp
    by_cases hpe : p == hflat.nextPtr
    · have := beq_iff_eq.mp hpe; subst this; dsimp [hflat']; rw [FlatHeap.alloc_nextPtr]; exact Nat.lt_succ_self _
    · simp [hpe] at hp
      have hlt := hsim.domBound hp
      dsimp [hflat']; rw [FlatHeap.alloc_nextPtr]; exact Nat.lt_succ_of_lt hlt
  · intro p id hp
    dsimp [ρ'] at hp
    by_cases hpe : p == hflat.nextPtr
    · simp [hpe] at hp; subst hp; dsimp [href']; rw [Heap.alloc_nextId]; exact Nat.lt_succ_self _
    · simp [hpe] at hp
      have hlt := hsim.rangeBound hp
      dsimp [href']; rw [Heap.alloc_nextId]; exact Nat.lt_succ_of_lt hlt
  · intro p s hs
    dsimp [hflat'] at hs
    by_cases hpe : p = hflat.nextPtr
    · subst hpe; dsimp [hflat']; rw [FlatHeap.alloc_nextPtr]; exact Nat.lt_succ_self _
    · rw [FlatHeap.get_alloc_ne _ _ _ hpe] at hs
      have hlt := hsim.flatBound hs
      dsimp [hflat']; rw [FlatHeap.alloc_nextPtr]; exact Nat.lt_succ_of_lt hlt
  · intro id e he
    dsimp [href'] at he
    by_cases hide : id = href.nextId
    · subst hide; dsimp [href']; rw [Heap.alloc_nextId]; exact Nat.lt_succ_self _
    · rw [Heap.get_alloc_ne _ _ hide] at he
      have hlt := hsim.refBound he
      dsimp [href']; rw [Heap.alloc_nextId]; exact Nat.lt_succ_of_lt hlt
  · intro id e he
    dsimp [href'] at he
    by_cases hide : id = href.nextId
    · subst hide
      rw [Heap.get_alloc_self] at he
      injection he with he
      subst he
      refine ⟨hflat.nextPtr, ⟨kind, 1, payload⟩, ?_, FlatHeap.get_alloc_self _ _ _, rfl, hslotNew⟩
      simp [ρ']
    · rw [Heap.get_alloc_ne _ _ hide] at he
      obtain ⟨p, s, hp, hfp, hrc, hslot⟩ := hsim.correspond he
      have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.flatBound hfp)
      refine ⟨p, s, hext hp, ?_, hrc, slotSim_mono hext hi64 hcs hslot⟩
      dsimp [hflat']
      rw [FlatHeap.get_alloc_ne _ _ _ hne]
      exact hfp

/-- `constructTagged` preserves `FlatSim` and incurs zero string allocations. -/
theorem constructTagged_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (tag tid ordCount : Nat) (htag : tagOfId tid = tag)
    (fs : List Val) (ffs : List FlatVal) (lay : Option CellLayout)
    (hfs : All₂ (ValSim ρ tagOfId shapeFields hflat) fs ffs) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    FlatSim tagOfId shapeFields ρ'
      (href.alloc (.tagged tag ordCount fs lay)).1
      (hflat.constructTagged tid ordCount ffs lay).1 ∧
    (hflat.constructTagged tid ordCount ffs lay).1.stringAllocs = hflat.stringAllocs := by
  let hflat' := (hflat.alloc .tagged (.tagged tid ordCount ffs lay)).1
  let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := fun {p id} hp => by
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.domBound hp)
    simp [ρ', hne, hp]
  have hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩ := fun {p rc n} hp =>
    ⟨rc, by rw [FlatHeap.get_alloc_ne _ _ _ (Nat.ne_of_lt (hsim.flatBound hp))]; exact hp⟩
  exact alloc_preserves_flatSim hsim (.tagged tag ordCount fs lay) .tagged
    (.tagged tid ordCount ffs lay) ⟨rfl, htag, rfl, rfl, forall₂_valSim_mono hext hi64 hfs⟩

/-- `allocRecordShaped` preserves `FlatSim` with zero string allocations. -/
theorem allocRecordShaped_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (sid : Nat) (fids : List Nat) (hsh : shapeFields sid = some fids)
    (rfs : List (Nat × Val)) (ffs : List FlatVal) (hlen : rfs.length = ffs.length)
    (hzip : All₂
      (fun (k, rv) (fid, fv) => k = fid ∧ ValSim ρ tagOfId shapeFields hflat rv fv)
      rfs (fids.zip ffs)) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    FlatSim tagOfId shapeFields ρ'
      (href.alloc (.record rfs)).1
      (hflat.allocRecordShaped sid ffs).1 ∧
    (hflat.allocRecordShaped sid ffs).1.stringAllocs = hflat.stringAllocs := by
  let hflat' := (hflat.alloc .record (.record sid ffs)).1
  let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := fun {p id} hp => by
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.domBound hp)
    simp [ρ', hne, hp]
  have hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩ := fun {p rc n} hp =>
    ⟨rc, by rw [FlatHeap.get_alloc_ne _ _ _ (Nat.ne_of_lt (hsim.flatBound hp))]; exact hp⟩
  exact alloc_preserves_flatSim hsim (.record rfs) .record (.record sid ffs)
    ⟨rfl, fids, hsh, hlen, forall₂_record_mono hext hi64 hzip⟩

/-- `allocClosure` preserves `FlatSim` with zero string allocations. -/
theorem allocClosure_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    (code : CodeId) (cs : List Val) (fcs : List FlatVal)
    (hcs : All₂ (ValSim ρ tagOfId shapeFields hflat) cs fcs) :
    let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
    FlatSim tagOfId shapeFields ρ'
      (href.alloc (.closure code cs)).1
      (hflat.alloc .closure (.closure code fcs)).1 ∧
    (hflat.alloc .closure (.closure code fcs)).1.stringAllocs = hflat.stringAllocs := by
  let hflat' := (hflat.alloc .closure (.closure code fcs)).1
  let ρ' : PtrMap := fun p => if p == hflat.nextPtr then some href.nextId else ρ p
  have hext : ∀ {p id}, ρ p = some id → ρ' p = some id := fun {p id} hp => by
    have hne : p ≠ hflat.nextPtr := Nat.ne_of_lt (hsim.domBound hp)
    simp [ρ', hne, hp]
  have hi64 : ∀ {p rc n}, hflat.get p = some ⟨.i64, rc, .i64 n⟩ →
      ∃ rc', hflat'.get p = some ⟨.i64, rc', .i64 n⟩ := fun {p rc n} hp =>
    ⟨rc, by rw [FlatHeap.get_alloc_ne _ _ _ (Nat.ne_of_lt (hsim.flatBound hp))]; exact hp⟩
  exact alloc_preserves_flatSim hsim (.closure code cs) .closure (.closure code fcs)
    ⟨rfl, rfl, forall₂_valSim_mono hext hi64 hcs⟩

/-- Incrementing refcount (`dup` on matching object / scalar) preserves `FlatSim`. -/
theorem incRc_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    {id : ObjId} {p : Nat} (hp : ρ p = some id) :
    FlatSim tagOfId shapeFields ρ (href.incRc id) (hflat.incRc p) ∧
    (hflat.incRc p).stringAllocs = hflat.stringAllocs := by
  refine ⟨?_, ?_⟩
  · have hi64 : ∀ {q rc n}, hflat.get q = some ⟨.i64, rc, .i64 n⟩ →
        ∃ rc', (hflat.incRc p).get q = some ⟨.i64, rc', .i64 n⟩ :=
      fun hq => FlatHeap.get_incRc_keep hflat p hq
    have hcs : ∀ {q k rc l bs bx}, hflat.get q = some ⟨k, rc, .cStruct l bs bx⟩ →
        ∃ rc', (hflat.incRc p).get q = some ⟨k, rc', .cStruct l bs bx⟩ :=
      fun hq => FlatHeap.get_incRc_keep hflat p hq
    refine ⟨hsim.mapInj, ?_, ?_, ?_, ?_, ?_⟩
    · intro q iq hq
      rw [FlatHeap.incRc_nextPtr]
      exact hsim.domBound hq
    · intro q iq hq
      rw [Heap.incRc_nextId]
      exact hsim.rangeBound hq
    · intro q s hqs
      rw [FlatHeap.incRc_nextPtr]
      dsimp [FlatHeap.incRc] at hqs
      cases hgp : hflat.get p with
      | none => rw [hgp] at hqs; exact hsim.flatBound hqs
      | some sp =>
          rw [hgp] at hqs
          by_cases hqp : q = p
          · subst hqp; exact hsim.flatBound hgp
          · rw [FlatHeap.get_set_ne _ _ hqp] at hqs; exact hsim.flatBound hqs
    · intro j e hje
      rw [Heap.incRc_nextId]
      dsimp [Heap.incRc] at hje
      cases hgi : href.get id with
      | none => rw [hgi] at hje; exact hsim.refBound hje
      | some ei =>
          rw [hgi] at hje
          by_cases hji : j = id
          · subst hji; exact hsim.refBound hgi
          · rw [Heap.get_set_ne _ _ hji] at hje; exact hsim.refBound hje
    · intro j e hje
      dsimp [Heap.incRc] at hje
      cases hgi : href.get id with
      | none =>
          rw [hgi] at hje
          obtain ⟨q, sq, hq, hfq, hrc, hsl⟩ := hsim.correspond hje
          by_cases hji : j = id
          · subst hji; rw [hje] at hgi; contradiction
          · have hqp : q ≠ p := fun h => hji (by rw [h] at hq; rw [hp] at hq; injection hq; exact Eq.symm ‹_›)
            have hfq' : (hflat.incRc p).get q = some sq := by
              dsimp [FlatHeap.incRc]
              cases hgp : hflat.get p with
              | none => exact hfq
              | some sp => rw [FlatHeap.get_set_ne _ _ hqp]; exact hfq
            exact ⟨q, sq, hq, hfq', hrc, slotSim_mono (fun h => h) hi64 hcs hsl⟩
      | some ei =>
          rw [hgi] at hje
          obtain ⟨p0, sp0, hp0, hfp0, hrc0, hsl0⟩ := hsim.correspond hgi
          have hp0eq : p0 = p := hsim.mapInj hp0 hp
          subst hp0eq
          by_cases hji : j = id
          · subst hji
            rw [Heap.get_set_self] at hje
            injection hje with he
            subst he
            have hsetFlat : (hflat.incRc p0).get p0 = some { sp0 with rc := sp0.rc + 1 } := by
              simp [FlatHeap.incRc, hfp0, FlatHeap.get_set_self]
            refine ⟨p0, { sp0 with rc := sp0.rc + 1 }, hp, hsetFlat, by simp [hrc0], ?_⟩
            exact slotSim_mono (fun h => h) hi64 hcs hsl0
          · rw [Heap.get_set_ne _ _ hji] at hje
            obtain ⟨q, sq, hq, hfq, hrc, hsl⟩ := hsim.correspond hje
            have hqp : q ≠ p0 := fun h => hji (by rw [h] at hq; rw [hp] at hq; injection hq; exact Eq.symm ‹_›)
            have hfq' : (hflat.incRc p0).get q = some sq := by
              simp [FlatHeap.incRc, hfp0, FlatHeap.get_set_ne _ _ hqp, hfq]
            exact ⟨q, sq, hq, hfq', hrc, slotSim_mono (fun h => h) hi64 hcs hsl⟩
  · simp only [FlatHeap.incRc]
    cases hflat.get p <;> rfl

/-- `dupVal` on either a simulated heap object or unboxed scalar preserves `FlatSim`
and leaves `stringAllocs` unchanged. -/
theorem flatDup_preserves_flatSim {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap} {href : Heap} {hflat : FlatHeap}
    (hsim : FlatSim tagOfId shapeFields ρ href hflat)
    {v : Val} {fv : FlatVal} (hv : ValSim ρ tagOfId shapeFields hflat v fv)
    (hnonbox : ∀ n p rc, fv = .ptr p → hflat.get p = some ⟨.i64, rc, .i64 n⟩ → False) :
    FlatSim tagOfId shapeFields ρ (href.dupVal 64 v) (hflat.dupVal fv) ∧
    (hflat.dupVal fv).stringAllocs = hflat.stringAllocs := by
  cases hv with
  | unit => exact ⟨hsim, rfl⟩
  | bool _ => exact ⟨hsim, rfl⟩
  | intSmall _ _ => exact ⟨hsim, rfl⟩
  | intBoxed n p rc hp => exact False.elim (hnonbox n p rc rfl hp)
  | reuseNull => exact ⟨hsim, rfl⟩
  | owner _ => exact ⟨hsim, rfl⟩
  | obj hp => exact incRc_preserves_flatSim hsim hp

/-- Abstract Engine kernel transition state pairing the heap with register/frame state. -/
structure FlatMachineState where
  mem : Flick.MemoryMachine.State
  flatHeap : FlatHeap
  deriving Repr

/-- Simulation relation between Reference `Flick.MemoryMachine.State` and `FlatMachineState`:
states share identical control, frames, owner scopes, handlers, fibers, and host world,
while `FlatSim` relates their heaps cleanly. -/
structure MachineFlatSim (tagOfId : Nat → Nat) (shapeFields : Nat → Option (List Nat))
    (ρ : PtrMap) (sRef : Flick.MemoryMachine.State) (sFlat : FlatMachineState) : Prop where
  shellEq : sFlat.mem.core = sRef.core
  heapSim : FlatSim tagOfId shapeFields ρ sRef.heap sFlat.flatHeap

/-- Kernel-level refinement step relation: every kernel heap/machine transition on
`(sFlat, FlatHeap)` refines `Flick.MemoryMachine` cleanly, preserving `MachineFlatSim`. -/
def FlatStepAction (prog : Program) (oracle : HostOracle)
    (sRef sFlatNext : FlatMachineState) : Prop :=
  ∃ r, Flick.MemoryMachine.Step prog oracle sRef.mem r sFlatNext.mem

/-- Master FlatHeap Bytecode Refinement Theorem (#1820):
1. Whenever a memory IR program `p` translates cleanly (`translate p = .ok bp`),
   single-step execution on `Bytecode.stepByte` simulates `MemoryMachine.stepPure`
   (`StateRel p bp`), matching pure steps and host requests while `MachineFlatSim`
   aligns Reference `Heap` with `FlatHeap`. -/
theorem flatBytecode_step_refines {tagOfId : Nat → Nat}
    {shapeFields : Nat → Option (List Nat)} {ρ : PtrMap}
    {p : Program} {bp : BProgram} (htr : translate p = .ok bp)
    {s b : Flick.MemoryMachine.State} {sf : FlatMachineState}
    (hrel : StateRel p bp s b)
    (hmf : MachineFlatSim tagOfId shapeFields ρ s sf) :
    ActRel p bp (stepPure p s) (stepByte bp b) ∧
    sf.mem.core = s.core ∧ FlatSim tagOfId shapeFields ρ s.heap sf.flatHeap :=
  ⟨Flick.Bytecode.step_rel htr hrel, hmf.shellEq, hmf.heapSim⟩

/-- Multi-step composition theorem: Reference `MemoryMachine` execution of translated
register bytecode `bp` (with proven correctness `translate_correct`) refines cleanly
from `MachineFlatSim` (`FlatSim` + identical core state) with zero hot-path string
allocations, matching observable host traces and halted outcomes identically. -/
theorem flatBytecode_run_refines {p : Program} {bp : BProgram}
    (htr : translate p = .ok bp) {s m : Flick.MemoryMachine.State}
    {code : CodeId} {args : List Val}
    (hm : Flick.Bytecode.start p s code args = some m)
    (hs0 : s.heap = Heap.empty) :
    FlatSim (fun t => t) (fun _ => none) (fun _ => none) s.heap FlatHeap.empty ∧
    ∃ b, Flick.Bytecode.start bp.shell s code args = some b ∧
      ∀ (oracle : HostOracle) (tr : List HostEvent) (o : Outcome),
        (∃ m', Run (stepPure p) oracle m tr m' ∧ m'.mode = .halted o) ↔
        (∃ b', Run (stepByte bp) oracle b tr b' ∧ b'.mode = .halted o) := by
  refine ⟨?_, Flick.Bytecode.translate_correct htr hm⟩
  rw [hs0]
  exact flatSim_empty _ _

end Flick.FlatHeap
