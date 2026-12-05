import Formal.Bytecode.Sim.OpsF

/-!
# Operations: loops, function boundaries, strict generators and `?`
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

/-- The operation consumes `args` and pushes a call. -/
syntax "callop_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| callop_tac) =>
    `(tactic| (
      simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
      obtain ⟨_, -, ⟨as, T2⟩, h1, h⟩ := htrans
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      take_tac h1
      simp only [stepInstr, stepOp, hf1, hg1]))

theorem op_functionBoundary (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {args : List Local}
    (htrans : transOp p (.functionBoundary code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.functionBoundary code args)) (stepInstr bp b g grest bi) := by
  callop_tac
  push_tac ({ s with frames := f1 :: rest }) ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB })
    (code) (vs) (.fnBoundary x) (.fnBoundary y)

theorem op_generateStrict (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {args : List Local}
    (htrans : transOp p (.generateStrict code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.generateStrict code args)) (stepInstr bp b g grest bi) := by
  callop_tac
  push_tac ({ s with frames := f1 :: rest }) ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB })
    (code) (vs) (.genStrict [] x) (.genStrict [] y)

theorem op_loop (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {id : Nat} {code : CodeId} {args : List Local}
    (htrans : transOp p (.loop_ id code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.loop_ id code args)) (stepInstr bp b g grest bi) := by
  callop_tac
  push_tac ({ s with heap := vs.foldl (fun acc v => acc.dupVal dropFuelConst v) s.heap, frames := f1 :: rest })
    ({ s with heap := vs.foldl (fun acc v => acc.dupVal dropFuelConst v) s.heap, frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB })
    (code) (vs) (.loop_ id code vs x) (.loop_ id code vs y)

theorem op_foreignCall {spec : Nat} {args : List Local} (htrans : transOp p (.foreignCall spec args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.foreignCall spec args)) (stepInstr bp b g grest bi) := by
  simp [transOp] at htrans

theorem boundary_sel : ∀ (d d' : Dest) (aw : Option (Local × Nat)), DestRel d d' aw →
    OptRel (fun a a' => aw = some (a, a')) (boundaryDest d) (boundaryDest d') := by
  intro d d' aw h
  cases d with
  | fnBoundary b =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some h rfl
      rfl
  | _ =>
      obtain ⟨-, rfl⟩ := h
      cases aw <;> simp [boundaryDest, Dest.rebind, OptRel]

theorem loop_sel (id : Nat) : ∀ (d d' : Dest) (aw : Option (Local × Nat)), DestRel d d' aw →
    OptRel (fun (a a' : CodeId × List Val × Local) => a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧
      aw = some (a.2.2, a'.2.2)) (loopDest id d) (loopDest id d') := by
  intro d d' aw h
  cases d with
  | loop_ lid code args b =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some h rfl
      simp only [loopDest, Dest.rebind]
      split <;> simp [OptRel]
  | _ =>
      obtain ⟨-, rfl⟩ := h
      cases aw <;> simp [loopDest, Dest.rebind, OptRel]

theorem op_unwrapOption (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {opt : Local}
    (htrans : transOp p (.unwrapOption opt) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.unwrapOption opt)) (stepInstr bp b g grest bi) := by
  take1_tac
  simp only [stepInstr, stepOp, hf1, hg1]
  cases v with
  | obj id =>
      simp only
      have hsp := splitAtDest_rel (p := p) (bp := bp) boundaryDest
        (fun a a' aw => aw = some (a, a')) boundary_sel hh
      split
      · simp only [ActRel]; rel_tac
      · cases hA : splitAtDest boundaryDest (f1 :: rest) <;>
          cases hB : splitAtDest boundaryDest (g1 :: grest) <;>
          simp only [hA, hB, OptRel] at hsp ⊢ <;> (try exact hsp.elim)
        · simp only [ActRel]; rel_tac
        · rename_i r r'
          obtain ⟨above, target, bb, below⟩ := r
          obtain ⟨above', target', bb', below'⟩ := r'
          obtain ⟨aw₁, aw₂, hseg, hft, hdt, rfl, hbelow⟩ := hsp
          simp only [ActRel]
          exact ⟨by simp [State.core], ⟨rfl, (Segment.snoc hseg hft hdt).discard, bb', rfl, hbelow⟩,
            by simpa using ho.2.1, by simpa using ho.2.2⟩
      · simp only [ActRel]; rel_tac
  | _ => simp only [ActRel]; rel_tac

theorem op_loopExit (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {id : Nat} {val : Option Local}
    (htrans : transOp p (.loopExit id val) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.loopExit id val)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨so, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  take_tac (takeOpt_toks h1)
  simp only [stepInstr, stepOp, hf1, hg1]
  have hsp := splitAtDest_rel (p := p) (bp := bp) (loopDest id) _ (loop_sel id) hh
  cases hA : splitAtDest (loopDest id) (f1 :: rest) <;>
    cases hB : splitAtDest (loopDest id) (g1 :: grest) <;>
    simp only [hA, hB, OptRel] at hsp ⊢ <;> (try exact hsp.elim)
  · simp only [ActRel]; rel_tac
  · rename_i r r'
    obtain ⟨above, target, ⟨code, args, bb⟩, below⟩ := r
    obtain ⟨above', target', ⟨code', args', bb'⟩, below'⟩ := r'
    obtain ⟨aw₁, aw₂, hseg, hft, hdt, ⟨rfl, rfl, rfl⟩, hbelow⟩ := hsp
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [ActRel]
    · refine ⟨by simp [State.core], ⟨rfl, ?_, bb', rfl, hbelow⟩, by simpa using ho.2.1,
        by simpa using ho.2.2⟩
      exact (Segment.snoc (f := { target with dest := .top }) (g := { target' with dest := .top })
        (aw₂ := none) hseg hft ⟨rfl, rfl⟩).discard
    · exact ⟨by simp [State.core], ⟨rfl, (Segment.snoc hseg hft hdt).discard, bb', rfl, hbelow⟩,
        by simpa using ho.2.1, by simpa using ho.2.2⟩
    · refine ⟨by simp [State.core], ⟨rfl, ?_, bb', rfl, hbelow⟩, by simpa using ho.2.1,
        by simpa using ho.2.2⟩
      exact (Segment.snoc (f := { target with dest := .top }) (g := { target' with dest := .top })
        (aw₂ := none) hseg hft ⟨rfl, rfl⟩).discard

end Flick.Bytecode
