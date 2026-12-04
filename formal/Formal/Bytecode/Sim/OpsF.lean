import Formal.Bytecode.Sim.OpsE

/-!
# Operations: handlers and effects
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

@[simp] theorem HandlerOp.withFn_install (o : HandlerOp) (s : Nat) (v : Val) :
    (o.withFn s).install v = o.install v := rfl

theorem withFn_fnLocal : ∀ (ops : List HandlerOp) (fs : List Nat), fs.length = ops.length →
    (ops.zipWith HandlerOp.withFn fs).map HandlerOp.fnLocal = fs
  | [], [], _ => rfl
  | o :: ops, s :: fs, h => by
      simp only [List.zipWith_cons_cons, List.map_cons]
      exact congrArg _ (withFn_fnLocal ops fs (by simpa using h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem withFn_length (ops : List HandlerOp) (fs : List Nat) (h : fs.length = ops.length) :
    (ops.zipWith HandlerOp.withFn fs).length = ops.length := by
  simp [h]

theorem withFn_install : ∀ (ops : List HandlerOp) (fs : List Nat) (vs : List Val),
    ((ops.zipWith HandlerOp.withFn fs).zip vs).map (fun sv => sv.1.install sv.2) =
      ((ops.zip vs).map fun sv => sv.1.install sv.2) ∨ fs.length ≠ ops.length
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | o :: ops, s :: fs, v :: vs => by
      rcases withFn_install ops fs vs with h | h
      · left; simp [h]
      · right; simpa using h

theorem takeOpt_isSome {T T' : Tokens} {o : Option Local} {so : Option Nat}
    (h : takeOpt T o = .ok (so, T')) : so.isSome = o.isSome := by
  cases o with
  | none =>
      simp only [takeOpt, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
  | some l =>
      simp only [takeOpt, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨sl, T2⟩, -, h⟩ := h
      simp only [Prod.mk.injEq] at h
      rw [← h.1]; rfl

theorem op_handle (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {body : Local} {effects : List HandlerEffect}
    {ret errors : Option Local}
    (htrans : transOp p (.handle body effects ret errors) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.handle body effects ret errors))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sb, T2⟩, h1, ⟨fs, T3⟩, h2, ⟨r, T4⟩, h3, ⟨e, T5⟩, h4, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hfl : fs.length = (effects.flatMap HandlerEffect.ops).length := by
    simpa using takeToks_length h2
  have hr := takeOpt_isSome h3
  have he := takeOpt_isSome h4
  have hops : effects.flatMap (fun e => e.ops.map HandlerOp.fnLocal) =
      (effects.flatMap HandlerEffect.ops).map HandlerOp.fnLocal := by
    simp [List.map_flatMap]
  take_tac (takeToks_append (takeToks_append (takeToks_cons h1 h2) (takeOpt_toks h3))
    (takeOpt_toks h4))
  simp only [stepInstr, stepOp, stepHandle, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    withFn_fnLocal _ fs hfl, withFn_length _ fs hfl, hops, hf1, hg1, hr, he]
  rcases vs with _ | ⟨bodyVal, restVals⟩
  · simp only [ActRel]; rel_tac
  · simp only [ActRel]
    rcases withFn_install (effects.flatMap HandlerEffect.ops) fs
        (restVals.take (effects.flatMap HandlerEffect.ops).length) with hi | hi
    · rw [hi]
      refine applyClosureVal_rel htr ?_ ?_ (aw := some (x, y)) (d := .handle _ x) (d' := .handle _ y)
        ⟨rfl, rfl⟩ _ _
      · exact ⟨by simp [State.core], by simpa using ho.2.1, by simpa using ho.2.2⟩
      · exact hh
    · exact absurd hfl hi

theorem findHandlerFrame_dest {s : State} {effect op : Nat} :
    ∀ {above frames : List Frame} {r : List Frame × Frame × List Frame × Activation × InstalledOp},
      findHandlerFrame s effect op above frames = some r → ∃ act hb, r.2.1.dest = .handle act hb
  | _, [], _, h => by simp [findHandlerFrame] at h
  | above, f :: fs, r, h => by
      unfold findHandlerFrame at h
      revert h
      cases hd : f.dest with
      | handle act hb =>
          simp only
          cases s.getAct act with
          | none => exact findHandlerFrame_dest
          | some a =>
              simp only
              cases a.ops.find? (fun o => o.effect == effect && o.name == op) with
              | none => exact findHandlerFrame_dest
              | some iop =>
                  intro h; simp only [Option.some.injEq] at h; subst h; exact ⟨act, hb, hd⟩
      | _ => exact findHandlerFrame_dest

theorem op_perform (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {effect op : Nat} {dicts args : List Local}
    (htrans : transOp p (.perform effect op dicts args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.perform effect op dicts args))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨ds, T2⟩, h1, ⟨as, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  take_tac (takeToks_append h1 h2)
  simp only [stepInstr, stepOp, stepPerform, hf1, hg1]
  have hfr := findHandlerFrame_rel (p := p) (bp := bp) (s := { s with frames := f :: rest })
    (b := { s with frames := g :: grest, mode := .running, continuations := CB, fibers := FIB })
    rfl effect op (aw₀ := some (x, y)) (above := []) (above' := []) rfl hh
  cases hA : findHandlerFrame { s with frames := f :: rest } effect op [] (f1 :: rest) <;>
    cases hB : findHandlerFrame { s with frames := g :: grest, mode := .running, continuations := CB, fibers := FIB } effect op [] (g1 :: grest) <;>
    simp only [hA, hB, OptRel] at hfr ⊢ <;> (try exact hfr.elim)
  · simp only [ActRel]; rel_tac
  · rename_i r r'
    obtain ⟨above, hF, below, act, iop⟩ := r
    obtain ⟨above', hF', below', act', iop'⟩ := r'
    obtain ⟨hai, aw₁, aw₂, hseg, hfF, hdF, hbelow⟩ := hfr
    simp only [Prod.mk.injEq] at hai
    obtain ⟨rfl, rfl⟩ := hai
    obtain ⟨a, hb, hdest⟩ := findHandlerFrame_dest hA
    obtain ⟨hb', hdest', rfl⟩ := (destRel_handle hdF).1 a hb hdest
    simp only at hdest hdest'
    simp only [hdest, hdest']
    have hcap : StackRel p bp (some (x, y)) (above ++ [hF]) (above' ++ [hF']) := by
      simpa using Segment.stack (Segment.snoc hseg hfF hdF) (ys := []) (ys' := []) trivial
    cases iop.cls with
    | tail => simp only [ActRel]; rel_tac
    | abort =>
        simp only [ActRel]
        refine ⟨by simp [State.core, State.removeAct], ⟨rfl, hcap.discard, hb', rfl, hbelow⟩,
          by simpa [State.removeAct] using ho.2.1, by simpa [State.removeAct] using ho.2.2⟩
    | control =>
        simp only [ActRel]
        refine applyClosureVal_rel htr ?_ hbelow (d := .discontinue _ hb) (d' := .discontinue _ hb')
          ⟨rfl, rfl⟩ _ _
        refine ⟨by simp [State.core, State.setCont], ?_, by simpa [State.setCont] using ho.2.2⟩
        exact setCont_rel (s := { s with heap := _ }) (b := { s with heap := _, frames := _, mode := .running, continuations := CB, fibers := FIB }) ho.2.1 _
          ⟨rfl, hcap, a, hb, by simp [hdest]⟩

end Flick.Bytecode
