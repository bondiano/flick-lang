import Formal.Bytecode.Sim.OpsD

/-!
# Operations: dictionaries, records, loops and generators
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

@[simp] theorem DictEntry.ofSlot_local (s : Nat) (getter : Bool) :
    (DictEntry.ofSlot s getter).local = s := by
  cases getter <;> rfl

@[simp] theorem DictEntry.ofSlot_isGetter (s : Nat) (getter : Bool) :
    (DictEntry.ofSlot s getter).isGetter = getter := by
  cases getter <;> rfl

theorem dict_built : ∀ (entries : List (Nat × DictEntry)) (ss : List Nat) (vs : List Val),
    ss.length = entries.length →
      (((entries.zip ss).map fun es => (es.1.1, DictEntry.ofSlot es.2 es.1.2.isGetter)).zip vs).map
          (fun ev => (ev.1.1, ev.1.2.isGetter, ev.2)) =
        (entries.zip vs).map fun ev => (ev.1.1, ev.1.2.isGetter, ev.2)
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | e :: es, s :: ss, [], _ => by simp
  | e :: es, s :: ss, v :: vs, h => by
      simp only [List.zip_cons_cons, List.map_cons, DictEntry.ofSlot_isGetter, List.cons.injEq,
        true_and]
      exact dict_built es ss vs (by simpa using h)

theorem dict_locals (entries : List (Nat × DictEntry)) (ss : List Nat)
    (h : ss.length = entries.length) :
    (((entries.zip ss).map fun es => (es.1.1, DictEntry.ofSlot es.2 es.1.2.isGetter)).map
      fun e => e.2.local) = ss := by
  simp only [List.map_map, Function.comp_def, DictEntry.ofSlot_local]
  rw [show (fun x : (Nat × DictEntry) × Nat => x.2) = Prod.snd from rfl, List.map_snd_zip]
  simp [h]

theorem op_dictionary (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {entries : List (Nat × DictEntry)}
    (htrans : transOp p (.dictionary entries) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.dictionary entries)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨ss, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hlen : ss.length = entries.length := by simpa using takeToks_length h1
  take_tac h1
  have hss : (entries.zip ss).map (fun x => x.2) = ss := by
    rw [show (fun x : (Nat × DictEntry) × Nat => x.2) = Prod.snd from rfl, List.map_snd_zip]
    simp [hlen]
  simp only [stepInstr, stepOp, List.map_map, Function.comp_def, DictEntry.ofSlot_local, hss, hf1,
    hg1, dict_built entries ss vs hlen, ActRel, Heap.alloc]
  rel_tac

theorem op_recoveryResult (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {sel : Option Local}
    (htrans : transOp p (.recoveryResult sel) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.recoveryResult sel)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨so, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases sel with
  | none =>
      simp only [takeOpt, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hh := hc.hole_same
      op_setup
      simp only [stepInstr, stepOp, ActRel, Heap.alloc]
      rel_tac
  | some l =>
      simp only [takeOpt, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h1
      obtain ⟨⟨sl, T3⟩, h2, h⟩ := h1
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocal_rel h2 hc.locals hc.nodup
      have hh := hc.hole hl1 hnd1 hsub1 hfe hge
      clear hfe hge
      op_setup
      simp only [stepInstr, stepOp, hf1, hg1, ActRel, Heap.alloc]
      rel_tac

theorem op_varSet (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {var val : Local}
    (htrans : transOp p (.varSet var val) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.varSet var val)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨sv, T2⟩, h1, ⟨sx, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  take_tac (takeToks_cons h1 (takeToks_cons h2 (rfl : takeToks _ [] = .ok ([], _))))
  simp only [stepInstr, stepOp, hf1, hg1, State.getVar]
  rcases vs with _ | ⟨a, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩
  · simp only [ActRel]; rel_tac
  · simp only [ActRel]; rel_tac
  · cases a <;> (try simp only) <;> (repeat' split) <;> simp only [ActRel] <;> rel_tac
  · simp only [ActRel]; rel_tac

theorem op_reuseRecord (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {fields : List (Nat × Local)}
    (htrans : transOp p (.reuseRecord obj fields) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.reuseRecord obj fields)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨so, T2⟩, h1, ⟨fs, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨ss, h3, hsnd, hfst⟩ := takeFields_ok h2
  take_tac (takeToks_cons h1 h3)
  simp only [stepInstr, stepOp, stepReuseRecord, hsnd, hfst, hf1, hg1]
  rcases vs with _ | ⟨cand, vs⟩
  · simp only [ActRel]; rel_tac
  · simp only
    repeat' split
    all_goals simp only [ActRel, Heap.alloc]
    all_goals rel_tac

theorem op_generateLazy (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {caps : List Local}
    {limit : Option Local} {sync : Bool}
    (htrans : transOp p (.generateLazy code caps limit sync) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.generateLazy code caps limit sync))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨cs, T2⟩, h1, ⟨lo, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hlen := takeToks_length h1
  take_tac (takeToks_append h1 (takeOpt_toks h2))
  simp only [stepInstr, stepOp, hf1, hg1, hlen, ActRel, Heap.alloc]
  rel_tac

end Flick.Bytecode
