import Formal.Bytecode.Sim.OpCtx

/-!
# Operations: values, data and calls
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram} {s b : State} {f g : Frame} {rest grest : List Frame}
  {T T1 : Tokens} {x : Local} {y site site' : Nat} {bi : BInstr}

theorem op_literal (_htr : translate p = .ok bp) (hc : OpCtx p bp s b f g rest grest T T1 x y)
    {v : LitVal} (htrans : transOp p (.literal v) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.literal v)) (stepInstr bp b g grest bi) := by
  simp only [transOp, Except.ok.injEq, Prod.mk.injEq] at htrans
  obtain ⟨rfl, rfl, rfl⟩ := htrans
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, ActRel]
  rel_tac

theorem op_constructWithDicts (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {tag : Nat} {fields dicts : List Local}
    {rep : ValueRep} {layout : Option CellLayout}
    (htrans : transOp p (.constructWithDicts tag fields dicts rep layout) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.constructWithDicts tag fields dicts rep layout))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨fs, T2⟩, h1, ⟨ds, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_append h1 h2) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  show ActRel p bp (stepConstruct _ f rest x _ tag fields dicts rep layout)
    (stepConstruct _ g grest y _ tag fs ds rep layout)
  have hlen := takeToks_length h1
  simp only [stepConstruct, hf1, hg1, hlen]
  cases rep <;> simp only [ActRel, Heap.alloc] <;> rel_tac

theorem op_construct (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {tag : Nat} {fields : List Local}
    {rep : ValueRep} {layout : Option CellLayout}
    (htrans : transOp p (.construct tag fields rep layout) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.construct tag fields rep layout))
      (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨fs, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_append h1 (rfl : takeToks _ [] = .ok ([], _))) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  show ActRel p bp (stepConstruct _ f rest x _ tag fields [] rep layout)
    (stepConstruct _ g grest y _ tag fs [] rep layout)
  have hlen := takeToks_length h1
  simp only [stepConstruct, hf1, hg1, hlen]
  cases rep <;> simp only [ActRel, Heap.alloc] <;> rel_tac

theorem op_closure (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {caps : List Local}
    (htrans : transOp p (.closure code caps) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.closure code caps)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨cs, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocals_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1, ActRel, Heap.alloc]
  rel_tac

theorem op_call (htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {args : List Local}
    (htrans : transOp p (.call code args) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.call code args)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨as, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocals_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1]
  push_tac ({ s with frames := f1 :: rest })
    ({ s with frames := g1 :: grest, mode := .running, continuations := CB, fibers := FIB })
    (code) (vs) (.bind x) (.bind y)

theorem op_task (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {code : CodeId} {caps : List Local}
    (htrans : transOp p (.task code caps) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.task code caps)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨_, -, ⟨cs, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocals_rel h1 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hf1, hg1, ActRel, Heap.alloc]
  rel_tac

theorem op_project (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {field : Nat} {rep : ValueRep}
    (htrans : transOp p (.project obj field rep) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.project obj field rep)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨so, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, hv, hv'⟩ := getLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, stepProject, hv, hv']
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_record (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {fields : List (Nat × Local)}
    {rep : ValueRep}
    (htrans : transOp p (.record fields rep) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.record fields rep)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨fs, T2⟩, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨ss, h2, hsnd, hfst⟩ := takeFields_ok h1
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ := takeLocals_rel h2 hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, hsnd, hfst, hf1, hg1, ActRel, Heap.alloc]
  rel_tac

theorem op_field (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {label : Nat}
    (htrans : transOp p (.field obj label) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.field obj label)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨so, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, hv, hv'⟩ := getLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, stepField, hv, hv']
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_fieldSlot (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {label slot : Nat}
    (htrans : transOp p (.fieldSlot obj label slot) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.fieldSlot obj label slot)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨so, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, hv, hv'⟩ := getLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, stepField, hv, hv']
  repeat' split
  all_goals simp only [ActRel]
  all_goals rel_tac

theorem op_match (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {pat : Nat} {rep : ValueRep}
    (htrans : transOp p (.match_ obj pat rep) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.match_ obj pat rep)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨so, h1, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨v, hv, hv'⟩ := getLocal_rel h1 hc.locals hc.nodup
  have hh := hc.hole_same
  op_setup
  simp only [stepInstr, stepOp, hv, hv', ActRel, Heap.alloc]
  rel_tac

theorem op_update (_htr : translate p = .ok bp)
    (hc : OpCtx p bp s b f g rest grest T T1 x y) {obj : Local} {fields : List (Nat × Local)}
    (htrans : transOp p (.update obj fields) y T site = .ok (bi, T1, site')) :
    ActRel p bp (stepOp p s f rest x (.update obj fields)) (stepInstr bp b g grest bi) := by
  simp only [transOp, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at htrans
  obtain ⟨⟨so, T2⟩, h1, ⟨fs, T3⟩, h2, h⟩ := htrans
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨ss, h3, hsnd, hfst⟩ := takeFields_ok h2
  obtain ⟨vs, f1, g1, hf1, hg1, hl1, hnd1, hsub1, hfe, hge⟩ :=
    takeLocals_rel (takeToks_cons h1 h3) hc.locals hc.nodup
  have hh := hc.hole hl1 hnd1 hsub1 hfe hge
  clear hfe hge
  op_setup
  simp only [stepInstr, stepOp, stepUpdate, hsnd, hfst, hf1, hg1]
  rcases vs with _ | ⟨bv, repls⟩
  · simp only [ActRel]; rel_tac
  · simp only
    repeat' split
    all_goals simp only [ActRel, Heap.alloc]
    all_goals rel_tac

end Flick.Bytecode
