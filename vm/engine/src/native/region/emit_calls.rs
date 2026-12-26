//! Function framing, CFG `br_table` lowering, calls, closures, tail-call loops,
//! `Instr::Loop`/`LoopExit` watermark compaction, and globals for native regions.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::Intrinsic;
use wasm_encoder::{BlockType, Function, Instruction, ValType};

use super::arena::{
    GL_ARENA_PTR, GL_BAILOUT_CODE, GL_UNWIND_HAS_VAL, GL_UNWIND_LOOP, GL_UNWIND_VAL,
};
use super::emit::{EmitContext, emit_fuel_tick};
use super::emit_call_ops::{
    emit_apply, emit_closure, emit_direct_call, emit_global_load, emit_loop, emit_self_tail_call,
    emit_tail_call,
};
use super::emit_ops::emit_op_instr;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap;
use super::layout::{BAILOUT_GUARD, val_unit};
use crate::opcode::Instr;

pub(crate) struct FnEmitter<'a, 'b> {
    pub(crate) ctx: &'a mut EmitContext<'b>,
    pub(crate) code: usize,
    pub(crate) f: Function,
    pub(crate) slots_base: u32,
    pub(crate) s_i64_0: u32,
    pub(crate) s_i64_1: u32,
    pub(crate) s_i64_2: u32,
    pub(crate) s_i32_0: u32,
    pub(crate) s_i32_1: u32,
    pub(crate) s_i32_2: u32,
    pub(crate) s_i32_3: u32,
    pub(crate) s_f64_0: u32,
    pub(crate) s_f64_1: u32,
    /// The first of the locals for patterns over the heap.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) pattern_locals: u32,
    pub(crate) cb_locals: Option<[u32; 8]>,
    pub(crate) pc_local: u32,
    pub(crate) mark_local: u32,
    pub(crate) loop_marks: Vec<u32>,
    pub(crate) next_loop_idx: usize,
    pub(crate) blocks_count: usize,
    pub(crate) bb_of_pc: BTreeMap<usize, usize>,
    pub(crate) dispatch_depth: u32,
    pub(crate) has_self_tail: bool,
    pub(crate) self_tail_loop_depth: u32,
}

impl FnEmitter<'_, '_> {
    pub(crate) fn slot(&self, idx: usize) -> u32 {
        self.slots_base + u32::try_from(idx).expect("slot fits u32")
    }

    pub(crate) fn push_block(&mut self, bt: BlockType) {
        self.f.instruction(&Instruction::Block(bt));
        self.dispatch_depth += 1;
        self.self_tail_loop_depth += 1;
    }

    pub(crate) fn push_loop(&mut self, bt: BlockType) {
        self.f.instruction(&Instruction::Loop(bt));
        self.dispatch_depth += 1;
        self.self_tail_loop_depth += 1;
    }

    pub(crate) fn push_if(&mut self, bt: BlockType) {
        self.f.instruction(&Instruction::If(bt));
        self.dispatch_depth += 1;
        self.self_tail_loop_depth += 1;
    }

    pub(crate) fn push_else(&mut self) {
        self.f.instruction(&Instruction::Else);
    }

    pub(crate) fn pop_end(&mut self) {
        self.f.instruction(&Instruction::End);
        self.dispatch_depth -= 1;
        self.self_tail_loop_depth -= 1;
    }

    /// Turns the pointer on the stack into the address of its object.
    pub(crate) fn emit_object_address(&mut self) {
        self.f.instruction(&Instruction::I32WrapI64);
        if self.ctx.reads_heap() {
            // a pointer of the heap counts words
            self.f.instruction(&Instruction::I32Const(3));
            self.f.instruction(&Instruction::I32Shl);
        }
    }

    pub(crate) fn emit_bail(&mut self, code: i32) {
        self.f.instruction(&Instruction::I32Const(code));
        self.f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
        self.f.instruction(&Instruction::I64Const(0));
        self.f.instruction(&Instruction::Return);
    }

    pub(crate) fn emit_check_bail_or_unwind(&mut self) {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        if self.ctx.reads_heap() {
            heap::loops::emit_check_call(self);
            return;
        }
        self.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
        self.f.instruction(&Instruction::GlobalGet(GL_UNWIND_LOOP));
        self.f.instruction(&Instruction::I32Const(0));
        self.f.instruction(&Instruction::I32GeS);
        self.f.instruction(&Instruction::I32Or);
        self.push_if(BlockType::Empty);
        self.f.instruction(&Instruction::I64Const(0));
        self.f.instruction(&Instruction::Return);
        self.pop_end();
    }

    pub(crate) fn jump_to_pc(&mut self, target_pc: usize) {
        let bb = self.bb_of_pc[&target_pc];
        self.f.instruction(&Instruction::I32Const(
            i32::try_from(bb).expect("bb fits i32"),
        ));
        self.f.instruction(&Instruction::LocalSet(self.pc_local));
        self.f.instruction(&Instruction::Br(self.dispatch_depth));
    }
}

pub(crate) fn emit_function_body(ctx: &mut EmitContext<'_>, code: usize) -> Function {
    let (blocks, mut em) = new_fn_emitter(ctx, code);
    if em.has_self_tail {
        em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
        em.f.instruction(&Instruction::LocalSet(em.mark_local));
    }

    let params = em.ctx.bytecode.functions[code].params.clone();
    for (pidx, slot) in params.iter().enumerate() {
        em.f.instruction(&Instruction::LocalGet(u32::try_from(pidx).expect("pidx")));
        em.f.instruction(&Instruction::LocalSet(em.slot(*slot)));
    }

    emit_body_blocks(&mut em, &blocks);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::End);
    em.f
}

fn new_fn_emitter<'a, 'b>(
    ctx: &'a mut EmitContext<'b>,
    code: usize,
) -> (Vec<(usize, usize)>, FnEmitter<'a, 'b>) {
    let func = &ctx.bytecode.functions[code];
    let param_count = u32::try_from(func.params.len()).expect("param_count fits u32");
    let slots_base = param_count;
    let scratch_base = slots_base + u32::try_from(func.slots).expect("slots fits u32");

    let loop_count = func
        .instructions
        .iter()
        .filter(|i| matches!(i, Instr::Loop { .. }))
        .count();

    let (blocks, bb_of_pc) = build_basic_blocks(&func.instructions);
    let has_self_tail = func.instructions.iter().enumerate().any(|(pc, instr)| {
        matches!(instr, Instr::TailCall { code: t, .. } if *t == code)
            || (matches!(instr, Instr::TailApply { .. })
                && ctx.facts.devirtualized_apply.get(&(code, pc)) == Some(&code))
    });

    let has_list_cb = func.instructions.iter().any(|instr| match instr {
        Instr::ListCb { .. } => true,
        Instr::Primitive { kind, .. } => matches!(kind, Intrinsic::List(_) | Intrinsic::ListRange),
        _ => false,
    });
    let extra_i64: u32 = if has_list_cb { 4 } else { 0 };
    let extra_i32: u32 = if has_list_cb { 4 } else { 0 };
    let i64_scratches = 3 + extra_i64;
    let i32_base = scratch_base + i64_scratches;
    let lc = u32::try_from(loop_count).expect("loop_count fits u32");
    let i32_locals = 6 + lc + extra_i32;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let pattern_locals = if ctx.reads_heap() {
        u32::try_from(heap::locals(func)).expect("locals fit u32")
    } else {
        0
    };
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    let pattern_locals = 0;
    let f = Function::new([
        (
            u32::try_from(func.slots).expect("slots") + i64_scratches,
            ValType::I64,
        ),
        (i32_locals, ValType::I32),
        (2, ValType::F64),
        (pattern_locals, ValType::I64),
    ]);

    let loop_marks = (0..loop_count)
        .map(|i| i32_base + 6 + u32::try_from(i).expect("loop idx"))
        .collect();
    let cb_locals = has_list_cb.then(|| {
        let cb_i32_base = i32_base + 6 + lc;
        [
            scratch_base + 3,
            scratch_base + 4,
            scratch_base + 5,
            scratch_base + 6,
            cb_i32_base,
            cb_i32_base + 1,
            cb_i32_base + 2,
            cb_i32_base + 3,
        ]
    });

    let em = FnEmitter {
        ctx,
        code,
        f,
        slots_base,
        s_i64_0: scratch_base,
        s_i64_1: scratch_base + 1,
        s_i64_2: scratch_base + 2,
        s_i32_0: i32_base,
        s_i32_1: i32_base + 1,
        s_i32_2: i32_base + 2,
        s_i32_3: i32_base + 3,
        pc_local: i32_base + 4,
        mark_local: i32_base + 5,
        loop_marks,
        next_loop_idx: 0,
        s_f64_0: i32_base + i32_locals,
        s_f64_1: i32_base + i32_locals + 1,
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pattern_locals: i32_base + i32_locals + 2,
        cb_locals,
        blocks_count: blocks.len(),
        bb_of_pc,
        dispatch_depth: 0,
        has_self_tail,
        self_tail_loop_depth: 0,
    };
    (blocks, em)
}

fn emit_body_blocks(em: &mut FnEmitter<'_, '_>, blocks: &[(usize, usize)]) {
    if blocks.len() == 1 {
        if em.has_self_tail {
            em.f.instruction(&Instruction::Loop(BlockType::Empty));
            em.self_tail_loop_depth = 0;
        }
        let (start, end) = blocks[0];
        for pc in start..end {
            emit_instr(em, pc);
        }
        if em.has_self_tail {
            em.f.instruction(&Instruction::End);
        }
        return;
    }

    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::LocalSet(em.pc_local));
    em.f.instruction(&Instruction::Loop(BlockType::Empty));
    em.self_tail_loop_depth = 0;

    let b_count = blocks.len();
    for _ in 0..b_count {
        em.f.instruction(&Instruction::Block(BlockType::Empty));
    }
    em.f.instruction(&Instruction::LocalGet(em.pc_local));
    let targets: Vec<u32> = (0..b_count)
        .map(|i| u32::try_from(i).expect("bb idx"))
        .collect();
    em.f.instruction(&Instruction::BrTable(targets.into(), 0));

    for (bb_idx, &(start, end)) in blocks.iter().enumerate() {
        em.f.instruction(&Instruction::End);
        em.dispatch_depth = u32::try_from(b_count - 1 - bb_idx).expect("depth");
        em.self_tail_loop_depth = em.dispatch_depth;
        for pc in start..end {
            emit_instr(em, pc);
        }
    }
    em.f.instruction(&Instruction::End); // close Loop($dispatch)
}

fn build_basic_blocks(instructions: &[Instr]) -> (Vec<(usize, usize)>, BTreeMap<usize, usize>) {
    let len = instructions.len();
    let mut leaders = BTreeSet::new();
    if len > 0 {
        leaders.insert(0);
    }
    for (pc, instr) in instructions.iter().enumerate() {
        match instr {
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            }
            | Instr::ListGetBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Instr::StringCharCodeAtBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Instr::SeqNextBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            } => {
                leaders.insert(*then_pc);
                leaders.insert(*else_pc);
                if pc + 1 < len {
                    leaders.insert(pc + 1);
                }
            }
            Instr::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            } => {
                leaders.insert(*lt_pc);
                leaders.insert(*eq_pc);
                leaders.insert(*gt_pc);
                if pc + 1 < len {
                    leaders.insert(pc + 1);
                }
            }
            Instr::SwitchTag(op) => {
                for arm in &op.arms {
                    leaders.insert(arm.target_pc);
                }
                leaders.insert(op.default_pc);
                if pc + 1 < len {
                    leaders.insert(pc + 1);
                }
            }
            Instr::Jump { target }
            | Instr::GuardInlined {
                miss_pc: target, ..
            } => {
                leaders.insert(*target);
                if pc + 1 < len {
                    leaders.insert(pc + 1);
                }
            }
            Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::LoopExit { .. }
            | Instr::MatchFail
                if pc + 1 < len =>
            {
                leaders.insert(pc + 1);
            }
            _ => {}
        }
    }
    let list: Vec<usize> = leaders.into_iter().collect();
    let mut blocks = Vec::with_capacity(list.len().max(1));
    let mut bb_of_pc = BTreeMap::new();
    if list.is_empty() {
        blocks.push((0, 0));
        bb_of_pc.insert(0, 0);
        return (blocks, bb_of_pc);
    }
    for (idx, &start) in list.iter().enumerate() {
        let end = list.get(idx + 1).copied().unwrap_or(len);
        bb_of_pc.insert(start, idx);
        blocks.push((start, end));
    }
    (blocks, bb_of_pc)
}

fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize) {
    let instr = em.ctx.bytecode.functions[em.code].instructions[pc].clone();
    emit_plain(em, pc, instr);
}

/// Emits `instr` in the place of the one at `pc`.
#[allow(clippy::too_many_lines)]
pub(super) fn emit_plain(em: &mut FnEmitter<'_, '_>, pc: usize, instr: Instr) {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() && heap::emit::emit_instr(em, pc, &instr) {
        return;
    }
    match instr {
        Instr::Return { value } => {
            let s = em.slot(value);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::Return);
        }
        Instr::ReturnUnit => {
            em.f.instruction(&Instruction::I64Const(val_unit() as i64));
            em.f.instruction(&Instruction::Return);
        }
        Instr::MatchFail => {
            em.emit_bail(BAILOUT_GUARD);
        }
        Instr::Jump { target } => {
            emit_fuel_tick(&mut em.f);
            em.jump_to_pc(target);
        }
        Instr::GuardInlined { miss_pc, .. } => {
            em.jump_to_pc(miss_pc);
        }
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } => {
            let s = em.slot(condition);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const((0x3FFF << 4) | 1)); // TAG_BOOL
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();

            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I32WrapI64);
            em.push_if(BlockType::Empty);
            emit_fuel_tick(&mut em.f);
            em.jump_to_pc(then_pc);
            em.push_else();
            emit_fuel_tick(&mut em.f);
            em.jump_to_pc(else_pc);
            em.pop_end();
        }
        Instr::Call { dst, code, args } => {
            emit_direct_call(em, dst, code, &args);
        }
        Instr::TailCall { code, args, .. } => {
            if code == em.code && em.has_self_tail {
                emit_self_tail_call(em, &args);
            } else {
                emit_tail_call(em, code, &args);
            }
        }
        Instr::Closure {
            dst,
            code,
            captures,
        } => {
            emit_closure(em, dst, code, &captures);
        }
        Instr::ClosureSpec(op) => {
            emit_closure(em, op.dst, op.base_code, &op.captures);
        }
        Instr::Apply {
            dst,
            function,
            argument,
        } => {
            emit_apply(em, pc, dst, function, argument, false);
        }
        Instr::TailApply {
            dst,
            function,
            argument,
        } => {
            emit_apply(em, pc, dst, function, argument, true);
        }
        Instr::Global { dst, global } => {
            emit_global_load(em, dst, global);
        }
        Instr::Loop {
            dst,
            id,
            code,
            args,
        } => {
            emit_loop(em, dst, id, code, &args);
        }
        Instr::LoopExit { id, value } => {
            em.f.instruction(&Instruction::I32Const(
                i32::try_from(id).expect("loop id fits i32"),
            ));
            em.f.instruction(&Instruction::GlobalSet(GL_UNWIND_LOOP));
            if let Some(slot) = value {
                em.f.instruction(&Instruction::I32Const(1));
                em.f.instruction(&Instruction::GlobalSet(GL_UNWIND_HAS_VAL));
                let s = em.slot(slot);
                em.f.instruction(&Instruction::LocalGet(s));
                em.f.instruction(&Instruction::GlobalSet(GL_UNWIND_VAL));
            } else {
                em.f.instruction(&Instruction::I32Const(0));
                em.f.instruction(&Instruction::GlobalSet(GL_UNWIND_HAS_VAL));
            }
            em.f.instruction(&Instruction::I64Const(0));
            em.f.instruction(&Instruction::Return);
        }
        other => emit_op_instr(em, pc, &other),
    }
}
