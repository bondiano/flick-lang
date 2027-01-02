//! Function framing, CFG `br_table` lowering, calls and tail-call loops of native
//! regions.

#![cfg(feature = "wasm-region-emit")]

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::ir::memory::Intrinsic;
use wasm_encoder::{BlockType, Instruction, ValType};

use super::body::Body;
use super::emit::{EmitContext, emit_fuel_tick};
use super::emit_call_ops::{emit_apply, emit_direct_call, emit_self_tail_call, emit_tail_call};
use super::emit_ops::emit_op_instr;
use super::heap;
use super::heap::exits::{Exits, emit_exits};
use super::heap::found_items::Found;
use super::heap::item_views::{self, ItemInList, Takes};
use super::heap::linear::{Held, left_over};
use super::heap::projects::without_lists;
use super::layout::{BAILOUT_GUARD, GL_BAILOUT_CODE, val_unit};
use crate::opcode::Instr;

pub(crate) struct FnEmitter<'a, 'b> {
    pub(crate) ctx: &'a mut EmitContext<'b>,
    pub(crate) code: usize,
    pub(crate) f: Body,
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
    /// The first of the locals for patterns.
    pub(crate) pattern_locals: u32,
    pub(crate) cb_locals: Option<[u32; 12]>,
    pub(crate) pc_local: u32,
    /// The items it is applied to that stay in their list.
    pub(super) view: Vec<ItemInList>,
    pub(super) found: Found,
    pub(super) without_lists: BTreeSet<usize>,
    /// The slot of its closure, when that stays with the caller.
    pub(super) lent: Option<usize>,
    pub(crate) blocks_count: usize,
    /// What the slots still hold where the function is left.
    pub(crate) left_over: BTreeMap<usize, Held>,
    pub(super) exits: Exits,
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
        // a pointer counts words
        self.f.instruction(&Instruction::I32Const(3));
        self.f.instruction(&Instruction::I32Shl);
    }

    /// Leaves the function without a result: for the interpreter to go on here if
    /// it can, or else for good.
    pub(crate) fn emit_bail(&mut self, code: i32) {
        if let Some(label) = self.way_out() {
            self.f.instruction(&Instruction::Br(label));
            return;
        }
        self.f.instruction(&Instruction::I32Const(code));
        self.f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
        self.f.instruction(&Instruction::I64Const(0));
        self.f.instruction(&Instruction::Return);
    }

    /// Goes to `target_pc` for a unit of fuel. The instruction is over, so the
    /// function can always be left there, unless an item stays in its list.
    pub(crate) fn go_to(&mut self, target_pc: usize) {
        if self.found.is_in_use(target_pc) {
            return self.jump_to_pc(target_pc);
        }
        let before = mem::replace(&mut self.exits.pc, target_pc);
        let was_clean = mem::replace(&mut self.f.is_clean, true);
        emit_fuel_tick(self);
        self.exits.pc = before;
        self.f.is_clean = was_clean;
        self.jump_to_pc(target_pc);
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

/// The body of the version of the function `code` that `takes` its arguments so.
pub(crate) fn emit_function_body(ctx: &mut EmitContext<'_>, code: usize, takes: Takes) -> Body {
    let (blocks, mut em) = new_fn_emitter(ctx, code, takes);
    let params = em.ctx.bytecode.functions[code].params.clone();
    if em.ctx.heap.rests.contains(code) {
        heap::suspend::emit_start(&mut em, &params);
    } else {
        for (pidx, slot) in params.iter().enumerate() {
            em.f.instruction(&Instruction::LocalGet(u32::try_from(pidx).expect("pidx")));
            em.f.instruction(&Instruction::LocalSet(em.slot(*slot)));
        }
    }
    item_views::emit_start(&mut em);

    emit_body_blocks(&mut em, &blocks);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    emit_exits(&mut em);
    em.f.instruction(&Instruction::End);
    em.f
}

fn new_fn_emitter<'a, 'b>(
    ctx: &'a mut EmitContext<'b>,
    code: usize,
    Takes { items, closure }: Takes,
) -> (Vec<(usize, usize)>, FnEmitter<'a, 'b>) {
    let func = &ctx.bytecode.functions[code];
    let params = heap::params(ctx, code);
    let param_count = u32::try_from(params).expect("param_count fits u32");
    let slots_base = param_count;
    let scratch_base = slots_base + u32::try_from(func.slots).expect("slots fits u32");

    let (blocks, bb_of_pc) = build_basic_blocks(&func.instructions);
    // the next turn can have arguments of its own
    let has_self_tail = items.is_empty()
        && closure.is_none()
        && func.instructions.iter().enumerate().any(|(pc, instr)| {
            matches!(instr, Instr::TailCall { code: t, .. } if *t == code)
                || (matches!(instr, Instr::TailApply { .. })
                    && ctx.facts.devirtualized_apply.get(&(code, pc)) == Some(&code))
        });

    let has_list_cb = func.instructions.iter().any(needs_locals);
    let extra_i64: u32 = if has_list_cb { 4 } else { 0 };
    let extra_i32: u32 = if has_list_cb { 8 } else { 0 };
    let i64_scratches = 3 + extra_i64;
    let i32_base = scratch_base + i64_scratches;
    let i32_locals = 5 + extra_i32;
    let pattern_locals = u32::try_from(heap::locals(func)).expect("locals fit u32");
    let mut found = Found::of(func, ctx.heap.cut.contains(code));
    let without_lists = without_lists(func, ctx.heap.with_values.contains(&code));
    let in_lists = u32::try_from(items.len()).expect("items fit u32");
    let locals = [
        (
            u32::try_from(func.slots).expect("slots") + i64_scratches,
            ValType::I64,
        ),
        (i32_locals, ValType::I32),
        (2, ValType::F64),
        (pattern_locals, ValType::I64),
        (in_lists + found.count(), ValType::I32),
        (found.count(), ValType::I64),
    ];
    let mut f = Body::new(params, locals);
    f.slots = slots_base..scratch_base;

    let cb_locals = has_list_cb.then(|| {
        let cb_i32_base = i32_base + 5;
        [
            scratch_base + 3,
            scratch_base + 4,
            scratch_base + 5,
            scratch_base + 6,
            cb_i32_base,
            cb_i32_base + 1,
            cb_i32_base + 2,
            cb_i32_base + 3,
            cb_i32_base + 4,
            cb_i32_base + 5,
            cb_i32_base + 6,
            cb_i32_base + 7,
        ]
    });

    let stops = heap::stops(ctx, code);
    let mut left_over = left_over(func);
    for held in left_over.values_mut() {
        held.retain(|slot| Some(*slot) != closure);
    }
    let place = i32_base + i32_locals + 2 + pattern_locals;
    found.places = place + in_lists;
    found.headers = found.places + found.count();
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
        s_f64_0: i32_base + i32_locals,
        s_f64_1: i32_base + i32_locals + 1,
        pattern_locals: i32_base + i32_locals + 2,
        cb_locals,
        view: (items.into_iter().zip(place..))
            .map(|(slots, place)| ItemInList { slots, place })
            .collect(),
        found,
        without_lists,
        lent: closure,
        blocks_count: blocks.len(),
        left_over,
        exits: Exits::of(func, stops),
        bb_of_pc,
        dispatch_depth: 0,
        has_self_tail,
        self_tail_loop_depth: 0,
    };
    (blocks, em)
}

/// Whether the code of `instr` needs the locals for what runs functions.
const fn needs_locals(instr: &Instr) -> bool {
    match instr {
        Instr::ListCb { .. }
        | Instr::ListSortBy { .. }
        | Instr::Try { .. }
        | Instr::RefModify { .. }
        | Instr::GenerateStrict { .. }
        | Instr::Handle { .. }
        | Instr::Perform { .. }
        | Instr::PerformScalar { .. }
        | Instr::PerformUnitMemo { .. } => true,
        Instr::Primitive { kind, .. } => matches!(kind, Intrinsic::List(_) | Intrinsic::ListRange),
        _ => false,
    }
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
    let mut leaders: BTreeSet<usize> = BTreeSet::new();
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
    em.exits.pc = pc;
    em.f.is_clean = true;
    emit_plain(em, pc, instr);
}

/// Emits `instr` in the place of the one at `pc`.
#[allow(clippy::too_many_lines)]
pub(super) fn emit_plain(em: &mut FnEmitter<'_, '_>, pc: usize, instr: Instr) {
    if heap::emit::emit_instr(em, pc, &instr) {
        return;
    }
    match instr {
        Instr::Return { value } => {
            heap::loops::emit_drops(em, pc);
            let s = em.slot(value);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::Return);
        }
        Instr::ReturnUnit => {
            heap::loops::emit_drops(em, pc);
            em.f.instruction(&Instruction::I64Const(val_unit() as i64));
            em.f.instruction(&Instruction::Return);
        }
        Instr::MatchFail => {
            em.emit_bail(BAILOUT_GUARD);
        }
        Instr::Jump { target } => {
            em.go_to(target);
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
            em.go_to(then_pc);
            em.push_else();
            em.go_to(else_pc);
            em.pop_end();
        }
        Instr::Call { dst, code, args } => {
            emit_direct_call(em, pc, dst, code, &args);
        }
        Instr::TailCall { code, args, .. } => {
            if code == em.code && em.has_self_tail {
                emit_self_tail_call(em, pc, &args);
            } else {
                emit_tail_call(em, pc, code, &args);
            }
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
        other => emit_op_instr(em, &other),
    }
}
