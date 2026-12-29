//! Handlers that native code installs, and functions that stop until a continuation
//! is called.
//!
//! An operation whose arm does not come back sets the bailout code to
//! [`BAILOUT_SUSPEND`]. Each function up to the handler then keeps what its slots hold
//! in a part of the continuation and returns. Nothing else pays for that: a call looks
//! at the bailout code after it anyway. `resume` has the code that links the parts and
//! goes on with them, and `rests` the functions it calls for that.

use flick_core::types::OpClass;
use flick_vm_core::flat::{FlatVal, HEADER_WORDS, OBJ_CLOSURE, block_size, pack_word0, pack_word1};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit::emit_fuel_tick;
use super::super::emit_call_ops::{emit_stack_enter, emit_stack_leave};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{
    BAILOUT_GUARD, BAILOUT_SUSPEND, GL_ANSWER, GL_ARGUMENT, GL_BAILOUT_CODE, GL_FIRST, GL_HANDLER,
    GL_LAST, mem0,
};
use super::callbacks::Locals;
use super::direct::origin;
use super::emit::{AUX, FIRST_SLOT, bail_if, emit_object_kind};
use super::handlers::Site;
use super::loops::{emit_check_unwound, emit_drops, loop_id};
use super::make::emit_block;
use super::raise::{emit_check_raised, raises};
use super::resume::{FIXED_SLOTS, HANDLER, LOOP, PART, REST, class_number, pack_arm};
use super::{FN_FIND, FN_RELEASE, FN_RESUME, FN_SETTLE};
use crate::opcode::Instr;

/// Emits `instr` if it installs a handler or calls a continuation.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    let base = em.ctx.heap.rests.base(em.code);
    match instr {
        Instr::Handle { dst, body, ret, .. } => {
            let at = (base, origin(em.ctx.heap.origins, em.code, pc));
            let site = em.ctx.heap.handlers.sites[&at].clone();
            emit_handle(em, pc, *dst, *body, *ret, &site);
        }
        Instr::Apply {
            dst,
            function,
            argument,
        } if em.ctx.heap.handlers.resumes(base, instr) => {
            emit_continue(em, *function);
            emit_stack_enter(em);
            push_ops(
                em,
                &[
                    I::LocalGet(em.slot(*function)),
                    I::LocalGet(em.slot(*argument)),
                    I::Call(FN_RESUME),
                    I::LocalSet(em.slot(*dst)),
                ],
            );
            emit_stack_leave(em);
            emit_result(em, pc, *dst);
        }
        Instr::TailApply {
            function, argument, ..
        } if em.ctx.heap.handlers.resumes(base, instr) => {
            emit_continue(em, *function);
            emit_drops(em, pc);
            push_ops(
                em,
                &[
                    I::LocalGet(em.slot(*function)),
                    I::LocalGet(em.slot(*argument)),
                    I::ReturnCall(FN_RESUME),
                ],
            );
        }
        _ => return false,
    }
    true
}

/// Leaves the function when the `continuation` is not one of native code.
fn emit_continue(em: &mut FnEmitter<'_, '_>, continuation: usize) {
    emit_fuel_tick(em);
    em.f.instruction(&I::LocalGet(em.slot(continuation)));
    emit_object_kind(em);
    push_ops(em, &[I::I32Const(i32::from(OBJ_CLOSURE)), I::I32Ne]);
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(PART.cast_signed()),
            I::I32Ne,
        ],
    );
    bail_if(em);
}

/// Looks at how what gave `dst` at `pc` ended.
fn emit_result(em: &mut FnEmitter<'_, '_>, pc: usize, dst: usize) {
    let raises = raises(em, None);
    emit_check_raised(em, pc, em.slot(dst), raises, &[]);
    emit_check_unwound(em);
}

fn emit_handle(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    dst: usize,
    body: usize,
    ret: Option<usize>,
    site: &Site,
) {
    let l = Locals::of(em);
    emit_fuel_tick(em);
    emit_stack_enter(em);
    let kind = (site.ret.unwrap_or(0) as u64) << 32 | u64::from(HANDLER);
    let mut slots = vec![
        vec![I::I64Const(kind.cast_signed())],
        vec![I::GlobalGet(GL_HANDLER), I::I64ExtendI32U],
        vec![ret.map_or(I::I64Const(0), |ret| I::LocalGet(em.slot(ret)))],
    ];
    for arm in &site.arms {
        let about = pack_arm(arm.op, arm.class, arm.arity, arm.last.unwrap_or(0));
        slots.push(vec![I::I64Const(about.cast_signed())]);
        slots.push(vec![I::LocalGet(em.slot(arm.slot))]);
    }
    emit_part(em, &slots);
    let unit = FlatVal::UNIT.raw().cast_signed();
    let function = em.ctx.func_index_by_code[&site.body];
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::LocalTee(l.first),
            I::GlobalSet(GL_HANDLER),
            I::LocalGet(em.slot(body)),
            I::I64Const(unit),
            I::Call(function),
            I::LocalSet(l.result),
            I::LocalGet(l.first),
            I::LocalGet(l.result),
            I::Call(FN_SETTLE),
            I::LocalSet(em.slot(dst)),
        ],
    );
    emit_stack_leave(em);
    emit_result(em, pc, dst);
}

/// Makes a part of a continuation with `slots` after the first one, whose address goes
/// to `s_i32_1`.
fn emit_part(em: &mut FnEmitter<'_, '_>, slots: &[Vec<I<'_>>]) {
    let count = slots.len() + 1;
    emit_block(em, count);
    let header = pack_word0(
        OBJ_CLOSURE,
        0,
        u16::try_from(count).expect("a part has few slots"),
        1,
    );
    let about = pack_word1(PART, block_size(HEADER_WORDS + count), 0);
    for (at, word) in [(0, header), (AUX, about), (FIRST_SLOT, 0)] {
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::I64Const(word.cast_signed()),
            I::I64Store(mem0(at, 3)),
        ]);
    }
    for (at, value) in (1..).zip(slots) {
        let mut ops = vec![I::LocalGet(em.s_i32_1)];
        ops.extend(value.iter().cloned());
        ops.push(I::I64Store(mem0(FIRST_SLOT + 8 * at, 3)));
        em.heap_store(&ops);
    }
}

/// Puts the arm that a handler of native code has for `op` into the local `arm` and its
/// class into `class`, or runs `other` when there is none.
pub(super) fn emit_find(
    em: &mut FnEmitter<'_, '_>,
    op: usize,
    (arm, class): (u32, u32),
    other: impl FnOnce(&mut FnEmitter<'_, '_>),
) {
    let op = i32::try_from(op).expect("operations fit i32");
    push_ops(em, &[I::I32Const(op), I::Call(FN_FIND), I::LocalTee(class)]);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(class),
            I::I64Load(mem0(8, 3)),
            I::LocalSet(arm),
            I::LocalGet(class),
            I::I32Load(mem0(4, 2)),
            I::I32Const(3),
            I::I32And,
            I::LocalSet(class),
        ],
    );
    em.dup_value(arm);
    em.push_else();
    // the search changed nothing
    em.f.is_clean = true;
    other(em);
    em.pop_end();
    em.f.is_clean = false;
}

/// Suspends the function at the operation at `pc` when the arm that was found has
/// `class`. Its closure is in the local `arm`, and `argument` is one that it still gets.
pub(super) fn emit_suspend(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    class: OpClass,
    (arm, found): (u32, u32),
    argument: Option<usize>,
) {
    push_ops(
        em,
        &[
            I::LocalGet(found),
            I::I32Const(class_number(class)),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::LocalGet(arm), I::GlobalSet(GL_ANSWER)]);
    if let Some(argument) = argument {
        push_ops(
            em,
            &[I::LocalGet(em.slot(argument)), I::GlobalSet(GL_ARGUMENT)],
        );
    }
    match em.way_out_after(pc) {
        Some(label) => {
            push_ops(
                em,
                &[
                    I::I32Const(BAILOUT_SUSPEND),
                    I::GlobalSet(GL_BAILOUT_CODE),
                    I::Br(label),
                ],
            );
        }
        None => em.emit_bail(BAILOUT_GUARD),
    }
    em.pop_end();
}

/// Where a function waits and can be suspended.
#[derive(Debug, Clone, Copy)]
pub(super) struct Stop {
    /// Where the interpreter would go on.
    pub(super) place: usize,
    /// The function that goes on in native code.
    pub(super) rest: Option<usize>,
    /// Whether the operation itself is there.
    pub(super) is_first: bool,
    /// The number of the loop that is there.
    pub(super) turns: Option<usize>,
}

/// Emits what a function does at `stop` when it is suspended: it keeps `slots`.
pub(super) fn emit_stop(em: &mut FnEmitter<'_, '_>, stop: Stop, slots: &[(usize, bool)]) {
    em.f.is_clean = false;
    push_ops(
        em,
        &[
            I::GlobalGet(GL_BAILOUT_CODE),
            I::I32Const(BAILOUT_SUSPEND),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    let Some(rest) = stop.rest else {
        em.emit_bail(BAILOUT_GUARD);
        em.pop_end();
        return;
    };
    let kind = (stop.place as u64) << 32 | rest as u64;
    let (kind, top) = if stop.is_first {
        (kind, vec![I::GlobalGet(GL_HANDLER), I::I64ExtendI32U])
    } else if let Some(id) = stop.turns {
        let id = i64::from(loop_id(id));
        (kind | u64::from(LOOP), vec![I::I64Const(id)])
    } else {
        (kind, vec![I::I64Const(0)])
    };
    let mut kept = vec![
        vec![I::I64Const(kind.cast_signed())],
        vec![I::I64Const(0)],
        top,
    ];
    kept.extend(
        slots
            .iter()
            .map(|&(slot, _)| vec![I::LocalGet(em.slot(slot))]),
    );
    emit_part(em, &kept);
    if stop.is_first {
        push_ops(em, &[I::LocalGet(em.s_i32_1), I::GlobalSet(GL_FIRST)]);
    } else {
        em.f.instruction(&I::GlobalGet(GL_LAST));
        super::make::push_pointer(em);
        em.heap_store(&[I::I64Store(mem0(FIRST_SLOT, 3))]);
    }
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::GlobalSet(GL_LAST),
            I::I64Const(0),
            I::Return,
        ],
    );
    em.pop_end();
}

/// Takes the slots of a function that goes on from the part it gets, and the result it
/// waited for, which is its last parameter.
pub(in super::super) fn emit_start(em: &mut FnEmitter<'_, '_>, params: &[usize]) {
    let (part, value) = (0, 1);
    let (result, held) = params.split_last().expect("the result");
    em.f.instruction(&I::LocalGet(part));
    em.emit_object_address();
    em.f.instruction(&I::LocalSet(em.s_i32_1));
    for (at, &slot) in (0..).zip(held) {
        push_ops(
            em,
            &[
                I::LocalGet(em.s_i32_1),
                I::I64Load(mem0(REST + 8 * at, 3)),
                I::LocalSet(em.slot(slot)),
            ],
        );
    }
    let empty = pack_word0(OBJ_CLOSURE, 0, 0, 1);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(empty.cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::Call(FN_RELEASE),
            I::LocalGet(value),
            I::LocalSet(em.slot(*result)),
        ],
    );
}

const _: () = assert!(REST == FIRST_SLOT + 8 * FIXED_SLOTS as u64);
