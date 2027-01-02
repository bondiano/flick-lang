//! The functions that find handlers, leave them and go on with a continuation.
//!
//! A continuation is a list of its parts from the innermost one on. Each is a new
//! object that looks like a closure with the code [`PART`]. A function that was
//! suspended keeps its slots in one, and a handler is one from its start, so that the
//! list takes it as it is. The last part is the handler that gave the continuation away.
//! Only the list points to a part, and only one slot to the list.

use flick_core::types::OpClass;
use flick_vm_core::flat::FlatVal;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::layout::{
    BAILOUT_LEAVE, BAILOUT_RAISE, BAILOUT_SUSPEND, GL_ANSWER, GL_ARGUMENT, GL_ARM, GL_BAILOUT_CODE,
    GL_FIRST, GL_HANDLER, GL_LAST, GL_TARGET, GL_UNWIND_HAS_VAL, GL_UNWIND_LOOP, GL_UNWIND_VAL,
    mem0,
};
use super::counts::{NEW_POINTER, address, push};
use super::emit::{FIRST_SLOT, SLOTS};
use super::handlers::Arm;
use super::left::LeftArm;
use super::loops::NO_LOOP;
use super::types::TY_APPLY;
use super::{FN_ANSWER, FN_RELEASE, FN_SETTLE, IMP_KEEP};

/// Stands for the code of a closure, as no closure has it.
pub(super) const PART: u32 = u32::MAX;

/// The part around this one, once there is one.
const NEXT: u64 = FIRST_SLOT;
/// What goes on with a function and, in the high half, where it can be left. For a
/// handler, [`HANDLER`] and what gets the result of its body.
const KIND: u64 = FIRST_SLOT + 8;
/// The address of the last part, in the first one. For a handler, that of the handler
/// around it.
const LAST: u64 = FIRST_SLOT + 16;
const OUTER: u64 = LAST;
/// The address of the innermost handler of the continuation, in the first part. For a
/// handler, the closure that gets the result of its body, or 0. For a function that runs
/// a loop, the number of the loop.
const TOP: u64 = FIRST_SLOT + 24;
const RET: u64 = TOP;
/// The slots of a function, or two words for each arm of a handler: the operation with
/// what [`pack_arm`] tells, and its closure.
pub(super) const REST: u64 = FIRST_SLOT + 32;
pub(super) const FIXED_SLOTS: usize = 4;

pub(super) const HANDLER: u32 = 1 << 31;
/// Marks a function that goes on with a loop. The next one leaves it with a value.
pub(super) const LOOP: u32 = 1 << 30;

const EMPTY: BlockType = BlockType::Empty;

pub(super) const fn class_number(class: OpClass) -> i32 {
    match class {
        OpClass::Tail => 0,
        OpClass::Abort => 1,
        OpClass::Control => 2,
    }
}

/// A `tail` operation that fails at the call. Only [`unpack_arm`] tells it from others.
const RECORD: i32 = 3;

/// The word for an arm: the operation, then the number of its class, the count of its
/// arguments and what runs in the place of the handler.
pub(super) fn pack_arm(arm: &Arm) -> u64 {
    let number = if arm.record {
        RECORD
    } else {
        class_number(arm.class)
    };
    let about = arm.last.unwrap_or(0) << 8 | arm.arity << 2 | number as usize;
    (about as u64) << 32 | arm.op as u64
}

/// What [`pack_arm`] tells of the arm with this closure.
pub(super) const fn unpack_arm(about: u64, closure: FlatVal) -> LeftArm {
    let number = ((about >> 32) & 3) as i32;
    LeftArm {
        op: (about & 0xffff_ffff) as usize,
        class: match number {
            1 => OpClass::Abort,
            2 => OpClass::Control,
            _ => OpClass::Tail,
        },
        record: number == RECORD,
        arity: ((about >> 34) & 0x3f) as usize,
        closure,
    }
}

/// Leaves a pointer to the part at the address in the local `part`.
fn pointer(f: &mut Body, part: u32) {
    push(
        f,
        &[
            I::LocalGet(part),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(NEW_POINTER),
            I::I64Or,
        ],
    );
}

/// Puts the part at the address in the local `part` after the last one so far.
fn link(f: &mut Body, part: u32) {
    f.instruction(&I::GlobalGet(GL_LAST));
    pointer(f, part);
    f.instruction(&I::I64Store(mem0(NEXT, 3)));
}

/// Leaves whether the calls before ended with `code`.
fn ended(f: &mut Body, code: i32) {
    push(
        f,
        &[I::GlobalGet(GL_BAILOUT_CODE), I::I32Const(code), I::I32Eq],
    );
}

/// Makes the handler around the one at the address in the local `handler` the innermost.
fn leave(f: &mut Body, handler: u32) {
    push(
        f,
        &[
            I::LocalGet(handler),
            I::I32Load(mem0(OUTER, 2)),
            I::GlobalSet(GL_HANDLER),
        ],
    );
}

/// Finds the innermost handler that answers the operation `op`. Returns the address of
/// its arm, or 0.
pub(super) fn find() -> Body {
    let (op, handler, at, end) = (0, 1, 2, 3);
    let mut f = Body::new(1, [(3, ValType::I32)]);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_HANDLER),
            I::LocalSet(handler),
            I::Loop(EMPTY),
            I::LocalGet(handler),
            I::I32Eqz,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(handler),
            I::I32Const(REST as i32),
            I::I32Add,
            I::LocalSet(at),
            I::LocalGet(handler),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(handler),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
            I::Loop(EMPTY),
            I::LocalGet(at),
            I::LocalGet(end),
            I::I32LtU,
            I::If(EMPTY),
            I::LocalGet(at),
            I::I32Load(mem0(0, 2)),
            I::LocalGet(op),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(handler),
            I::GlobalSet(GL_TARGET),
            I::LocalGet(at),
            I::GlobalSet(GL_ARM),
            I::LocalGet(at),
            I::Return,
            I::End,
            I::LocalGet(at),
            I::I32Const(16),
            I::I32Add,
            I::LocalSet(at),
            I::Br(1),
            I::End,
            I::End,
            I::LocalGet(handler),
            I::I32Load(mem0(OUTER, 2)),
            I::LocalSet(handler),
            I::Br(0),
            I::End,
            I::Unreachable,
            I::End,
        ],
    );
    f
}

/// Runs the arm that was found in the place of its `handler`, which is the last part of
/// the continuation.
pub(super) fn answer() -> Body {
    let (handler, about, argument) = (0, 1, 2);
    let mut f = Body::new(1, [(1, ValType::I32), (1, ValType::I64)]);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_FIRST),
            I::LocalGet(handler),
            I::I64ExtendI32U,
            I::I64Store(mem0(LAST, 3)),
            I::I32Const(0),
            I::GlobalSet(GL_BAILOUT_CODE),
        ],
    );
    leave(&mut f, handler);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_ARM),
            I::I32Load(mem0(4, 2)),
            I::LocalTee(about),
            I::I32Const(3),
            I::I32And,
            I::I32Const(class_number(OpClass::Abort)),
            I::I32Eq,
            I::If(EMPTY),
            // nothing goes on with it
            I::GlobalGet(GL_FIRST),
            I::Call(FN_RELEASE),
            I::GlobalGet(GL_ARGUMENT),
            I::LocalSet(argument),
            I::Else,
            I::GlobalGet(GL_FIRST),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(NEW_POINTER),
            I::I64Or,
            I::LocalSet(argument),
            I::End,
            I::GlobalGet(GL_ANSWER),
            I::LocalGet(argument),
            I::LocalGet(about),
            I::I32Const(8),
            I::I32ShrU,
            I::ReturnCallIndirect {
                type_index: TY_APPLY,
                table_index: 0,
            },
            I::End,
        ],
    );
    f
}

/// Gives the result of a `handler` whose body ended with `value`, however it ended.
/// `place` is where parts of a continuation are left.
pub(super) fn settle(place: i32) -> Body {
    let (handler, value, ret, code) = (0, 1, 2, 3);
    let mut f = Body::new(2, [(1, ValType::I64), (1, ValType::I32)]);
    push(
        &mut f,
        &[I::GlobalGet(GL_BAILOUT_CODE), I::I32Eqz, I::If(EMPTY)],
    );
    leave(&mut f, handler);
    push(
        &mut f,
        &[
            I::LocalGet(handler),
            I::I64Load(mem0(RET, 3)),
            I::LocalTee(ret),
            I::I64Eqz,
            I::If(EMPTY),
            I::LocalGet(handler),
            I::Call(FN_RELEASE),
            I::LocalGet(value),
            I::Return,
            I::End,
            I::LocalGet(handler),
            I::I64Const(0),
            I::I64Store(mem0(RET, 3)),
            I::LocalGet(handler),
            I::I32Load(mem0(KIND + 4, 2)),
            I::LocalSet(code),
            I::LocalGet(handler),
            I::Call(FN_RELEASE),
            I::LocalGet(ret),
            I::LocalGet(value),
            I::LocalGet(code),
            I::ReturnCallIndirect {
                type_index: TY_APPLY,
                table_index: 0,
            },
            I::End,
        ],
    );
    ended(&mut f, BAILOUT_SUSPEND);
    f.instruction(&I::If(EMPTY));
    link(&mut f, handler);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_TARGET),
            I::LocalGet(handler),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(handler),
            I::ReturnCall(FN_ANSWER),
            I::End,
            I::LocalGet(handler),
            I::GlobalSet(GL_LAST),
            I::I64Const(0),
            I::Return,
            I::End,
        ],
    );
    ended(&mut f, BAILOUT_LEAVE);
    push(&mut f, &[I::If(EMPTY), I::I32Const(place)]);
    pointer(&mut f, handler);
    push(&mut f, &[I::I64Const(0), I::ReturnCall(IMP_KEEP), I::End]);
    ended(&mut f, BAILOUT_RAISE);
    f.instruction(&I::If(EMPTY));
    leave(&mut f, handler);
    push(
        &mut f,
        &[
            I::LocalGet(handler),
            I::Call(FN_RELEASE),
            I::End,
            I::LocalGet(value),
            I::End,
        ],
    );
    f
}

/// How far it is from there to the next turn of the loop over the parts.
const BACK: u32 = 4;

/// Leaves in `code` what goes on with `part`. When a loop is being left, goes on with the
/// `next` part instead unless `part` runs that loop. Then `value` is what the loop gives or
/// its next turn takes.
fn leave_loop(f: &mut Body, (part, next): (u32, u32), value: u32, code: u32) {
    push(
        f,
        &[
            I::LocalGet(part),
            I::I32Load(mem0(KIND, 2)),
            I::LocalSet(code),
            I::GlobalGet(GL_UNWIND_LOOP),
            I::I32Const(0),
            I::I32GeS,
            I::If(EMPTY),
            I::LocalGet(code),
            I::I32Const(LOOP.cast_signed()),
            I::I32And,
            I::I32Eqz,
            I::LocalGet(part),
            I::I32Load(mem0(TOP, 2)),
            I::GlobalGet(GL_UNWIND_LOOP),
            I::I32Ne,
            I::I32Or,
            I::If(EMPTY),
            // the loop is further out
            I::LocalGet(part),
            I::Call(FN_RELEASE),
            I::LocalGet(next),
            I::LocalSet(part),
            I::Br(BACK),
            I::End,
            I::I32Const(NO_LOOP),
            I::GlobalSet(GL_UNWIND_LOOP),
            I::GlobalGet(GL_UNWIND_VAL),
            I::I64Const(FlatVal::UNIT.raw().cast_signed()),
            I::GlobalGet(GL_UNWIND_HAS_VAL),
            I::Select,
            I::LocalSet(value),
            I::LocalGet(code),
            I::GlobalGet(GL_UNWIND_HAS_VAL),
            I::I32Add,
            I::LocalSet(code),
            I::End,
        ],
    );
}

/// Hands on how what `part` waited for ended, when that was without a value. `place` is
/// where parts are left.
fn pass_on(f: &mut Body, part: u32, place: i32) {
    ended(f, BAILOUT_SUSPEND);
    f.instruction(&I::If(EMPTY));
    link(f, part);
    push(f, &[I::LocalGet(part), I::GlobalSet(GL_LAST), I::Else]);
    ended(f, BAILOUT_LEAVE);
    push(f, &[I::If(EMPTY), I::I32Const(place)]);
    pointer(f, part);
    push(f, &[I::I64Const(0), I::Call(IMP_KEEP), I::Drop, I::Else]);
    ended(f, BAILOUT_RAISE);
    push(
        f,
        &[
            I::If(EMPTY),
            I::LocalGet(part),
            I::Call(FN_RELEASE),
            I::Else,
            I::I64Const(0),
            I::Return,
            I::End,
            I::End,
            I::End,
        ],
    );
}

/// Goes on with `continuation`, where the operation gives `value`, and returns the
/// result of its handler. Once a part ends in another way than with a value, the parts
/// around it end like that as well. `place` is where parts are left.
pub(super) fn resume(place: i32) -> Body {
    let (continuation, value, part, last, next, code) = (0, 1, 2, 3, 4, 5);
    let mut f = Body::new(2, [(4, ValType::I32)]);
    address(&mut f, continuation);
    push(
        &mut f,
        &[
            I::LocalTee(part),
            I::I32Load(mem0(LAST, 2)),
            I::LocalTee(last),
            I::GlobalGet(GL_HANDLER),
            I::I64ExtendI32U,
            I::I64Store(mem0(OUTER, 3)),
            I::LocalGet(part),
            I::I32Load(mem0(TOP, 2)),
            I::GlobalSet(GL_HANDLER),
            I::Loop(EMPTY),
        ],
    );
    // the other parts are linked already, however many there are
    ended(&mut f, BAILOUT_SUSPEND);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_TARGET),
            I::LocalGet(last),
            I::I32Eq,
            I::I32And,
            I::If(EMPTY),
        ],
    );
    link(&mut f, part);
    push(
        &mut f,
        &[
            I::LocalGet(last),
            I::ReturnCall(FN_ANSWER),
            I::End,
            I::LocalGet(part),
            I::I32Load(mem0(NEXT, 2)),
            I::I32Const(3),
            I::I32Shl,
            I::LocalSet(next),
            I::LocalGet(part),
            I::I64Const(0),
            I::I64Store(mem0(NEXT, 3)),
            I::LocalGet(part),
            I::I32Load(mem0(KIND, 2)),
            I::I32Const(0),
            I::I32LtS,
            I::If(EMPTY),
            I::LocalGet(part),
            I::LocalGet(last),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(part),
            I::LocalGet(value),
            I::ReturnCall(FN_SETTLE),
            I::End,
            I::LocalGet(part),
            I::LocalGet(value),
            I::Call(FN_SETTLE),
            I::LocalSet(value),
            I::Else,
            I::GlobalGet(GL_BAILOUT_CODE),
            I::I32Eqz,
            I::If(EMPTY),
        ],
    );
    leave_loop(&mut f, (part, next), value, code);
    pointer(&mut f, part);
    push(
        &mut f,
        &[
            I::LocalGet(value),
            I::LocalGet(code),
            I::I32Const((LOOP - 1).cast_signed()),
            I::I32And,
            I::CallIndirect {
                type_index: TY_APPLY,
                table_index: 0,
            },
            I::LocalSet(value),
            I::Else,
        ],
    );
    pass_on(&mut f, part, place);
    push(
        &mut f,
        &[
            I::End,
            I::End,
            I::LocalGet(next),
            I::LocalSet(part),
            I::Br(0),
            I::End,
            I::Unreachable,
            I::End,
        ],
    );
    f
}
