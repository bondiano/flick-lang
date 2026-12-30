//! Literals of strings and of `BigInt`. The host makes the text of one, so a call that
//! comes back to a literal keeps its object instead of making it again.

use flick_vm_core::flat::FlatVal;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_CALL, mem0};
use super::counts::{COUNT, NEW_POINTER, address, push};
use super::strings::emit_return_after_bailout;
use super::{FN_LITERAL, FN_STRING, IMP_KEEP, IMP_TEXT};

/// The place under which the machine gets the literals that a call kept.
const PLACE: u32 = u32::MAX;

/// The calls of one instance. After that, the number of a call would be that of an empty
/// cache, or of an older call.
pub(super) const MOST_CALLS: u32 = u32::MAX - 1;

const ADDRESS: i64 = u32::MAX as i64;

/// Takes the literals out of what a call `kept`.
pub(super) fn take_literals(kept: &mut Vec<(u32, [u64; 2])>) -> Vec<FlatVal> {
    kept.extract_if(.., |(place, _)| *place == PLACE)
        .map(|(_, [literal, _])| FlatVal::from_raw(literal))
        .collect()
}

/// The number the host knows the literal `text` by.
pub(super) fn number_of(em: &mut FnEmitter<'_, '_>, text: &str) -> i64 {
    let literals = &mut em.ctx.heap.host.literals;
    let known = literals.iter().position(|known| known == text);
    let at = known.unwrap_or_else(|| {
        literals.push(text.to_owned());
        literals.len() - 1
    });
    i64::try_from(at).expect("literals fit i64")
}

/// Makes the object of the literal that `op` makes of its number, and the next value of
/// its `cache`. The cache has the number of the last call that needed the literal above
/// the address of the object, which is 0 at the first time: many a call has no second.
pub(super) fn literal() -> Body {
    let (op, number, cache, object) = (0, 1, 2, 3);
    let mut f = Body::new(3, [(1, ValType::I64)]);
    push(
        &mut f,
        &[
            I::LocalGet(op),
            I::LocalGet(number),
            I::I64Const(0),
            I::Call(IMP_TEXT),
            I::Call(FN_STRING),
            I::LocalTee(object),
            I::I64Eqz,
            I::LocalGet(cache),
            I::GlobalGet(GL_CALL),
            I::I64Ne,
            I::I32Or,
            I::If(BlockType::Empty),
            I::LocalGet(object),
            I::GlobalGet(GL_CALL),
            I::Return,
            I::End,
        ],
    );
    address(&mut f, object);
    push(
        &mut f,
        &[
            I::I32Const(2),
            I::I32Store(mem0(COUNT, 2)),
            I::I32Const(PLACE.cast_signed()),
            I::LocalGet(object),
            I::I64Const(0),
            I::Call(IMP_KEEP),
            I::Drop,
            I::LocalGet(object),
            I::LocalGet(object),
            I::I64Const(ADDRESS),
            I::I64And,
            I::GlobalGet(GL_CALL),
            I::I64Or,
            I::End,
        ],
    );
    f
}

/// Sets `dst` to the object that `op` makes of the literal `text`.
pub(super) fn emit_literal(em: &mut FnEmitter<'_, '_>, dst: usize, op: i32, text: &str) {
    let number = number_of(em, text);
    let heap = &mut em.ctx.heap;
    let cache = *heap.literals.entry((op, number)).or_insert_with(|| {
        heap.next_cache += 1;
        heap.next_cache - 1
    });
    let value = em.slot(dst);
    push_ops(
        em,
        &[
            I::GlobalGet(cache),
            I::GlobalGet(GL_CALL),
            I::I64Xor,
            I::LocalTee(value),
            I::I64Const(1),
            I::I64Sub,
            I::I64Const(ADDRESS),
            I::I64LtU,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(NEW_POINTER),
            I::I64Or,
            I::LocalSet(value),
        ],
    );
    em.dup_value(value);
    em.push_else();
    push_ops(
        em,
        &[
            I::I32Const(op),
            I::I64Const(number),
            I::GlobalGet(cache),
            I::Call(FN_LITERAL),
            I::GlobalSet(cache),
            I::LocalSet(value),
        ],
    );
    emit_return_after_bailout(em);
    em.pop_end();
}
