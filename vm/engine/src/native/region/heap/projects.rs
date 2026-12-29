//! Reading a value inside of an object by its place.
//!
//! Nearly all objects that code reads this way are closures, and what a test of a
//! pattern gives. A list can be there too, and finding its items takes much more code,
//! which is in one function for all of them.

use std::collections::BTreeSet;

use flick_vm_core::flat::OBJ_CLOSURE;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::{dup, push};
use super::emit::{
    FIRST_SLOT, SLOTS, bail_if, emit_no_constructor, emit_object_kind, keep_value, set_copy,
};
use super::flat_items::is_flat;
use super::lists::find_items;
use super::objects::give_up;
use super::{FN_ITEM, FN_LIST_ITEM};
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};

const EMPTY: BlockType = BlockType::Empty;

/// The functions of closures that have values.
pub(super) fn with_values(bytecode: &EnginePrepared) -> BTreeSet<usize> {
    (bytecode
        .functions
        .iter()
        .flat_map(|function| &function.instructions))
    .filter_map(|instr| match instr {
        Instr::Closure { code, captures, .. } if !captures.is_empty() => Some(*code),
        _ => None,
    })
    .collect()
}

/// The slots of a function that most likely never hold a list: those that only tests
/// set, and the closure `of_closure` runs. The code bails out where one does.
pub(in super::super) fn without_lists(
    function: &CompiledFunction,
    of_closure: bool,
) -> BTreeSet<usize> {
    let (mut found, mut others) = (BTreeSet::new(), BTreeSet::new());
    others.extend(&function.params);
    for instr in &function.instructions {
        let slots = if matches!(instr, Instr::Match { .. }) {
            &mut found
        } else {
            &mut others
        };
        instr.for_each_write_slot(|slot| {
            slots.insert(slot);
        });
    }
    found.retain(|slot| !others.contains(slot));
    if of_closure {
        found.extend(function.params.first());
    }
    found
}

/// Emits `instr` if it reads a value by its place.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match *instr {
        Instr::Project { dst, object, field } => emit_project(em, dst, object, field),
        Instr::ProjectOwned { dst, object, field } => {
            let kept = keep_value(em, object);
            emit_project(em, dst, object, field);
            em.drop_value(kept);
        }
        _ => return false,
    }
    true
}

fn emit_project(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, field: usize) {
    let index = i32::try_from(field).expect("field fits i32");
    let (value, to) = (em.slot(object), em.slot(dst));
    em.f.instruction(&I::LocalGet(value));
    emit_object_kind(em);
    em.f.instruction(&I::Drop);
    emit_no_constructor(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_CLOSURE)),
            I::I32Ne,
            I::I32And,
        ],
    );
    let can_be_list = !em.without_lists.contains(&object);
    if can_be_list {
        let is_clean = em.f.is_clean;
        em.push_if(EMPTY);
        push_ops(
            em,
            &[
                I::LocalGet(value),
                I::I32Const(index),
                I::Call(FN_LIST_ITEM),
                I::LocalTee(to),
                I::I64Eqz,
            ],
        );
        bail_if(em);
        em.push_else();
        em.f.is_clean = is_clean;
    } else {
        bail_if(em);
    }
    push_ops(
        em,
        &[
            I::I32Const(index),
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32GeU,
        ],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT + 8 * field as u64, 3)),
        ],
    );
    set_copy(em, dst);
    if can_be_list {
        em.pop_end();
    }
}

/// Takes a list, which the caller keeps, and an index. Returns the item there, with a
/// count for the reader, or 0 after a bailout. Only a module that `makes` objects can
/// give an item of a flat list.
pub(super) fn list_item(makes: bool) -> Body {
    let (list, at, object, first, len, value) = (0, 1, 2, 3, 4, 5);
    let mut f = Body::new(2, [(3, ValType::I32), (1, ValType::I64)]);
    find_items(&mut f, list, object, first, len, value);
    push(
        &mut f,
        &[I::LocalGet(at), I::LocalGet(len), I::I32GeU, I::If(EMPTY)],
    );
    give_up(&mut f, I::I64Const(0));
    push(
        &mut f,
        &[
            I::End,
            I::LocalGet(at),
            I::LocalGet(first),
            I::I32Add,
            I::LocalSet(at),
        ],
    );
    push(&mut f, &is_flat(object));
    f.instruction(&I::If(EMPTY));
    if makes {
        let item = [I::LocalGet(object), I::LocalGet(at), I::I32Const(0)];
        push(&mut f, &item);
        push(&mut f, &[I::Call(FN_ITEM), I::Return]);
    } else {
        give_up(&mut f, I::I64Const(0));
    }
    push(
        &mut f,
        &[
            I::End,
            I::LocalGet(object),
            I::LocalGet(at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(value),
        ],
    );
    dup(&mut f, value, first);
    push(&mut f, &[I::LocalGet(value), I::End]);
    f
}
