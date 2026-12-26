//! Class dictionaries: making one and taking a method out of it.

use std::collections::BTreeSet;

use flick_vm_core::flat::OBJ_DICT;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::arena::mem0;
use super::super::emit_call_ops::emit_indirect_apply;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::emit::{AUX, FIRST_SLOT, bail_if, emit_cached, emit_expect_object, set_slot};
use super::make::{emit_object, set_pointer};
use super::{IMP_METHOD, MOST_FIELDS};
use crate::flat_tables::dictionary_shape;
use crate::opcode::{Instr, PoolNodeKind, Prepared as EnginePrepared};

/// Whether each label of a dictionary with `entries` is there once.
pub(super) fn is_covered(bytecode: &EnginePrepared, entries: &[(usize, usize, bool)]) -> bool {
    let labels: BTreeSet<_> = (entries.iter())
        .map(|&(field, ..)| bytecode.dictionary_label_ids[field])
        .collect();
    labels.len() == entries.len() && entries.len() <= MOST_FIELDS
}

/// The fields that some dictionary of `bytecode` has a getter for.
pub(super) fn getters(bytecode: &EnginePrepared) -> BTreeSet<usize> {
    let made = (bytecode.functions.iter())
        .flat_map(|function| &function.instructions)
        .filter_map(|instr| match instr {
            Instr::Dictionary { entries, .. } => Some(entries),
            _ => None,
        })
        .flatten()
        .map(|&(field, _, getter)| (field, getter));
    let pooled = (bytecode.dict_pool.iter())
        .filter_map(|entry| match &entry.kind {
            PoolNodeKind::Dictionary { entries } => Some(entries),
            _ => None,
        })
        .flatten()
        .map(|&(field, getter, _)| (field, getter));
    (made.chain(pooled))
        .filter_map(|(field, getter)| getter.then_some(field))
        .collect()
}

pub(super) fn emit_dictionary(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    entries: &[(usize, usize, bool)],
) {
    let shape = dictionary_shape(entries, &em.ctx.bytecode.dictionary_label_ids);
    let values: Vec<_> = entries.iter().map(|&(_, slot, _)| em.slot(slot)).collect();
    emit_object(em, OBJ_DICT, 0, shape.raw(), 0, &values);
    set_pointer(em, dst);
}

/// Sets `dst` to the method `field` of `dictionary`, or to what its getter gives.
pub(super) fn emit_method(em: &mut FnEmitter<'_, '_>, dst: usize, dictionary: usize, field: usize) {
    let (object, entry) = (em.s_i32_1, em.s_i32_2);
    let (dictionary, method) = (em.slot(dictionary), em.slot(dst));
    em.f.instruction(&I::LocalGet(dictionary));
    emit_expect_object(em, OBJ_DICT);
    push_ops(em, &[I::LocalGet(object), I::I32Load(mem0(AUX, 2))]);
    emit_cached(em, |em| {
        let field = i32::try_from(field).expect("field fits i32");
        push_ops(em, &[I::I32Const(field), I::Call(IMP_METHOD)]);
    });
    push_ops(em, &[I::LocalTee(entry), I::I32Const(-1), I::I32Eq]);
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::LocalGet(entry),
            I::I32Const(1),
            I::I32ShrU,
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
        ],
    );
    set_slot(em, dst);
    push_ops(em, &[I::LocalGet(entry), I::I32Const(1), I::I32And]);
    let heap = em.ctx.heap.as_ref().expect("a module over the heap");
    if heap.getters.contains(&field) {
        em.push_if(BlockType::Empty);
        em.dup_value(method);
        em.dup_value(dictionary);
        emit_indirect_apply(em, method, method, dictionary, false);
        em.push_else();
        em.dup_value(method);
        em.pop_end();
    } else {
        bail_if(em);
        em.dup_value(method);
    }
}
