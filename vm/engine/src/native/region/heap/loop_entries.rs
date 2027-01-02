//! Entries for the loops of a program.
//!
//! The interpreter calls the code of a loop for each turn. When that code is
//! native, so is a function that has nothing but the loop, and the machine
//! enters it instead. It returns [`FlatVal::UNINIT`] between two turns once it
//! took its share of the fuel. As each turn gets the same arguments, the machine
//! goes on with the loop as it likes, and a bailout undoes only that share.

use std::collections::BTreeMap;
use std::sync::Arc;

use flick_vm_core::flat::FlatVal;
use flick_vm_core::flat::native_objects::state;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_FUEL, GL_STATE, mem0};
use crate::opcode::{CompiledFunction, FunctionDebug, Instr, Prepared as EnginePrepared};

/// The function for a loop, by the code and the number of the loop.
pub(crate) type LoopEntries = BTreeMap<(usize, usize), usize>;

/// Adds a function for each loop after those of the program.
pub(super) fn add_loops(bytecode: &mut Arc<EnginePrepared>) -> LoopEntries {
    let first = bytecode.functions.len();
    let mut entries = LoopEntries::new();
    let mut added = Vec::new();
    for instr in (bytecode.functions.iter()).flat_map(|function| &function.instructions) {
        let Instr::Loop { id, code, args, .. } = instr else {
            continue;
        };
        entries.entry((*code, *id)).or_insert_with(|| {
            added.push(function_of(*id, *code, args.len()));
            first + added.len() - 1
        });
    }
    if !added.is_empty() {
        Arc::make_mut(bytecode).functions.extend(added);
    }
    entries
}

fn function_of(id: usize, code: usize, args: usize) -> CompiledFunction {
    let instructions = vec![
        Instr::Loop {
            dst: args,
            id,
            code,
            args: (0..args).collect(),
        },
        Instr::Return { value: args },
    ];
    CompiledFunction {
        params: (0..args).collect(),
        slots: args + 1,
        spans: vec![None; instructions.len()],
        instructions,
        reserve: None,
        block_len: Box::default(),
        debug: FunctionDebug::default(),
    }
}

/// Returns to the machine before the next turn with the arguments `args` when
/// the loop had its share of the fuel, if this function is one for a loop.
pub(super) fn emit_pause(em: &mut FnEmitter<'_, '_>, args: &[usize]) {
    if !em.ctx.heap.loops.contains(&em.code) {
        return;
    }
    push_ops(
        em,
        &[
            I::GlobalGet(GL_FUEL),
            I::GlobalGet(GL_STATE),
            I::I64Load(mem0(state::PAUSE as u64 * 8, 3)),
            I::I64LtS,
        ],
    );
    em.push_if(BlockType::Empty);
    for &arg in args {
        em.drop_value(em.slot(arg));
    }
    let pause = FlatVal::UNINIT.raw().cast_signed();
    push_ops(em, &[I::I64Const(pause), I::Return]);
    em.pop_end();
}
