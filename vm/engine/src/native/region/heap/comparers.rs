//! The functions that a sort may call to compare two items.

use std::collections::BTreeMap;

use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::layout::mem0;
use super::counts::{address, dup, push};
use super::cut::Cut;
use super::emit::FIRST_SLOT;
use super::item_views::{Kind, Version};
use crate::opcode::{Instr, Prepared as EnginePrepared};

const EMPTY: BlockType = BlockType::Empty;

/// A function that compares two items, for the closures with one code.
pub(super) struct Comparer {
    /// The code of the closures.
    pub(super) closure: usize,
    captures: usize,
    /// The code that takes the captures and both items.
    pub(super) direct: usize,
}

/// The comparers that native code can call.
pub(super) fn comparers(bytecode: &EnginePrepared, cut: &Cut) -> Vec<Comparer> {
    let mut found: BTreeMap<usize, Comparer> = BTreeMap::new();
    for (&(closure, captures), &direct) in &bytecode.binary_closures {
        let function = &bytecode.functions[direct];
        let takes = function.params.len();
        if takes == captures + 2
            && !cut.at_start.contains(&direct)
            && may_order(&function.instructions)
        {
            let comparer = Comparer {
                closure,
                captures,
                direct,
            };
            found.insert(closure, comparer);
        }
    }
    found.into_values().collect()
}

/// Whether the result of `instructions` may be an ordering. Any function of two
/// parameters has code that takes both, and a sort needs the code of all that may
/// come to it: what makes a number, a text or an object is no comparer.
fn may_order(instructions: &[Instr]) -> bool {
    let is_returned = |slot: usize| {
        let returns = |instr: &Instr| matches!(instr, Instr::Return { value } if *value == slot);
        instructions.iter().any(returns)
    };
    !instructions.iter().any(|instr| match instr {
        Instr::Binary { dst, .. }
        | Instr::Compute { dst, .. }
        | Instr::String { dst, .. }
        | Instr::Closure { dst, .. }
        | Instr::Record { dst, .. } => is_returned(*dst),
        Instr::Construct { dst, fields, .. } => !fields.is_empty() && is_returned(*dst),
        _ => false,
    })
}

/// The function that compares two items: it takes a closure, which it leaves, the
/// items and the place of the closure's code in `comparers`. For items that stay in
/// their list that place is after those of all comparers. Also returns how many stores
/// it has.
pub(super) fn compare(
    comparers: &[Comparer],
    func_index_by_code: &BTreeMap<usize, u32>,
    versions: &BTreeMap<Kind, Version>,
) -> (Body, usize) {
    let (closure, left, right, which) = (0, 1, 2, 3);
    let (object, counted, value) = (4, 5, 6);
    let mut f = Body::new(4, [(2, ValType::I32), (1, ValType::I64)]);
    let objects = (comparers.iter()).map(|comparer| Some(func_index_by_code[&comparer.direct]));
    let in_lists = (comparers.iter())
        .map(|comparer| versions.get(&Kind::comparing(comparer.direct)))
        .map(|version| version.map(|version| version.function));
    let functions: Vec<_> = objects.chain(in_lists).collect();
    for _ in 0..=functions.len() {
        f.instruction(&I::Block(EMPTY));
    }
    let count = u32::try_from(functions.len()).expect("functions fit u32");
    let targets: Vec<u32> = (0..count).collect();
    push(
        &mut f,
        &[
            I::LocalGet(which),
            I::I32WrapI64,
            I::BrTable(targets.into(), count),
            I::End,
        ],
    );
    let mut stores = 0;
    for (comparer, function) in comparers.iter().cycle().zip(functions) {
        let Some(function) = function else {
            push(&mut f, &[I::Unreachable, I::End]);
            continue;
        };
        if comparer.captures > 0 {
            address(&mut f, closure);
            f.instruction(&I::LocalSet(object));
        }
        for at in 0..comparer.captures {
            push(
                &mut f,
                &[
                    I::LocalGet(object),
                    I::I64Load(mem0(FIRST_SLOT + 8 * at as u64, 3)),
                    I::LocalTee(value),
                ],
            );
            dup(&mut f, value, counted);
            stores += 1;
        }
        push(
            &mut f,
            &[
                I::LocalGet(left),
                I::LocalGet(right),
                I::ReturnCall(function),
                I::End,
            ],
        );
    }
    push(&mut f, &[I::Unreachable, I::End]);
    (f, stores)
}

#[cfg(test)]
mod tests {
    use flick_core::ir::BinOp;
    use flick_core::ir::memory::ValueRep;

    use super::*;

    fn construct(dst: usize, fields: Vec<usize>) -> Instr {
        Instr::Construct {
            dst,
            tag: 0,
            fields,
            dicts: Vec::new(),
            rep: ValueRep::Cell,
            layout: None,
        }
    }

    #[test]
    fn only_a_result_that_may_be_an_ordering_makes_a_comparer() {
        let joined = Instr::Binary {
            dst: 2,
            op: BinOp::Concat,
            left: 0,
            right: 1,
        };
        let returns = |value| Instr::Return { value };
        assert!(!may_order(&[joined.clone(), returns(2)]));
        assert!(!may_order(&[construct(2, vec![0, 1]), returns(2)]));
        assert!(may_order(&[joined, construct(3, Vec::new()), returns(3)]));
        assert!(may_order(&[returns(1)]));
    }
}
