//! The way on with an item that a loop or `List.get` found.
//!
//! Most code only reads some fields of the item first, and drops it. When the list
//! keeps the fields side by side, those reads run on the item in the list, which then
//! needs no object, and the code goes on after them.

use flick_vm_core::flat::ITEM_HEADER_WORDS;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::emit::set_slot;
use super::flat_items::{emit_read_item, is_flat, push_place};
use super::item_views::{ITEM_POINTER, emit_read, push_header};
use super::strings::NAME_FIELD;
use crate::opcode::Instr;

/// Where the code that starts at `start` is done with the item in `item`, when it
/// only reads fields of it up to there. A read cannot replace the slot `list`, which is
/// still in use then.
fn reads_end(instructions: &[Instr], start: usize, item: usize, list: usize) -> Option<usize> {
    let mut written = vec![item, list];
    for (pc, instr) in instructions.iter().enumerate().skip(start) {
        let (dst, is_last) = match instr {
            Instr::Drop { src } if *src == item => return Some(pc + 1),
            Instr::Field {
                dst, object, field, ..
            }
            | Instr::FieldSlot {
                dst, object, field, ..
            } if *object == item && field != NAME_FIELD => (*dst, false),
            Instr::Project { dst, object, .. } if *object == item => (*dst, false),
            Instr::ProjectOwned { dst, object, .. } if *object == item => (*dst, true),
            _ => return None,
        };
        if written.contains(&dst) {
            return None;
        }
        if is_last {
            return Some(pc + 1);
        }
        written.push(dst);
    }
    None
}

/// Every place where [`emit_go_on`] can go on.
pub(in super::super) fn all_reads_ends(instructions: &[Instr]) -> impl Iterator<Item = usize> {
    instructions.iter().filter_map(|instr| match *instr {
        Instr::ListGetBranch {
            dst: Some(item),
            list,
            some_pc,
            ..
        }
        | Instr::SeqNextBranch {
            dst: Some(item),
            iterator: list,
            some_pc,
            ..
        } => reads_end(instructions, some_pc, item, list),
        _ => None,
    })
}

/// Goes on at `start` with the item `s_i32_2` of the list at `s_i32_1` in the slot
/// `item`. The local `owner` is what keeps the list, from the slot `list`.
pub(super) fn emit_go_on(
    em: &mut FnEmitter<'_, '_>,
    start: usize,
    item: usize,
    list: usize,
    owner: u32,
) {
    let instructions = &em.ctx.bytecode.functions[em.code].instructions;
    if let Some(end) = reads_end(instructions, start, item, list) {
        let reads = instructions[start..end].to_vec();
        let (object, at) = (em.s_i32_1, em.s_i32_2);
        let (header, place) = (em.s_i64_1, em.pc_local);
        let is_clean = em.f.is_clean;
        push_ops(em, &is_flat(object));
        em.push_if(BlockType::Empty);
        // a read can take the place of what the instruction got
        em.f.is_clean = false;
        push_place(&mut em.f, object, at);
        // the fields of an object come after its header, which these do not have
        let before = -(ITEM_HEADER_WORDS as i32) * 8;
        push_ops(em, &[I::I32Const(before), I::I32Add, I::LocalSet(place)]);
        push_header(em, object);
        push_ops(
            em,
            &[I::I64Const(ITEM_POINTER), I::I64Or, I::LocalSet(header)],
        );
        for read in &reads {
            emit_read(em, read, header, place);
        }
        em.drop_value(owner);
        em.go_to(end);
        em.pop_end();
        em.f.is_clean = is_clean;
    }
    let found = em.s_i64_1;
    emit_read_item(em, found);
    em.drop_value(owner);
    em.f.instruction(&I::LocalGet(found));
    set_slot(em, item);
    em.go_to(start);
}

#[cfg(test)]
mod tests {
    use super::reads_end;
    use crate::opcode::Instr;

    fn project(dst: usize, object: usize) -> Instr {
        Instr::Project {
            dst,
            object,
            field: 0,
        }
    }

    #[test]
    fn only_reads_up_to_the_drop_run_in_the_list() {
        let (item, list, drop) = (1, 0, Instr::Drop { src: 1 });
        let end = |code: &[Instr]| reads_end(code, 0, item, list);
        assert_eq!(end(&[project(2, 1), project(3, 1), drop.clone()]), Some(3));
        assert_eq!(end(&[drop.clone(), project(2, 3)]), Some(1));
        // another use, no end, and slots that are still in use
        assert_eq!(end(&[Instr::Move { dst: 2, src: 1 }, drop.clone()]), None);
        assert_eq!(end(&[project(2, 1)]), None);
        assert_eq!(end(&[project(list, 1), drop.clone()]), None);
        assert_eq!(end(&[project(2, 1), project(2, 1), drop]), None);
    }
}
