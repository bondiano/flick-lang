//! Items that a loop or `List.at` finds and that stay in their list.
//!
//! Most code only reads some fields of such an item. It reads them where the list has
//! them then, whether that keeps the fields side by side or objects: the slot of the
//! item holds what keeps the list, and two locals tell where the fields are. Dropping
//! the slot drops that instead of an item.
//!
//! The interpreter needs the item itself, so the code cannot be left as long as it is in
//! use. That is why nothing that could run for long comes before its last use.

use std::collections::{BTreeMap, BTreeSet};

use flick_vm_core::flat::ITEM_HEADER_WORDS;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::address;
use super::emit::{FIRST_SLOT, set_slot};
use super::flat_items::{emit_read_item, is_flat, push_place};
use super::item_views::{ITEM_POINTER, emit_read, push_header};
use super::linear::{Held, held_before};
use super::strings::NAME_FIELD;
use crate::opcode::{CompiledFunction, Instr};

/// The most items of a function that get locals.
const MOST_ITEMS: usize = 8;

/// The items of a function that stay in their lists.
#[derive(Default)]
pub(in super::super) struct Found {
    /// Which of the items each slot holds.
    items: BTreeMap<usize, u32>,
    /// The instructions before which one of the slots holds an item.
    in_use: BTreeSet<usize>,
    /// The first of the `i64` locals with the headers. Each is a pointer to the item or an
    /// [`ITEM_POINTER`] with the word of its header.
    pub(in super::super) headers: u32,
    /// The first of the `i32` locals with the addresses of the fields, less that of the
    /// first slot of an object.
    pub(in super::super) places: u32,
}

impl Found {
    pub(in super::super) fn of(function: &CompiledFunction, is_cut: bool) -> Self {
        let mut found = Self::default();
        let mut held = None;
        for (pc, instr) in function.instructions.iter().enumerate() {
            let (Instr::ListGetBranch {
                dst: Some(item),
                some_pc,
                ..
            }
            | Instr::SeqNextBranch {
                dst: Some(item),
                some_pc,
                ..
            }) = *instr
            else {
                continue;
            };
            let held = held.get_or_insert_with(|| held_before(function, usize::MAX));
            let Some(slots) = slots_of(function, held, pc, item) else {
                continue;
            };
            let in_use: Vec<_> = (held.iter())
                .filter(|(_, held)| !held.is_disjoint(&slots))
                .map(|(&pc, _)| pc)
                .collect();
            let is_short = |&pc: &usize| is_short(&function.instructions[pc], pc, is_cut);
            if some_pc <= pc || !in_use.iter().all(is_short) {
                continue;
            }
            let at = found.count();
            found.items.extend(slots.into_iter().map(|slot| (slot, at)));
            found.in_use.extend(in_use);
            if found.count() == MOST_ITEMS as u32 {
                break;
            }
        }
        found
    }

    /// How many items there are.
    pub(in super::super) fn count(&self) -> u32 {
        self.items.values().max().map_or(0, |last| last + 1)
    }

    /// Whether the code cannot be left before the instruction at `pc`.
    pub(in super::super) fn is_in_use(&self, pc: usize) -> bool {
        self.in_use.contains(&pc)
    }
}

/// The slots that hold the item that the instruction at `found` puts into `item`, when
/// all that uses them reads a field or drops the item. Only the instructions that are
/// reached have something in `held`.
fn slots_of(
    function: &CompiledFunction,
    held: &BTreeMap<usize, Held>,
    found: usize,
    item: usize,
) -> Option<BTreeSet<usize>> {
    let mut slots = BTreeSet::from([item]);
    let mut known = 0;
    while known < slots.len() {
        known = slots.len();
        for instr in held.keys().map(|&pc| &function.instructions[pc]) {
            if let Instr::Move { dst, src } | Instr::Dup { dst, src } = instr
                && slots.contains(src)
            {
                slots.insert(*dst);
            }
        }
    }
    if function.params.iter().any(|param| slots.contains(param)) {
        return None;
    }
    let is_use = |&pc: &usize| {
        let instr = &function.instructions[pc];
        let (mut reads, mut writes) = (0, 0);
        instr.for_each_read_slot(|slot| reads += usize::from(slots.contains(&slot)));
        instr.for_each_write_slot(|slot| writes += usize::from(slots.contains(&slot)));
        match instr {
            _ if pc == found => reads == 0,
            _ if reads + writes == 0 => true,
            Instr::Move { .. } | Instr::Dup { .. } => reads == 1,
            Instr::Field { field, .. } | Instr::FieldSlot { field, .. } => {
                writes == 0 && field != NAME_FIELD
            }
            Instr::Project { .. } | Instr::ProjectOwned { .. } | Instr::Drop { .. } => writes == 0,
            _ => false,
        }
    };
    held.keys().all(is_use).then_some(slots)
}

/// Whether `instr` at `pc` takes no long time and goes on after that. Where a function
/// `is_cut`, it ends with a failed match, and the interpreter goes on there.
fn is_short(instr: &Instr, pc: usize, is_cut: bool) -> bool {
    let mut goes_back = false;
    instr.for_each_pc_target(|target| goes_back |= target <= pc);
    !goes_back
        && match instr {
            Instr::MatchFail => !is_cut,
            Instr::Dup { .. }
            | Instr::Move { .. }
            | Instr::Drop { .. }
            | Instr::Literal { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Construct { .. }
            | Instr::Record { .. }
            | Instr::Closure { .. }
            | Instr::Primitive { .. }
            | Instr::LoadPool { .. }
            | Instr::UnpackOwned { .. }
            | Instr::GuardInlined { .. }
            | Instr::Jump { .. }
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::CompareOrdBranch { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::SwitchTag(_)
            | Instr::Return { .. }
            | Instr::ReturnUnit => true,
            _ => false,
        }
}

/// Emits `instr` if it reads a field of an item that stays in its list.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    let (Instr::Field { object, .. }
    | Instr::FieldSlot { object, .. }
    | Instr::Project { object, .. }
    | Instr::ProjectOwned { object, .. }) = instr
    else {
        return false;
    };
    let Some(&at) = em.found.items.get(object) else {
        return false;
    };
    emit_read(em, instr, em.found.headers + at, em.found.places + at);
    if matches!(instr, Instr::ProjectOwned { .. }) {
        em.drop_value(em.slot(*object));
    }
    true
}

/// Goes on at `start` with the item `s_i32_2` of the list at `s_i32_1` in the slot
/// `item`. The local `owner` is what keeps the list.
pub(super) fn emit_go_on(em: &mut FnEmitter<'_, '_>, start: usize, item: usize, owner: u32) {
    let Some(&at) = em.found.items.get(&item) else {
        let found = em.s_i64_1;
        emit_read_item(em, found);
        em.drop_value(owner);
        em.f.instruction(&I::LocalGet(found));
        set_slot(em, item);
        em.go_to(start);
        return;
    };
    let (header, place) = (em.found.headers + at, em.found.places + at);
    let (object, at) = (em.s_i32_1, em.s_i32_2);
    push_ops(em, &is_flat(object));
    em.push_if(BlockType::Empty);
    push_place(&mut em.f, object, at);
    // the fields of an object come after its header, which these do not have
    let before = -(ITEM_HEADER_WORDS as i32) * 8;
    push_ops(em, &[I::I32Const(before), I::I32Add, I::LocalSet(place)]);
    push_header(em, object);
    push_ops(
        em,
        &[I::I64Const(ITEM_POINTER), I::I64Or, I::LocalSet(header)],
    );
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::LocalGet(at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(header),
        ],
    );
    address(&mut em.f, header);
    em.f.instruction(&I::LocalSet(place));
    em.pop_end();
    em.f.instruction(&I::LocalGet(owner));
    set_slot(em, item);
    em.jump_to_pc(start);
}

#[cfg(test)]
mod tests {
    use super::Found;
    use crate::opcode::{CompiledFunction, FunctionDebug, Instr};

    fn project(dst: usize, object: usize) -> Instr {
        Instr::Project {
            dst,
            object,
            field: 0,
        }
    }

    /// Whether the item in the slot 2 stays in the list in the slot 1, with `code` for
    /// it from 1 on.
    fn stays(code: &[Instr], is_cut: bool) -> bool {
        let find = Instr::ListGetBranch {
            dst: Some(2),
            index: 0,
            list: 1,
            some_pc: 1,
            none_pc: 1 + code.len(),
        };
        let mut instructions = vec![find];
        instructions.extend(code.iter().cloned());
        instructions.push(Instr::ReturnUnit);
        let function = CompiledFunction {
            params: vec![0, 1, 3],
            slots: 8,
            instructions,
            spans: Vec::new(),
            reserve: None,
            block_len: Box::default(),
            debug: FunctionDebug::default(),
        };
        let found = Found::of(&function, is_cut);
        assert_eq!(found.is_in_use(1), found.count() == 1);
        found.count() == 1
    }

    #[test]
    fn an_item_that_is_only_read_stays_in_its_list() {
        let (drop, give) = (Instr::Drop { src: 2 }, |value| Instr::Return { value });
        let copy = |dst, src| Instr::Dup { dst, src };
        assert!(stays(&[project(4, 2), drop.clone(), give(4)], false));
        // with other work between, in another slot or left when the function returns
        assert!(stays(
            &[copy(5, 3), project(4, 2), drop.clone(), give(4)],
            false
        ));
        let moved = Instr::Move { dst: 6, src: 2 };
        assert!(stays(
            &[moved, project(4, 6), Instr::Drop { src: 6 }, give(4)],
            false
        ));
        assert!(stays(&[project(4, 2), give(4)], false));
        // it is the result, or in use while something else runs
        assert!(!stays(&[project(4, 2), give(2)], false));
        let call = Instr::Call {
            dst: 7,
            code: 0,
            args: vec![4],
        };
        let read = project(4, 2);
        assert!(!stays(
            &[read.clone(), call.clone(), drop.clone(), give(7)],
            false
        ));
        assert!(stays(&[read, drop, call, give(7)], false));
        // the interpreter goes on after such an end
        assert!(stays(&[Instr::MatchFail], false));
        assert!(!stays(&[Instr::MatchFail], true));
    }
}
