//! Functions that find an item where its list has it.
//!
//! An item of a list that keeps the fields side by side is no object, so a
//! function gets one made for it. But most functions that a list function applies
//! only read some fields of the item or replace them. Those are compiled a second
//! time, for an item that stays in its list: instead of a pointer to it they take
//! the address of its fields with that of the header all items have.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::ListCallbackIntrinsic as Op;
use flick_vm_core::flat::native_objects::NEW_OBJECT_GEN;
use flick_vm_core::flat::{FieldId, FlatVal, OBJ_RECORD, OBJ_TAGGED};
use wasm_encoder::Instruction as I;

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::callees::{applied_elsewhere, callee};
use super::emit::{
    FIRST_SLOT, SLOTS, bail_if, emit_expect_object, emit_field_index, push_field, set_copy,
    set_slot,
};
use super::item_calls::{OBJECT, mode};
use super::make::emit_set_fields;
use super::select::HeapPlan;
use super::strings::NAME_FIELD;
use crate::opcode::{CompiledFunction, Instr};

/// A pointer to the header of the items in a list. No object starts there, and it
/// is not counted, as it does not look like a pointer to a new object.
pub(super) const ITEM_POINTER: i64 = FlatVal::ptr(0, NEW_OBJECT_GEN ^ 1).raw().cast_signed();

/// The longest function that is worth a second version: the others spend their time
/// on something else than what they take.
pub(super) const MOST_INSTRUCTIONS: usize = 64;

/// An item in the version of a function for one that stays in its list.
pub(in super::super) struct ItemInList {
    /// The slots that can hold it.
    pub(in super::super) slots: Vec<usize>,
    /// The local with the address of its fields, less that of the first slot of an
    /// object.
    pub(in super::super) place: u32,
}

/// How a version of a function takes its arguments. The function itself takes
/// objects, which it drops.
#[derive(Clone, Default)]
pub(in super::super) struct Takes {
    /// The slots that can hold each of the items that stay in their list, which are its
    /// last arguments.
    pub(in super::super) items: Vec<Vec<usize>>,
    /// The slot of the closure, when that stays with the caller.
    pub(in super::super) closure: Option<usize>,
}

/// Which version of a function: its code, how many items stay in their list and
/// whether the closure stays with the caller.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Kind {
    pub(super) code: usize,
    pub(super) items: usize,
    pub(super) closure: bool,
}

impl Kind {
    /// The version of a comparer for two items of a list.
    pub(super) const fn comparing(code: usize) -> Self {
        Self {
            code,
            items: 2,
            closure: false,
        }
    }

    /// Whether code that gets a closure without knowing it can apply this one to an item
    /// in a list.
    pub(super) const fn is_applied(&self) -> bool {
        self.items == 1 && !self.closure
    }
}

/// Another version of a function.
pub(super) struct Version {
    pub(super) takes: Takes,
    /// Whether it replaces fields of an item in a list or returns that.
    pub(super) changes: bool,
    /// Its place in the module.
    pub(super) function: u32,
}

/// The versions of functions that some list function can use. They have no place in
/// the module yet.
pub(super) fn versions(plan: &HeapPlan) -> BTreeMap<Kind, Version> {
    let functions = &plan.bytecode.functions;
    let codes = || plan.regions.functions.iter().copied();
    let mut kinds = BTreeSet::new();
    let mut applies_any = false;
    for function in codes().map(|code| &functions[code]) {
        for instr in &function.instructions {
            let Instr::ListCb { op, args, .. } = instr else {
                continue;
            };
            if let Some(callee) = callee(&plan.bytecode, function, *op, args[0]) {
                let function = &functions[callee.code];
                // an item that is an object goes to the function itself then
                let in_list =
                    |items: Vec<Vec<_>>| mode(*op, changes(function, &items[0])) != OBJECT;
                let stays = *op != Op::FoldRight && item_slots(function, 1).is_some_and(in_list);
                kinds.insert(Kind {
                    code: callee.code,
                    items: usize::from(stays),
                    closure: callee.can_lend(function),
                });
            } else {
                applies_any = true;
            }
        }
    }
    if applies_any {
        let elsewhere = applied_elsewhere(plan);
        let closures =
            codes().filter(|code| functions[*code].params.len() == 2 && elsewhere.contains(code));
        kinds.extend(closures.map(|code| Kind {
            code,
            items: 1,
            closure: false,
        }));
    }
    kinds.extend(
        (plan.comparers.iter())
            .map(|comparer| Kind::comparing(comparer.direct))
            .filter(|kind| {
                let slots = item_slots(&functions[kind.code], kind.items);
                let only_reads = |item: &Vec<_>| !changes(&functions[kind.code], item);
                slots.is_some_and(|items| items.iter().all(only_reads))
            }),
    );
    kinds
        .into_iter()
        .filter(|kind| (kind.items > 0 || kind.closure) && !plan.cut.at_start.contains(&kind.code))
        .filter_map(|kind| {
            let function = &functions[kind.code];
            let items = item_slots(function, kind.items)?;
            let version = Version {
                changes: items.iter().any(|item| changes(function, item)),
                takes: Takes {
                    items,
                    closure: kind.closure.then_some(function.params[0]),
                },
                function: 0,
            };
            Some((kind, version))
        })
        .collect()
}

/// The slots of `function` that hold each of the last `items` arguments, `None` when
/// one has to be an object.
fn item_slots(function: &CompiledFunction, items: usize) -> Option<Vec<Vec<usize>>> {
    if items == 0 {
        return Some(Vec::new());
    }
    if function.params.len() < 2 || function.instructions.len() > MOST_INSTRUCTIONS {
        return None;
    }
    let first = function.params.len().checked_sub(items)?;
    (function.params[first..].iter())
        .map(|&item| slots_of(function, item))
        .collect()
}

/// The slots that hold the `item` of `function` when that can stay in its list.
fn slots_of(function: &CompiledFunction, item: usize) -> Option<Vec<usize>> {
    let mut slots = vec![item];
    let mut known = 0;
    while known < slots.len() {
        known = slots.len();
        for instr in &function.instructions {
            // the changed item is in the same place
            if let Instr::Update { dst, object, .. } = instr
                && slots.contains(object)
                && !slots.contains(dst)
            {
                slots.push(*dst);
            }
        }
    }
    let stays = |instr| can_stay(instr, &slots);
    function.instructions.iter().all(stays).then_some(slots)
}

/// Whether `instr` needs no object for the item in `slots`.
fn can_stay(instr: &Instr, slots: &[usize]) -> bool {
    let (mut reads, mut writes) = (0, 0);
    instr.for_each_read_slot(|slot| reads += usize::from(slots.contains(&slot)));
    instr.for_each_write_slot(|slot| writes += usize::from(slots.contains(&slot)));
    let is_only = |object: &usize| reads == 1 && slots.contains(object);
    match instr {
        Instr::Update { object, .. } if is_only(object) => true,
        Instr::Field { field, .. } | Instr::FieldSlot { field, .. } => {
            writes == 0 && (reads == 0 || field != NAME_FIELD)
        }
        Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::UnpackOwned { .. }
        | Instr::Drop { .. }
        | Instr::Return { .. } => writes == 0,
        // there is no block to take
        Instr::DropReuse { object, .. }
        | Instr::Reuse { object, .. }
        | Instr::ReuseRecord { object, .. } => writes == 0 && (reads == 0 || is_only(object)),
        _ => reads + writes == 0,
    }
}

/// Whether `function` replaces fields of the item in `slots` or returns the item.
fn changes(function: &CompiledFunction, slots: &[usize]) -> bool {
    (function.instructions.iter()).any(|instr| match instr {
        Instr::Update { object, .. } => slots.contains(object),
        Instr::Return { value } => slots.contains(value),
        _ => false,
    })
}

/// Leaves the word in the heap of the header that the items of the flat list at
/// `object` have.
pub(super) fn push_header(em: &mut FnEmitter<'_, '_>, object: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
        ],
    );
}

/// Leaves where the item `at` of the flat list at `object` is: the word of its
/// header, and above it that of its fields, less the size of a header.
pub(super) fn push_item_in_list(em: &mut FnEmitter<'_, '_>, object: u32, at: &[I<'_>]) {
    push_header(em, object);
    push_header(em, object);
    push_ops(em, at);
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::I64ExtendI32U,
            I::I64Add,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
        ],
    );
}

/// Sets the local `place` to the address of the fields of the local `item`, which
/// [`push_item_in_list`] made, less that of the first slot of an object.
pub(super) fn emit_find_fields(em: &mut FnEmitter<'_, '_>, item: u32, place: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(item),
            I::I64Const(32),
            I::I64ShrU,
            I::I32WrapI64,
            I::I32Const(3),
            I::I32Shl,
            I::LocalSet(place),
        ],
    );
}

/// Takes the arguments of the function apart.
pub(in super::super) fn emit_start(em: &mut FnEmitter<'_, '_>) {
    for at in 0..em.view.len() {
        let ItemInList { slots, place } = &em.view[at];
        let (item, place) = (em.slot(slots[0]), *place);
        emit_find_fields(em, item, place);
        push_ops(
            em,
            &[
                I::LocalGet(item),
                I::I64Const(0xffff_ffff),
                I::I64And,
                I::I64Const(ITEM_POINTER),
                I::I64Or,
                I::LocalSet(item),
            ],
        );
    }
}

/// Emits `instr` if it uses an item that stays in its list.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    let (Instr::Drop { src: object }
    | Instr::Field { object, .. }
    | Instr::FieldSlot { object, .. }
    | Instr::Project { object, .. }
    | Instr::ProjectOwned { object, .. }
    | Instr::Update { object, .. }) = instr
    else {
        return false;
    };
    let Some(view) = em.view.iter().find(|view| view.slots.contains(object)) else {
        return false;
    };
    let place = view.place;
    match instr {
        Instr::Drop { .. } => {}
        Instr::Update {
            dst,
            object,
            labels,
            values,
        } => {
            let item = em.slot(*object);
            em.f.instruction(&I::LocalGet(item));
            emit_expect_object(em, OBJ_RECORD);
            emit_set_fields(em, place, labels, values);
            em.f.instruction(&I::LocalGet(item));
            set_slot(em, *dst);
        }
        _ => emit_read(em, instr, em.slot(*object), place),
    }
    true
}

/// Emits `instr`, if it reads a field, for an item with the fields at `place`. The
/// local `header` is an [`ITEM_POINTER`] with the word of its header, which does for all
/// that asks what the item is.
pub(super) fn emit_read(em: &mut FnEmitter<'_, '_>, instr: &Instr, header: u32, place: u32) {
    match instr {
        Instr::Field { dst, field, .. } | Instr::FieldSlot { dst, field, .. } => {
            em.f.instruction(&I::LocalGet(header));
            emit_expect_object(em, OBJ_RECORD);
            emit_field_index(em, FieldId::intern(field));
            push_field(em, place);
            em.f.instruction(&I::I64Load(mem0(FIRST_SLOT, 3)));
            set_copy(em, *dst);
        }
        Instr::Project { dst, field, .. } | Instr::ProjectOwned { dst, field, .. } => {
            let index = i32::try_from(*field).expect("field fits i32");
            em.f.instruction(&I::LocalGet(header));
            emit_expect_object(em, OBJ_TAGGED);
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
            let offset = FIRST_SLOT + 8 * *field as u64;
            push_ops(em, &[I::LocalGet(place), I::I64Load(mem0(offset, 3))]);
            set_copy(em, *dst);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::{MOST_INSTRUCTIONS, changes, item_slots};
    use crate::opcode::{CompiledFunction, FunctionDebug, Instr};

    /// A function of a closure in the slot 0 and an item in the slot 1.
    fn function(instructions: Vec<Instr>) -> CompiledFunction {
        CompiledFunction {
            params: vec![0, 1],
            slots: 4,
            instructions,
            spans: Vec::new(),
            reserve: None,
            block_len: Box::default(),
            debug: FunctionDebug::default(),
        }
    }

    #[test]
    fn an_item_stays_in_its_list_when_only_its_fields_are_used() {
        let read = Instr::Project {
            dst: 2,
            object: 1,
            field: 0,
        };
        let update = Instr::Update {
            dst: 3,
            object: 1,
            labels: vec!["total".into()],
            values: vec![2],
        };
        let give = |value| Instr::Return { value };

        let reads = function(vec![read.clone(), Instr::Drop { src: 1 }, give(2)]);
        assert_eq!(item_slots(&reads, 1), Some(vec![vec![1]]));
        assert!(!changes(&reads, &[1]));

        let replaces = function(vec![read, update, give(3)]);
        assert_eq!(item_slots(&replaces, 1), Some(vec![vec![1, 3]]));
        assert!(changes(&replaces, &[1, 3]));

        let keeps = function(vec![Instr::Move { dst: 2, src: 1 }, give(2)]);
        assert_eq!(item_slots(&keeps, 1), None);
    }

    #[test]
    fn a_comparer_takes_two_items_from_their_list() {
        let read = |dst, object| Instr::Project {
            dst,
            object,
            field: 0,
        };
        let compared = function(vec![read(2, 0), read(3, 1), Instr::Return { value: 2 }]);
        assert_eq!(item_slots(&compared, 2), Some(vec![vec![0], vec![1]]));

        let gives = function(vec![read(2, 0), Instr::Return { value: 1 }]);
        assert_eq!(item_slots(&gives, 2), Some(vec![vec![0], vec![1]]));
        assert!(changes(&gives, &[1]));
    }

    #[test]
    fn a_function_of_some_lines_has_a_version_for_items_in_lists() {
        let read = Instr::Project {
            dst: 2,
            object: 1,
            field: 0,
        };
        let long = function(vec![read.clone(); MOST_INSTRUCTIONS]);
        assert!(MOST_INSTRUCTIONS >= 40 && item_slots(&long, 1).is_some());
        let longer = function(vec![read; MOST_INSTRUCTIONS + 1]);
        assert_eq!(item_slots(&longer, 1), None);
    }
}
