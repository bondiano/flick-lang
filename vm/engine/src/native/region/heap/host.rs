//! What region code asks the VM for while it runs.

use std::collections::BTreeMap;

use flick_vm_core::DictLabelId;
use flick_vm_core::flat::{DictShapeId, FieldId, FlatHeap, FlatVal, ShapeId};

use super::numbering::Numbering;
use super::numbers::{self, NumberOp};
use super::{module, texts};
use crate::opcode::Prepared as EnginePrepared;

/// The imports of a region module, named after these functions. The values are
/// passed as their bits.
#[derive(Debug, Default)]
pub struct RegionHost {
    /// The strings that `text` makes or tests for.
    pub(super) literals: Vec<String>,
    /// What `number` computes.
    pub(super) ops: Vec<NumberOp>,
    labels: Vec<DictLabelId>,
    codes: BTreeMap<u32, usize>,
}

impl RegionHost {
    pub(super) fn new(bytecode: &EnginePrepared, numbering: &Numbering) -> Self {
        let mut codes = BTreeMap::new();
        for (&code, &at) in &bytecode.code_indices {
            codes.insert(code, at);
        }
        Self {
            literals: numbering.literals.clone(),
            ops: numbering.ops.clone(),
            labels: bytecode.dictionary_label_ids.clone(),
            codes,
        }
    }

    /// The place of `field` in records of `shape`, or -1.
    #[must_use]
    pub fn field_slot(shape: i32, field: i32) -> i32 {
        ShapeId::from_raw(shape.cast_unsigned())
            .get()
            .slot_of(FieldId::from_raw(field.cast_unsigned()))
            .and_then(|slot| i32::try_from(slot).ok())
            .unwrap_or(-1)
    }

    /// The place in the table of the closures with this code.
    #[must_use]
    pub fn closure_code(&self, code: i32) -> i32 {
        (self.codes.get(&code.cast_unsigned()))
            .and_then(|&code| i32::try_from(code).ok())
            .unwrap_or(module::NO_CODE.cast_signed())
    }

    /// Makes room for `cap` more words at the end of `heap`; 0 when it has none.
    pub fn grow(heap: &mut FlatHeap, cap: i32) -> i32 {
        i32::from(heap.grow_new_objects(cap.cast_unsigned()))
    }

    /// Empties the log in `heap` and answers where its next entry goes.
    pub fn log_full(heap: &mut FlatHeap) -> i32 {
        heap.take_log().cast_signed()
    }

    /// Twice the place of a method in dictionaries of `shape`, plus one for a
    /// getter, or -1.
    #[must_use]
    pub fn method(&self, shape: i32, field: i32) -> i32 {
        let label = self.labels[field.cast_unsigned() as usize];
        let entries = DictShapeId::from_raw(shape.cast_unsigned()).entries();
        let Some(at) = entries.iter().position(|&(name, _)| name == label) else {
            return -1;
        };
        i32::try_from(at * 2).map_or(-1, |place| place | i32::from(entries[at].1))
    }

    /// Runs one of the operations on strings.
    pub fn text(&self, heap: &mut FlatHeap, op: i32, a: i64, b: i64) -> i32 {
        texts::run(heap, &self.literals, op, a, b)
    }

    /// Keeps two values of a function that is left at `place`. Answers with what
    /// the function returns then.
    pub fn keep(heap: &mut FlatHeap, place: i32, a: i64, b: i64) -> i64 {
        let values = [a, b].map(i64::cast_unsigned);
        heap.keep_values((place.cast_unsigned(), values));
        0
    }

    /// Computes with numbers.
    pub fn number(&self, heap: &mut FlatHeap, op: i32, a: i64, b: i64) -> i64 {
        let [a, b] = [a, b].map(|raw| FlatVal::from_raw(raw.cast_unsigned()));
        let op = self.ops[op.cast_unsigned() as usize];
        numbers::run(heap, op, a, b).raw().cast_signed()
    }
}
