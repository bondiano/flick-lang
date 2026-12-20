//! Local arrays are `[]Value` slices: a handle shares one, and a list made
//! from it, or an array made from a list, is a copy. A lent pool slot is the
//! runtime's arena buffer, reached through its element functions.

use flick_ir::{StorageExpr, StorageOp};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::layout::Code;

impl<'a> Gen<'a> {
    pub(super) fn local_array(&mut self, storage: &StorageExpr) -> Code<'a> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::ArrayMake { .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                self.value_temp(docvec![
                    a,
                    "flickrt.LocalArrayMake(",
                    values[0],
                    ", ",
                    values[1],
                    ")"
                ])
            }
            StorageOp::ArrayFromList { .. } | StorageOp::ArrayToList { .. } => {
                let source = self.expr(&args[0]);
                self.value_temp(docvec![a, "flickrt.LocalArrayFromList(", source, ")"])
            }
            StorageOp::ArrayLength => {
                let array = self.expr(&args[0]);
                self.value_temp(docvec![a, "flickrt.ListLength(", array, ")"])
            }
            StorageOp::ArrayLoad { .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                self.value_temp(docvec![
                    a,
                    "flickrt.List(",
                    values[0],
                    ")[flickrt.AsInt(",
                    values[1],
                    ")]"
                ])
            }
            StorageOp::ArrayStore { .. } => {
                let values = self.ordered(&[&args[0], &args[1], &args[2]]);
                self.emit(docvec![
                    a,
                    "flickrt.List(",
                    values[0],
                    ")[flickrt.AsInt(",
                    values[1],
                    ")] = ",
                    values[2]
                ]);
                docvec![a, "flickrt.Unit"].into()
            }
            _ => unreachable!("an array operation"),
        }
    }

    pub(super) fn slot(&mut self, storage: &StorageExpr) -> Code<'a> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::SlotLength => {
                let slot = self.expr(&args[0]);
                self.value_temp(docvec![a, "flickrt.ArenaCapacity(", slot, ")"])
            }
            StorageOp::SlotLoad { .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                self.value_temp(docvec![
                    a,
                    "flickrt.ArenaRead(",
                    values[0],
                    ", ",
                    values[1],
                    ")"
                ])
            }
            StorageOp::SlotStore { .. } => {
                let values = self.ordered(&[&args[0], &args[1], &args[2]]);
                self.emit(docvec![
                    a,
                    "flickrt.ArenaWrite(",
                    values[0],
                    ", ",
                    values[1],
                    ", ",
                    values[2],
                    ")"
                ]);
                docvec![a, "flickrt.Unit"].into()
            }
            StorageOp::SlotToList { .. } => {
                let slot = self.expr(&args[0]);
                self.value_temp(docvec![a, "flickrt.ArenaElements(", slot, ")"])
            }
            _ => unreachable!("a slot operation"),
        }
    }

    /// `value`, run here into a temporary, before any later write.
    fn value_temp(&mut self, value: Document<'a>) -> Code<'a> {
        let a = self.a;
        let name = self.temp();
        self.emit(docvec![a, "var ", name, " flickrt.Value = ", value]);
        self.emit_guard(name);
        self.code(name)
    }
}
