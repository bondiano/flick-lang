//! Local arrays of any element type: a handle is the runtime's storage, which
//! packs numbers of a fixed width and `Bool` by itself. `local_array_typed`
//! has the calls that know the element type. A lent pool slot is the
//! runtime's arena buffer, reached through its element functions.

use flick_ir::{Expr, StorageExpr, StorageOp};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{Code, call};

impl<'a> Gen<'a> {
    pub(super) fn local_array(&mut self, storage: &StorageExpr) -> Typed<'a> {
        let a = self.a;
        let int = || Some(GoType::Scalar(Native::Int));
        let args: Vec<&Expr> = storage.operands.iter().collect();
        let (f, wants) = match &storage.op {
            StorageOp::ArrayMake { .. } => ("flickrt.LocalArrayMake", vec![int(), None]),
            StorageOp::ArrayFromList { .. } => ("flickrt.LocalArrayFromList", vec![None]),
            StorageOp::ArrayToList { .. } => ("flickrt.LocalArrayToList", vec![None]),
            StorageOp::ArrayLength => ("flickrt.LocalArrayLength", vec![None]),
            StorageOp::ArrayLoad { .. } => ("flickrt.LocalArrayLoad", vec![None, int()]),
            StorageOp::ArrayStore { .. } => ("flickrt.LocalArrayStore", vec![None, int(), None]),
            _ => unreachable!("an array operation"),
        };
        let values = self.ordered_into(&args, &wants);
        let run = call(a, f, values.iter().map(|v| v.doc));
        if matches!(storage.op, StorageOp::ArrayStore { .. }) {
            self.emit(run);
            return Typed {
                code: self.unit(),
                ty: None,
            };
        }
        // run here, before any later write
        self.spill_typed(Typed {
            code: run.into(),
            ty: int().filter(|_| matches!(storage.op, StorageOp::ArrayLength)),
        })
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
