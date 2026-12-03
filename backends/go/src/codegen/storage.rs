use flick_ir::{Span, StorageExpr, StorageOp};
use flick_pretty::docvec;

use super::layout::{Code, StmtItem, block, list, statement};
use super::{Gen, names};

impl<'a> Gen<'a> {
    /// The map is a private mutable handle rather than an immutable Flick record.
    /// No lock is required for operations confined to one execution owner.
    pub(super) fn storage(&mut self, storage: &StorageExpr, span: Span) -> Code<'a> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::Region { .. } if self.fiber.is_none() => {
                let context = self.context();
                let saved = (
                    self.fiber.replace("localFb"),
                    self.context.replace("localFb"),
                );
                let (stmts, value) = self.block(|g| g.expr(&args[0]));
                (self.fiber, self.context) = saved;
                let result = self.temp();
                self.emit(docvec![a, "var ", result, " flickrt.Value"]);
                self.emit_guard(result);
                let body = [
                    StmtItem::from(statement(
                        a,
                        docvec![a, "localFb := flickrt.LocalStateContext(", context, ")"],
                    )),
                    StmtItem::Guard("localFb"),
                ]
                .into_iter()
                .chain(stmts)
                .chain([statement(a, docvec![a, result, " = ", value]).into()]);
                self.emit(block(a, body));
                self.code(result)
            }
            StorageOp::Region { .. } | StorageOp::RegionParam { .. } => self.expr(&args[0]),
            StorageOp::Alloc { labels, .. } => {
                let values = self.ordered(&args.iter().collect::<Vec<_>>());
                let fields = labels
                    .iter()
                    .zip(values)
                    .map(|(label, value)| docvec![a, names::string(label), ": ", value]);
                // Interface conversion gives immediate projection the same representation as a local.
                docvec![
                    a,
                    "flickrt.Value(map[string]flickrt.Value",
                    list(a, "{", fields, "}"),
                    ")"
                ]
                .into()
            }
            StorageOp::Load { field, .. } => {
                let receiver = self.expr(&args[0]);
                let name = self.temp();
                self.emit(docvec![
                    a,
                    "var ",
                    name,
                    " flickrt.Value = (",
                    receiver,
                    ").(map[string]flickrt.Value)[",
                    names::string(field),
                    "]"
                ]);
                self.emit_guard(name);
                self.code(name)
            }
            StorageOp::Store { field, .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                self.emit(docvec![
                    a,
                    "(",
                    values[0],
                    ").(map[string]flickrt.Value)[",
                    names::string(field),
                    "] = ",
                    values[1]
                ]);
                self.unit()
            }
            StorageOp::Transfer | StorageOp::Borrow { .. } | StorageOp::Atomic { .. } => {
                self.unsupported(span, storage.op.capability())
            }
        }
    }
}
