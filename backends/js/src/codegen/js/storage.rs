use flick_ir::{StorageExpr, StorageOp};
use flick_pretty::docvec;

use super::Gen;
use super::doc::{After, Before, Js, Stmt, object};
use super::expr::key;

impl<'d> Gen<'_, 'd> {
    /// Local/owner-confined handles are fresh JS objects. The checked region
    /// itself has no runtime representation.
    pub(super) fn storage(&mut self, storage: &StorageExpr) -> Js<'d> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::Region { .. } | StorageOp::RegionParam { .. } => self.expr(&args[0]),
            StorageOp::Alloc { labels, .. } => {
                let values = self.ordered(&args.iter().collect::<Vec<_>>());
                let entries = labels
                    .iter()
                    .zip(&values)
                    .map(|(label, value)| {
                        docvec![
                            a,
                            key(label),
                            ": ",
                            value.at(a, Before::Delimiter, After::Delimiter)
                        ]
                    })
                    .collect::<Vec<_>>();
                object(a, &entries, &values)
            }
            StorageOp::Load { field, .. } => {
                let receiver = self.expr(&args[0]);
                let value = self.field(receiver, field);
                // Even a simple local.member must be read here, before a later write.
                let name = self.temp();
                self.buf.push(self.constant(&name, value));
                self.leaf(&name)
            }
            StorageOp::Store { field, .. } => {
                let values = self.ordered(&[&args[0], &args[1]]);
                let target = self.field(values[0], field);
                let value = values[1];
                self.buf.push(Stmt::new(
                    docvec![
                        a,
                        target.at(a, Before::Statement, After::Other),
                        " = ",
                        value.at(a, Before::Assign, After::Semicolon),
                        ";"
                    ],
                    target.flags | value.flags,
                ));
                self.leaf("undefined")
            }
            StorageOp::Transfer | StorageOp::Borrow { .. } | StorageOp::Atomic { .. } => {
                unreachable!("backend storage capabilities checked before emission")
            }
        }
    }
}
