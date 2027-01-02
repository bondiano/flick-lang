use flick_ir::{AtomicAccess, Expr, ExprKind, IrType, Stage, StorageExpr, StorageOp, StorageOwner};
use flick_pretty::docvec;

use super::Gen;
use super::doc::{After, Before, Js, Stmt, call, object};
use super::expr::key;

fn borrow_callback_stage(cb: &Expr) -> Stage {
    if let Some(IrType::Fun { stage, .. }) = cb.ty.as_deref() {
        return *stage;
    }
    match &cb.kind {
        ExprKind::Lambda { params, .. } => params.last().map_or(Stage::Pure, |p| p.stage),
        _ => Stage::Pure,
    }
}

impl<'d> Gen<'_, 'd> {
    /// Local/owner-confined handles are fresh JS objects. The checked region
    /// itself has no runtime representation.
    pub(super) fn storage(&mut self, expr: &Expr, storage: &StorageExpr) -> Js<'d> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::Region { .. } | StorageOp::RegionParam { .. } => self.expr(&args[0]),
            StorageOp::AtOnce if self.generator => self.expr(&args[0]),
            StorageOp::AtOnce => {
                // nothing to wait for and no error left: the task runs now;
                // Flick's own runtime makes a task a thunk of its generator
                let mut task = self.gen_block(&args[0]);
                if self.kernel {
                    let callable = if task.atom().is_some() {
                        task
                    } else {
                        task.in_parens()
                    };
                    task = call(a, callable, &[]);
                }
                let run_in = self.rt("runIn");
                let name = self.temp();
                self.buf
                    .push(self.constant(&name, call(a, run_in, &[task])));
                self.leaf(&name)
            }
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
            StorageOp::Load { field, .. }
            | StorageOp::Atomic {
                owner: StorageOwner::Local(_) | StorageOwner::Confined | StorageOwner::Exclusive,
                field,
                access: AtomicAccess::Load(_),
            } => {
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
            StorageOp::Borrow { .. } => {
                let stage = borrow_callback_stage(&args[1]);
                self.app(expr, &args[1], &args[0], stage, true)
            }
            StorageOp::ArrayMake { .. }
            | StorageOp::ArrayFromList { .. }
            | StorageOp::ArrayLength
            | StorageOp::ArrayLoad { .. }
            | StorageOp::ArrayStore { .. }
            | StorageOp::ArrayToList { .. } => self.local_array(expr, storage),
            StorageOp::SlotLength
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotStore { .. }
            | StorageOp::SlotToList { .. } => self.slot(storage),
            StorageOp::StackBufferMake { .. }
            | StorageOp::StackBufferLength
            | StorageOp::StackBufferLoad { .. }
            | StorageOp::StackBufferStore { .. }
            | StorageOp::StackBufferCopyOut { .. }
            | StorageOp::StackBufferAddr { .. } => self.leaf(
                "(() => { throw new Error(\"FLICK-T150: physical host stack buffers are not supported on JavaScript\"); })()",
            ),
            StorageOp::Transfer | StorageOp::Atomic { .. } => {
                unreachable!("backend storage capabilities checked before emission")
            }
        }
    }
}
