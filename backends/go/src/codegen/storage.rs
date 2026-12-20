use flick_ir::{
    AtomicAccess, Expr, ExprKind, IrType, Span, Stage, StorageExpr, StorageOp, StorageOwner,
};
use flick_pretty::docvec;

use super::go_type::{Typed, Want};
use super::layout::{Code, StmtItem, block, list, statement};
use super::{Gen, names};

fn borrow_callback_stage(cb: &Expr) -> Stage {
    if let Some(IrType::Fun { stage, .. }) = cb.ty.as_deref() {
        return *stage;
    }
    match &cb.kind {
        ExprKind::Lambda { params, .. } => params.last().map_or(Stage::Pure, |p| p.stage),
        _ => Stage::Pure,
    }
}

impl<'a> Gen<'a> {
    /// Evaluates a `Region`, `RegionParam`, or `AtOnce` wrapper while keeping
    /// the inner expression's concrete Go representation (`GoType`).
    pub(super) fn storage_scoped_typed(
        &mut self,
        storage: &StorageExpr,
        want: Want<'_>,
    ) -> Typed<'a> {
        let a = self.a;
        let args = &storage.operands;
        if matches!(storage.op, StorageOp::Region { .. } | StorageOp::AtOnce)
            && self.fiber.is_none()
        {
            let context = self.context();
            let saved = (
                self.fiber.replace("localFb"),
                self.context.replace("localFb"),
            );
            let (stmts, value) = self.block(|g| g.eval(&args[0], want));
            (self.fiber, self.context) = saved;
            if let Some(gt) = &value.ty {
                self.register_go_type(gt);
            }
            let go_ty = self.go_type_name(value.ty.as_ref());
            let result = self.temp();
            self.emit(docvec![a, "var ", result, " ", go_ty]);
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
            .chain([statement(a, docvec![a, result, " = ", value.code]).into()]);
            self.emit(block(a, body));
            return Typed {
                code: self.code(result),
                ty: value.ty,
            };
        }
        self.eval(&args[0], want)
    }

    /// The map is a private mutable handle rather than an immutable Flick record.
    /// No lock is required for operations confined to one execution owner.
    pub(super) fn storage(&mut self, storage: &StorageExpr, span: Span) -> Code<'a> {
        let a = self.a;
        let args = &storage.operands;
        match &storage.op {
            StorageOp::Region { .. } | StorageOp::AtOnce if self.fiber.is_none() => {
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
            // Go calls the runtime directly: local code that fails runs in place
            StorageOp::Region { .. } | StorageOp::RegionParam { .. } | StorageOp::AtOnce => {
                self.expr(&args[0])
            }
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
            StorageOp::Load { field, .. }
            | StorageOp::Atomic {
                owner: StorageOwner::Local(_) | StorageOwner::Confined | StorageOwner::Exclusive,
                field,
                access: AtomicAccess::Load(_),
            } => {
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
            StorageOp::Borrow { .. } => {
                let values = self.ordered_spilled(&[&args[0], &args[1]]);
                let stage = borrow_callback_stage(&args[1]);
                self.applied_exprs(values[1], &[super::apply::DynArg::Ready(values[0], stage)])
            }
            StorageOp::ArrayMake { .. }
            | StorageOp::ArrayFromList { .. }
            | StorageOp::ArrayLength
            | StorageOp::ArrayLoad { .. }
            | StorageOp::ArrayStore { .. }
            | StorageOp::ArrayToList { .. } => self.local_array(storage),
            StorageOp::SlotLength
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotStore { .. }
            | StorageOp::SlotToList { .. } => self.slot(storage),
            StorageOp::Transfer | StorageOp::Atomic { .. } => {
                self.unsupported(span, storage.op.capability())
            }
        }
    }
}
