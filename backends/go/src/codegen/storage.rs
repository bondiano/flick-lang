use flick_ir::{
    AtomicAccess, Expr, ExprKind, IrType, Span, Stage, StorageExpr, StorageFieldMode,
    StorageLayout, StorageOp, StorageOwner,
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

/// Whether the operation is a scope around the expression it gives.
pub(super) fn is_scope(op: &StorageOp) -> bool {
    matches!(
        op,
        StorageOp::Region { .. } | StorageOp::RegionParam { .. } | StorageOp::AtOnce
    )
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
    /// Fields declared `atomic` are stored as `*flickrt.AtomicSlot` once at
    /// allocation so concurrent goroutines execute lock-free hardware atomics
    /// without mutating the map itself.
    pub(super) fn storage(
        &mut self,
        storage: &StorageExpr,
        ty: Option<&IrType>,
        span: Span,
    ) -> Code<'a> {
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
            StorageOp::Alloc { labels, .. } => self.storage_alloc(labels, args, ty),
            StorageOp::Load { field, .. } => self.storage_field_load(&args[0], field, false),
            StorageOp::Atomic {
                owner: StorageOwner::Local(_) | StorageOwner::Confined | StorageOwner::Exclusive,
                field,
                access: AtomicAccess::Load(_),
            } => self.storage_field_load(&args[0], field, true),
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
            | StorageOp::ArrayToList { .. } => self.local_array(storage).code,
            StorageOp::SlotLength
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotStore { .. }
            | StorageOp::SlotToList { .. } => self.slot(storage),
            StorageOp::Transfer
            | StorageOp::Atomic { .. }
            | StorageOp::StackBufferMake { .. }
            | StorageOp::StackBufferLength
            | StorageOp::StackBufferLoad { .. }
            | StorageOp::StackBufferStore { .. }
            | StorageOp::StackBufferCopyOut { .. }
            | StorageOp::StackBufferAddr { .. } => self.unsupported(span, storage.op.capability()),
        }
    }

    fn storage_alloc(&mut self, labels: &[String], args: &[Expr], ty: Option<&IrType>) -> Code<'a> {
        let a = self.a;
        let layout = ty.and_then(StorageLayout::from_type);
        let values = self.ordered(&args.iter().collect::<Vec<_>>());
        let fields = labels.iter().zip(values).map(|(label, value)| {
            let is_atomic = layout
                .as_ref()
                .and_then(|l| l.slot(label))
                .is_some_and(|(mode, _)| mode == StorageFieldMode::Atomic);
            if is_atomic {
                docvec![
                    a,
                    names::string(label),
                    ": flickrt.NewAtomicSlot(",
                    value,
                    ")"
                ]
            } else {
                docvec![a, names::string(label), ": ", value]
            }
        });
        // Interface conversion gives immediate projection the same representation as a local.
        docvec![
            a,
            "flickrt.Value(map[string]flickrt.Value",
            list(a, "{", fields, "}"),
            ")"
        ]
        .into()
    }

    fn storage_field_load(&mut self, receiver: &Expr, field: &str, atomic: bool) -> Code<'a> {
        let a = self.a;
        let receiver = self.expr(receiver);
        let name = self.temp();
        let entry = docvec![
            a,
            "(",
            receiver,
            ").(map[string]flickrt.Value)[",
            names::string(field),
            "]"
        ];
        if atomic {
            self.emit(docvec![
                a,
                "var ",
                name,
                " flickrt.Value = flickrt.AtomicSlotLoad(",
                entry,
                ")"
            ]);
        } else {
            self.emit(docvec![a, "var ", name, " flickrt.Value = ", entry]);
        }
        self.emit_guard(name);
        self.code(name)
    }
}
