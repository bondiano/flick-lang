#[cfg(not(target_arch = "wasm32"))]
use flick_ir::IrType;

impl Lower<'_> {
    fn record_overlay(
        &mut self,
        left: &Expr,
        right: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(fields) = overlay_update_fields(left, right) {
            let object = self.expr(left, env, block)?;
            let fields = fields
                .iter()
                .map(|(label, value)| Ok((label.clone(), self.expr(value, env, block)?)))
                .collect::<Result<_, LowerError>>()?;
            return block.emit(Operation::Update { object, fields }, span);
        }
        let left = self.expr(left, env, block)?;
        let right = self.expr(right, env, block)?;
        block.emit(
            Operation::Intrinsic {
                kind: Intrinsic::RecordOverlay,
                args: vec![left, right],
            },
            span,
        )
    }
}

/// Same-type replacements preserve the record's layout and can reuse its cell.
/// Missing metadata, open rows and extensions keep the general overlay operation.
#[cfg(not(target_arch = "wasm32"))]
fn overlay_update_fields<'a>(left: &Expr, right: &'a Expr) -> Option<&'a [(String, Expr)]> {
    let ExprKind::Record(replacements) = &right.kind else {
        return None;
    };
    let IrType::Record { fields, tail: None } = left.ty.as_deref()? else {
        return None;
    };
    replacements
        .iter()
        .all(|(label, value)| {
            value.ty.as_ref().is_some_and(|ty| {
                fields
                    .iter()
                    .any(|(existing, field_ty)| existing == label && field_ty == ty)
            })
        })
        .then_some(replacements)
}
