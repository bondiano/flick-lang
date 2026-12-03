impl Lower<'_> {
    /// Ordered spread and field entries. Each segment is evaluated before
    /// the next; overlays never discard evaluation of an overwritten field.
    fn record_expr(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        if let Some(owner) = self.typing.storage_accesses.get(&node.range()).cloned() {
            let (labels, operands) = self.fields(node).into_iter().unzip();
            let op = flick_ir::StorageOp::Alloc { owner, labels };
            return self.storage_expr(op, operands, node);
        }
        if !node.nodes().any(|n| n.kind == K::RecordSpread) {
            return Expr::new(ExprKind::Record(self.fields(node)), span);
        }
        let mut segments = Vec::new();
        let mut fields = Vec::new();
        for entry in node.nodes() {
            if entry.kind == K::RecordSpread {
                if !fields.is_empty() {
                    segments.push(record_segment(mem::take(&mut fields), span));
                }
                if let Some(value) = entry.nodes().next() {
                    segments.push(self.expr(value));
                }
            } else if entry.kind == K::RecordField {
                let label = entry
                    .child_tokens()
                    .find(|t| matches!(t.kind, K::Ident | K::Con))
                    .expect("checked record field has a label")
                    .text(self.text)
                    .to_owned();
                let value = entry
                    .nodes()
                    .next()
                    .expect("checked record field has a value");
                fields.push((label, self.expr(value)));
            }
        }
        if !fields.is_empty() {
            segments.push(record_segment(fields, span));
        }
        if segments.len() == 1 {
            segments.insert(0, record_segment(Vec::new(), span));
        }
        segments
            .into_iter()
            .reduce(|left, right| {
                let ty = overlay_type(left.ty.as_deref(), right.ty.as_deref());
                Expr::with_ty(
                    ExprKind::RecordOverlay(Box::new(left), Box::new(right)),
                    span,
                    ty,
                )
            })
            .expect("a checked spread record has at least one segment")
    }

    /// `label = value` fields of a record literal or update, in order.
    fn fields(&mut self, node: &Node) -> Vec<(String, Expr)> {
        node.nodes()
            .filter(|n| n.kind == K::RecordField)
            .filter_map(|field| {
                let label = field
                    .child_tokens()
                    .find(|t| matches!(t.kind, K::Ident | K::Con))?
                    .text(self.text)
                    .to_owned();
                let value = field.nodes().next()?;
                Some((label, self.expr(value)))
            })
            .collect()
    }
}

/// Native layout metadata is optional; the operation itself works without it
/// in the browser compiler as well.
fn record_segment(fields: Vec<(String, Expr)>, span: Span) -> Expr {
    #[cfg(not(target_arch = "wasm32"))]
    let ty = {
        let types: Option<Vec<_>> = fields
            .iter()
            .map(|(label, value)| Some((label.clone(), value.ty.clone()?)))
            .collect();
        types.map(|mut fields| {
            flick_ir::sort_by_utf16(&mut fields, |field| &field.0);
            flick_ir::TypeRef::new(flick_ir::IrType::Record { fields, tail: None })
        })
    };
    #[cfg(target_arch = "wasm32")]
    let ty = None;
    Expr::with_ty(ExprKind::Record(fields), span, ty)
}

fn overlay_type(
    left: Option<&flick_ir::IrType>,
    right: Option<&flick_ir::IrType>,
) -> Option<flick_ir::TypeRef> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let (
            Some(flick_ir::IrType::Record { fields: a, tail }),
            Some(flick_ir::IrType::Record {
                fields: b,
                tail: None,
            }),
        ) = (left, right)
        else {
            return None;
        };
        let mut fields: Vec<_> = a
            .iter()
            .filter(|(name, _)| !b.iter().any(|(other, _)| name == other))
            .cloned()
            .collect();
        fields.extend(b.iter().cloned());
        flick_ir::sort_by_utf16(&mut fields, |field| &field.0);
        Some(flick_ir::TypeRef::new(flick_ir::IrType::Record {
            fields,
            tail: tail.clone(),
        }))
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (left, right);
        None
    }
}
