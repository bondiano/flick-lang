impl Lower<'_> {
    /// Ordered spread and field entries. Each segment is evaluated before
    /// the next; overlays never discard evaluation of an overwritten field.
    fn record_expr(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        if let Some(spread) = self.typing.storage_spreads.get(&node.range()).cloned() {
            return self.storage_spread_expr(node, spread, span);
        }
        if let Some(owner) = self.typing.storage_accesses.get(&node.range()).cloned() {
            let (labels, operands) = self.fields(node).into_iter().unzip();
            let op = flick_ir::StorageOp::Alloc { owner, labels };
            return self.storage_expr(op, operands, node);
        }
        if !node.nodes().any(|n| n.kind == K::RecordSpread) {
            let mut fields = self.fields(node);
            self.append_omitted_optional_fields(node, &mut fields, span);
            return Expr::new(ExprKind::Record(fields), span);
        }
        let result = if node.nodes().any(Node::is_dotted_record_field) {
            self.nested_record_expr(node, span)
        } else {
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
                        .record_field_label()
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
                .reduce(|left, right| make_overlay(left, right, span))
                .expect("a checked spread record has at least one segment")
        };
        let mut omitted = Vec::new();
        self.append_omitted_optional_fields(node, &mut omitted, span);
        if omitted.is_empty() {
            result
        } else {
            make_overlay(result, record_segment(omitted, span), span)
        }
    }

    /// Appends synthesized `None` entries for optional record fields (`field? : T`)
    /// omitted from a record literal or spread checked against an expected record type.
    fn append_omitted_optional_fields(
        &self,
        node: &Node,
        fields: &mut Vec<(String, Expr)>,
        span: Span,
    ) {
        let Some(omitted) = self.typing.omitted_optional_fields.get(&node.range()) else {
            return;
        };
        let record_ty = self.ir_type(node.range());
        for label in omitted {
            let field_ty = record_field_ir_type(record_ty.as_deref(), label);
            let type_args: Vec<flick_ir::TypeRef> = field_ty
                .as_deref()
                .and_then(|ty| match ty {
                    flick_ir::IrType::Named { args, .. } if args.len() == 1 => {
                        Some(args[0].clone())
                    }
                    _ => None,
                })
                .into_iter()
                .collect();
            let missing = Expr::with_ty(
                ExprKind::Con(Constructor {
                    arity: 0,
                    type_args,
                    ..super::enums::native(Lang::None, Lang::Option)
                }),
                span,
                field_ty,
            );
            fields.push((label.clone(), missing));
        }
    }

    /// Lowers a spread record containing one or more dotted update paths
    /// (`{ ...s; a.b.c = v; a.d = w }`): evaluates each base once, evaluates
    /// value expressions in exact source order, projects each shared prefix
    /// once, and merges sibling paths into a single nested overlay per level.
    fn nested_record_expr(&mut self, node: &Node, span: Span) -> Expr {
        let entries: Vec<&Node> = node.nodes().collect();
        let mut stmts: Vec<Stmt> = Vec::new();
        let mut current: Option<Expr> = None;
        let mut index = 0;
        while index < entries.len() {
            let entry = entries[index];
            if entry.kind == K::RecordSpread {
                if let Some(value) = entry.nodes().next() {
                    let spread = self.expr(value);
                    current = Some(match current {
                        Some(prev) => make_overlay(prev, spread, span),
                        None => spread,
                    });
                }
                index += 1;
                continue;
            }
            if entry.kind != K::RecordField {
                index += 1;
                continue;
            }
            let group_start = index;
            while index < entries.len() && entries[index].kind == K::RecordField {
                index += 1;
            }
            let group = &entries[group_start..index];
            if !group.iter().any(|f| f.is_dotted_record_field()) {
                let mut fields = Vec::with_capacity(group.len());
                for field in group {
                    let label = field
                        .record_field_label()
                        .expect("checked record field has a label")
                        .text(self.text)
                        .to_owned();
                    let value = field
                        .nodes()
                        .next()
                        .expect("checked record field has a value");
                    fields.push((label, self.expr(value)));
                }
                let seg = record_segment(fields, span);
                current = Some(match current {
                    Some(prev) => make_overlay(prev, seg, span),
                    None => seg,
                });
                continue;
            }
            let base = current.take().expect("checked dotted path has a base spread");
            let base_ty = base.ty.clone();
            let base_name = self.hidden("$spread_base");
            stmts.push(spread_let_bind(&base_name, base));

            let mut trie = LowerTrie::default();
            for field in group {
                let path = field.record_field_path();
                let Some(value_node) = field.nodes().next() else {
                    continue;
                };
                let value_expr = self.expr(value_node);
                let value_ty = value_expr.ty.clone();
                let val_name = self.hidden("$spread_val");
                stmts.push(spread_let_bind(&val_name, value_expr));
                let segments: Vec<(String, (u32, u32))> = path
                    .iter()
                    .map(|t| (t.text(self.text).to_owned(), (t.start, t.end)))
                    .collect();
                trie.insert(&segments, val_name, value_ty);
            }
            let rebuilt = self.rebuild_nested_overlay(&mut stmts, &base_name, base_ty, trie, span);
            current = Some(rebuilt);
        }
        let result = current.expect("checked spread record has at least one segment");
        let ty = result.ty.clone().or_else(|| self.ir_type(node.range()));
        if stmts.is_empty() {
            result
        } else {
            Expr::with_ty(ExprKind::Block(stmts, Box::new(result)), span, ty)
        }
    }

    fn rebuild_nested_overlay(
        &mut self,
        stmts: &mut Vec<Stmt>,
        base_name: &str,
        base_ty: Option<flick_ir::TypeRef>,
        trie: LowerTrie,
        span: Span,
    ) -> Expr {
        let mut fields = Vec::with_capacity(trie.leaves.len() + trie.branches.len());
        for (label, val_name, val_ty) in trie.leaves {
            fields.push((label, Expr::with_ty(ExprKind::Local(val_name), span, val_ty)));
        }
        for (label, seg_range, sub) in trie.branches {
            let proj_ty = self
                .ir_type(seg_range)
                .or_else(|| record_field_ir_type(base_ty.as_deref(), &label));
            let receiver = Expr::with_ty(
                ExprKind::Local(base_name.to_owned()),
                span,
                base_ty.clone(),
            );
            let proj = Expr::with_ty(
                ExprKind::Field(Box::new(receiver), label.clone().into()),
                span,
                proj_ty.clone(),
            );
            let proj_name = self.hidden("$spread_part");
            stmts.push(spread_let_bind(&proj_name, proj));
            let updated = self.rebuild_nested_overlay(stmts, &proj_name, proj_ty, sub, span);
            fields.push((label, updated));
        }
        let left = Expr::with_ty(ExprKind::Local(base_name.to_owned()), span, base_ty);
        let right = record_segment(fields, span);
        make_overlay(left, right, span)
    }

    /// Lowers a fresh shallow update `{ ...r; f1 = v1; ... }` on a mutable or
    /// atomic storage record: evaluates `r` once, reads each non-overridden
    /// slot (`Load` or per-slot `Atomic(Load(SeqCst))`) at the spread position,
    /// evaluates explicit overrides once left to right, and allocates a fresh
    /// top-level storage object with `StorageOp::Alloc`.
    fn storage_spread_expr(&mut self, node: &Node, spread: StorageSpreadInfo, span: Span) -> Expr {
        let mut children = node.nodes();
        let src_node = children
            .next()
            .and_then(|entry| entry.nodes().next())
            .expect("checked storage spread has a leading source operand");
        let src_expr = self.expr(src_node);
        let result_ty = self.ir_type(node.range());
        let src_ty = src_expr.ty.clone().or_else(|| result_ty.clone());
        let src_name = self.hidden("$spread_src");

        let override_nodes: Vec<(String, &Node)> = children
            .filter(|entry| entry.kind == K::RecordField)
            .map(|entry| {
                let label = entry
                    .record_field_label()
                    .expect("checked storage spread field has a label")
                    .text(self.text)
                    .to_owned();
                let value = entry
                    .nodes()
                    .next()
                    .expect("checked storage spread field has a value");
                (label, value)
            })
            .collect();

        let mut stmts = Vec::with_capacity(1 + spread.slots.len());
        stmts.push(spread_let_bind(&src_name, src_expr));

        let mut bound_slots: HashMap<String, (String, Option<flick_ir::TypeRef>)> = HashMap::new();
        for (label, mode) in &spread.slots {
            if override_nodes.iter().any(|(ovr, _)| ovr == label) {
                continue;
            }
            let field_ty = result_ty
                .as_deref()
                .and_then(flick_ir::StorageLayout::from_type)
                .and_then(|layout| layout.slot(label))
                .map(|(_, ty)| ty.clone());
            let load = spread_slot_load(
                &spread.owner,
                label,
                *mode,
                &src_name,
                src_ty.clone(),
                field_ty.clone(),
                span,
            );
            let slot_name = self.hidden("$spread_slot");
            stmts.push(spread_let_bind(&slot_name, load));
            bound_slots.insert(label.clone(), (slot_name, field_ty));
        }

        for (label, value_node) in override_nodes {
            let value = self.expr(value_node);
            let value_ty = value.ty.clone();
            let ovr_name = self.hidden("$spread_ovr");
            stmts.push(spread_let_bind(&ovr_name, value));
            bound_slots.insert(label, (ovr_name, value_ty));
        }

        let mut labels = Vec::with_capacity(spread.slots.len());
        let mut operands = Vec::with_capacity(spread.slots.len());
        for (label, _) in spread.slots {
            let (temp, ty) = bound_slots
                .remove(&label)
                .expect("every closed storage slot is either copied or overridden");
            labels.push(label);
            operands.push(Expr::with_ty(ExprKind::Local(temp), span, ty));
        }
        let alloc = Expr::with_ty(
            ExprKind::Storage(Box::new(flick_ir::StorageExpr {
                evidence: None,
                op: flick_ir::StorageOp::Alloc {
                    owner: spread.owner,
                    labels,
                },
                operands,
            })),
            span,
            result_ty.clone(),
        );
        Expr::with_ty(ExprKind::Block(stmts, Box::new(alloc)), span, result_ty)
    }

    /// `label = value` fields of a record literal or update, in order.
    fn fields(&mut self, node: &Node) -> Vec<(String, Expr)> {
        node.nodes()
            .filter(|n| n.kind == K::RecordField)
            .filter_map(|field| {
                let label = field.record_field_label()?.text(self.text).to_owned();
                let value = field.nodes().next()?;
                Some((label, self.expr(value)))
            })
            .collect()
    }
}

fn make_overlay(left: Expr, right: Expr, span: Span) -> Expr {
    let ty = overlay_type(left.ty.as_deref(), right.ty.as_deref());
    Expr::with_ty(
        ExprKind::RecordOverlay(Box::new(left), Box::new(right)),
        span,
        ty,
    )
}

#[derive(Default)]
struct LowerTrie {
    leaves: Vec<(String, String, Option<flick_ir::TypeRef>)>,
    branches: Vec<(String, (u32, u32), LowerTrie)>,
}

impl LowerTrie {
    fn insert(
        &mut self,
        segments: &[(String, (u32, u32))],
        val_name: String,
        val_ty: Option<flick_ir::TypeRef>,
    ) {
        let Some(((head, seg_range), tail)) = segments.split_first() else {
            return;
        };
        if tail.is_empty() {
            self.leaves.push((head.clone(), val_name, val_ty));
            return;
        }
        if let Some((_, _, sub)) = self.branches.iter_mut().find(|(k, _, _)| k == head) {
            sub.insert(tail, val_name, val_ty);
        } else {
            let mut sub = LowerTrie::default();
            sub.insert(tail, val_name, val_ty);
            self.branches.push((head.clone(), *seg_range, sub));
        }
    }
}

fn record_field_ir_type(
    ty: Option<&flick_ir::IrType>,
    label: &str,
) -> Option<flick_ir::TypeRef> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let Some(flick_ir::IrType::Record { fields, .. }) = ty else {
            return None;
        };
        fields
            .iter()
            .find(|(name, _)| name == label)
            .map(|(_, ty)| ty.clone())
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (ty, label);
        None
    }
}

fn spread_let_bind(name: &str, value: Expr) -> Stmt {
    let binder_types = value
        .ty
        .clone()
        .map_or_default(|ty| vec![(name.to_owned(), ty)]);
    Stmt::Let {
        pat: Pat::Bind(name.to_owned()),
        binder_types,
        value,
    }
}

fn spread_slot_load(
    owner: &flick_ir::StorageOwner,
    label: &str,
    mode: FieldMode,
    src_name: &str,
    src_ty: Option<flick_ir::TypeRef>,
    field_ty: Option<flick_ir::TypeRef>,
    span: Span,
) -> Expr {
    let receiver = Expr::with_ty(ExprKind::Local(src_name.to_owned()), span, src_ty);
    let op = match mode {
        FieldMode::Atomic => flick_ir::StorageOp::Atomic {
            owner: owner.clone(),
            field: label.to_owned(),
            access: flick_ir::AtomicAccess::Load(flick_ir::StorageOrder::SeqCst),
        },
        FieldMode::Plain | FieldMode::Mutable => flick_ir::StorageOp::Load {
            owner: owner.clone(),
            field: label.to_owned(),
        },
    };
    Expr::with_ty(
        ExprKind::Storage(Box::new(flick_ir::StorageExpr {
            evidence: None,
            op,
            operands: vec![receiver],
        })),
        span,
        field_ty,
    )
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
