impl Lower<'_> {
    fn try_saturated_queue_intrinsic(
        &mut self,
        expr: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Option<Local>, LowerError> {
        let mut args = Vec::new();
        let mut head = expr;
        while let ExprKind::App {
            func,
            arg,
            arg_first,
            ..
        } = &head.kind
        {
            if *arg_first {
                return Ok(None);
            }
            args.push(arg.as_ref());
            head = func;
        }
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return Ok(None);
        };
        if module != "$rt" {
            return Ok(None);
        }
        let Some(op_name) = name.strip_prefix("Queue.") else {
            return Ok(None);
        };
        let Some(op) = std_ext_rt::queue_intrinsic_by_name(op_name) else {
            return Ok(None);
        };
        let kind = Intrinsic::Queue(op);
        if args.len() != kind.arity() {
            return Ok(None);
        }
        args.reverse();
        let mut lowered = Vec::with_capacity(args.len());
        for arg in args {
            lowered.push(self.expr(arg, env, block)?);
        }
        let out = block.emit(
            Operation::Intrinsic {
                kind,
                args: lowered,
            },
            span,
        )?;
        Ok(Some(out))
    }

    fn try_saturated_unary_intrinsic(
        &mut self,
        inner: &Expr,
        arg1: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Option<Local>, LowerError> {
        use flick_ir::ForeignMode;
        use lazy_scope::has_standard_shape;
        use memory::{BytesIntrinsic, ListIntrinsic};

        let ExprKind::Global { module, name, .. } = &inner.kind else {
            return Ok(None);
        };
        let Some(ItemKind::Foreign(value)) = self
            .sources
            .get(&Name::new(module, name))
            .map(|item| &item.kind)
        else {
            return Ok(None);
        };
        if list_collections::predicates::intrinsic(value)
            == Some(Intrinsic::List(ListIntrinsic::Length))
        {
            let l0 = self.expr(arg1, env, block)?;
            return block
                .emit(
                    Operation::Intrinsic {
                        kind: Intrinsic::List(ListIntrinsic::Length),
                        args: vec![l0],
                    },
                    span,
                )
                .map(Some);
        }
        if numeric_primitives::intrinsic(value) == Some(Intrinsic::PrimitiveHash) {
            let operation = Operation::Intrinsic {
                kind: Intrinsic::PrimitiveHash,
                args: vec![self.expr(arg1, env, block)?],
            };
            return block.emit(operation, span).map(Some);
        }
        if value.dicts == 0 && has_standard_shape(value) {
            match (value.mode, value.binding.module_export()) {
                (ForeignMode::Pure, Some(("flick:rt", "bytesLength"))) => {
                    let l0 = self.expr(arg1, env, block)?;
                    return block
                        .emit(
                            Operation::Intrinsic {
                                kind: Intrinsic::Bytes(BytesIntrinsic::Length),
                                args: vec![l0],
                            },
                            span,
                        )
                        .map(Some);
                }
                (ForeignMode::Sync, Some(("flick:rt", "ownedArraySliceLength"))) => {
                    let l0 = self.expr(arg1, env, block)?;
                    return self
                        .emit_saturated_owned_slice_length(l0, block, span)
                        .map(Some);
                }
                _ => {}
            }
        }
        Ok(None)
    }

    fn try_saturated_list_get(
        &mut self,
        expr: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Option<Local>, LowerError> {
        use flick_ir::ForeignMode;
        use lazy_scope::has_standard_shape;
        use memory::{BytesIntrinsic, ListIntrinsic, StringIntrinsic};

        let ExprKind::App {
            func: inner,
            arg: arg1,
            arg_first: arg1_first,
            ..
        } = &expr.kind
        else {
            return Ok(None);
        };
        if let Some(local) = self.try_saturated_unary_intrinsic(inner, arg1, env, block, span)? {
            return Ok(Some(local));
        }
        let ExprKind::App {
            func: head,
            arg: arg0,
            ..
        } = &inner.kind
        else {
            return Ok(None);
        };
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return Ok(None);
        };
        let eval_pair = |this: &mut Self, block: &mut Code| -> Result<(Local, Local), LowerError> {
            if *arg1_first {
                let l1 = this.expr(arg1, env, block)?;
                Ok((this.expr(arg0, env, block)?, l1))
            } else {
                let l0 = this.expr(arg0, env, block)?;
                Ok((l0, this.expr(arg1, env, block)?))
            }
        };
        let Some(item_kind) = self.sources.get(&Name::new(module, name)).map(|i| &i.kind) else {
            return Ok(None);
        };
        // Canonical `Bytes.get_proven` lowers directly to `BytesIntrinsic::At`
        // even when stdlib modules were built without `--target vm`.
        #[cfg(not(target_arch = "wasm32"))]
        if module == "Bytes"
            && name == "get_proven"
            && matches!(item_kind, ItemKind::Value { dicts, .. } if dicts.is_empty())
            && self
                .list_fuse
                .as_ref()
                .is_some_and(|ctx| ctx.is_canonical_builtin("Bytes"))
        {
            let (l0, l1) = eval_pair(self, block)?;
            let at = Operation::Intrinsic {
                kind: Intrinsic::Bytes(BytesIntrinsic::At),
                args: vec![l0, l1],
            };
            return block.emit(at, span).map(Some);
        }
        let ItemKind::Foreign(value) = item_kind else {
            return Ok(None);
        };
        if let Some(operation) = numeric_primitives::comparison(value) {
            let (left, right) = eval_pair(self, block)?;
            return block.emit(operation(left, right), span).map(Some);
        }
        if value.dicts != 0 || value.stages.len() != 2 || !has_standard_shape(value) {
            return Ok(None);
        }
        if value.mode == ForeignMode::Sync
            && value.binding.module_export() == Some(("flick:rt", "ownedArraySliceGet"))
        {
            let (l0, l1) = eval_pair(self, block)?;
            return self
                .emit_saturated_owned_slice_get(l0, l1, block, span)
                .map(Some);
        }
        if value.mode != ForeignMode::Pure {
            return Ok(None);
        }
        let kind = match value.binding.module_export() {
            Some(("flick:rt", "listGet")) => Intrinsic::List(ListIntrinsic::Get),
            Some(("flick:rt", "bytesAt")) => Intrinsic::Bytes(BytesIntrinsic::At),
            Some(("flick:String", "charCodeAt" | "flickCharCodeAt")) => {
                Intrinsic::String(StringIntrinsic::CharCodeAt)
            }
            Some(("flick:String", "codePointAt" | "flickCodePointAt")) => {
                Intrinsic::String(StringIntrinsic::CodePointAt)
            }
            Some(("flick:String", "charAt" | "flickCharAt")) => {
                Intrinsic::String(StringIntrinsic::CharAt)
            }
            Some(("flick:String", "at" | "flickAt")) => Intrinsic::String(StringIntrinsic::At),
            _ => return Ok(None),
        };
        let (l0, l1) = eval_pair(self, block)?;
        block
            .emit(
                Operation::Intrinsic {
                    kind,
                    args: vec![l0, l1],
                },
                span,
            )
            .map(Some)
    }
}
