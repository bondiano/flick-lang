impl Lower<'_> {
    pub(super) fn block(&mut self, node: &Node) -> Expr {
        if self.typing.braced_records.contains(&node.range()) {
            return self.braced_record(node);
        }
        let span = self.span(node);
        let mark = self.scope.len();
        let statements: Vec<&Node> = node.nodes().collect();
        let siblings =
            (self.typing.siblings.get(&node.range()).cloned()).map(|f| (f, node.range()));
        let block = self.statements(&statements, span, siblings.as_ref());
        self.scope.truncate(mark);
        block
    }

    /// Lowers a braced `if` branch (`then { a = 1; b }`) that the checker
    /// classified as an unambiguous record literal.
    fn braced_record(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        let fields: Vec<(String, Expr)> = node
            .nodes()
            .filter_map(|stmt| match stmt.kind {
                K::AssignStmt => {
                    let target = stmt.nodes().next()?;
                    let label = target
                        .child_tokens()
                        .find(|t| t.kind == K::Ident)?
                        .text(self.text)
                        .to_owned();
                    let value = stmt.nodes().nth(1)?;
                    Some((label, self.expr(value)))
                }
                K::NameExpr => {
                    let label = stmt
                        .child_tokens()
                        .find(|t| t.kind == K::Ident)?
                        .text(self.text)
                        .to_owned();
                    Some((label, self.expr(stmt)))
                }
                _ => None,
            })
            .collect();
        if let Some(owner) = self.typing.storage_accesses.get(&node.range()).cloned() {
            let (labels, operands) = fields.into_iter().unzip();
            let op = flick_ir::StorageOp::Alloc { owner, labels };
            return self.storage_expr(op, operands, node);
        }
        let mut fields = fields;
        self.append_omitted_optional_fields(node, &mut fields, span);
        let ty = self.ir_type(node.range());
        Expr::with_ty(ExprKind::Record(fields), span, ty)
    }

    /// The statements of a block; a `let assert` takes the ones after it.
    /// With `siblings`, a function and the range of its block, the
    /// expression lines are the list it is applied to.
    fn statements(
        &mut self,
        statements: &[&Node],
        span: Span,
        siblings: Option<&(Ref, Range)>,
    ) -> Expr {
        let mut stmts = Vec::new();
        let mut result = None;
        let mut lines = Vec::new();
        for (i, statement) in statements.iter().enumerate() {
            let last = i + 1 == statements.len();
            match statement.kind {
                K::Signature => {}
                K::LetDecl if statement.has_token(K::AssertKw) => {
                    let rest = &statements[i + 1..];
                    let then = |l: &mut Self| l.statements(rest, span, siblings);
                    result = Some(self.let_assert(statement, span, then));
                    break;
                }
                K::LetDecl if statement.has_token(K::ElseKw) => {
                    let rest = &statements[i + 1..];
                    let then = |l: &mut Self| l.statements(rest, span, siblings);
                    result = Some(self.let_else(statement, span, then));
                    break;
                }
                K::LetDecl => self.local_let(statement, &mut stmts),
                K::AssignStmt => stmts.push(self.assign(statement)),
                K::DeferStmt if siblings.is_some() => stmts.push(Stmt::Expr(self.expr(statement))),
                _ if siblings.is_some() => lines.push(self.expr(statement)),
                _ if last => result = Some(self.expr(statement)),
                _ => stmts.push(Stmt::Expr(self.expr(statement))),
            }
        }
        if let Some((Ref::Value { module, name }, key)) = siblings
            && result.is_none()
        {
            let (module, name) = (module.clone(), name.clone());
            let function = Expr::new(
                ExprKind::Global {
                    module,
                    name,
                    type_args: Vec::new(),
                },
                span,
            );
            let app = ExprKind::App {
                func: Box::new(function),
                arg: Box::new(Expr::new(ExprKind::List(lines), span)),
                stage: self.call_stage(*key),
                arg_first: false,
            };
            let dicts = self.dictionaries(*key);
            result = Some(with_dicts(self.within(*key, Expr::new(app, span)), dicts));
        }
        let result = result.unwrap_or_else(|| {
            Expr::with_ty(
                ExprKind::Lit(Lit::Unit),
                span,
                super::types::lang_bare(Lang::Unit),
            )
        });
        if stmts.is_empty() {
            return result;
        }
        let ty = result.ty.clone();
        Expr::with_ty(ExprKind::Block(stmts, Box::new(result)), span, ty)
    }

    /// `let pattern = initializer else fallback` and the statements after it:
    /// `match initializer with | pattern -> rest | _ -> fallback`.
    fn let_else(&mut self, decl: &Node, span: Span, rest: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let parts = let_parts(decl, self.text);
        let value = parts.body.map_or_else(
            || Expr::new(ExprKind::Lit(Lit::Unit), span),
            |b| self.expr(b),
        );
        let fallback = parts.fallback.map_or_else(
            || Expr::new(ExprKind::Lit(Lit::Unit), span),
            |b| self.expr(b),
        );
        let mut arms = Vec::new();
        if !self.typing.dead_arms.contains(&decl.range()) {
            let mark = self.scope.len();
            let (pat, binder_types) = parts
                .pattern
                .map_or((Pat::Wild, Vec::new()), |p| self.pattern_typed(p));
            let body = rest(self);
            self.scope.truncate(mark);
            arms.push(Arm {
                pat,
                binder_types,
                guard: None,
                body,
            });
        }
        arms.push(Arm {
            pat: Pat::Wild,
            binder_types: Vec::new(),
            guard: None,
            body: fallback,
        });
        Expr::with_ty(
            ExprKind::Match(Box::new(value), arms),
            span,
            self.ir_type(decl.range()),
        )
    }

    /// The statements of a local `let`: those of a `let lazy`, or one.
    pub(super) fn local_let(&mut self, decl: &Node, stmts: &mut Vec<Stmt>) {
        if self.typing.lazy_lets.contains(&decl.range()) {
            self.lazy_state(decl, stmts);
        } else {
            stmts.push(self.local_let_stmt(decl));
        }
    }

    fn local_let_stmt(&mut self, decl: &Node) -> Stmt {
        let parts = let_parts(decl, self.text);
        let Some(name) = parts.name.clone() else {
            let value = self.definition(decl);
            let (pat, binder_types) = parts
                .pattern
                .map_or((Pat::Wild, Vec::new()), |p| self.pattern_typed(p));
            return Stmt::let_typed(pat, binder_types, value);
        };
        let dicts = self.givens(decl);
        let binder = decl.nodes().find(|n| n.kind == K::VarPat);
        let at = binder.map_or(decl.range().0, |n| n.range().0);
        let binder_ty = binder.and_then(|n| self.ir_type(n.range()));
        let (type_params, dict_constraints, scheme_ty) = self.ir_local_scheme(decl.range());
        let dict_constraints = if dict_constraints.len() == dicts.len() {
            dict_constraints
        } else {
            Vec::new()
        };
        if self.typing.recursive_lets.contains(&decl.range()) {
            let unique = self.bind(&name, at);
            #[cfg(not(target_arch = "wasm32"))]
            self.record_local_scheme(decl, &unique);
            let value = self.definition(decl);
            let ty = scheme_ty.or(binder_ty).or_else(|| value.ty.clone());
            return Stmt::Fun {
                name: unique,
                rec: true,
                type_params,
                dicts,
                dict_constraints,
                ty,
                value,
            };
        }
        let value = self.definition(decl);
        let unique = self.bind(&name, at);
        if decl.has_token(K::MutKw) {
            self.vars.insert(unique.clone());
            let ty = binder_ty.or_else(|| value.ty.clone());
            return Stmt::var(unique, ty, value);
        }
        #[cfg(not(target_arch = "wasm32"))]
        self.record_local_scheme(decl, &unique);
        if parts.params.is_empty() && dicts.is_empty() {
            let ty = binder_ty.or_else(|| value.ty.clone());
            let binder_types = ty.map_or_default(|t| vec![(unique.clone(), t)]);
            Stmt::let_typed(Pat::Bind(unique), binder_types, value)
        } else {
            let ty = scheme_ty.or(binder_ty).or_else(|| value.ty.clone());
            Stmt::Fun {
                name: unique,
                rec: false,
                type_params,
                dicts,
                dict_constraints,
                ty,
                value,
            }
        }
    }

    /// `name = value` or `name op= value` (and mutable field targets).
    fn assign(&mut self, node: &Node) -> Stmt {
        let mut children = node.nodes();
        let target = children.next();
        let compound = node.child_tokens().find_map(|t| t.kind.compound_base_op());
        if let Some(target) = target.filter(|t| t.kind == K::FieldExpr) {
            return self.assign_field(node, target, children.next(), compound);
        }
        if let Some(target) = target.filter(|t| t.kind == K::IndexExpr) {
            return self.assign_index(node, target, children.next(), compound);
        }
        let token = target.and_then(|t| t.child_tokens().find(|t| t.kind == K::Ident));
        let unique = token
            .and_then(|t| self.local(t.text(self.text), t.start))
            .map_or_else(
                || panic!("the checker resolved the target of an assignment"),
                str::to_owned,
            );
        let value = match children.next() {
            Some(value) => self.expr(value),
            None => Expr::new(ExprKind::Lit(Lit::Unit), self.span(node)),
        };
        if let Some(base_op) = compound {
            let span = self.span(node);
            let target_span = target.map_or(span, |t| self.span(t));
            let op_ty = target
                .and_then(|t| self.ir_type(t.range()))
                .or_else(|| value.ty.clone());
            let lhs = Expr::with_ty(ExprKind::Var(unique.clone()), target_span, op_ty.clone());
            let combined = self.compound_binary(node.range(), base_op, lhs, value, op_ty, span);
            return Stmt::Assign(unique, combined);
        }
        let value = if self.typing.lazy_sets.contains(&node.range()) {
            super::lazy::written(value)
        } else {
            value
        };
        Stmt::Assign(unique, value)
    }

    fn assign_field(
        &mut self,
        node: &Node,
        target: &Node,
        value_node: Option<&Node>,
        compound: Option<K>,
    ) -> Stmt {
        let receiver = self.expr(target.nodes().next().expect("checked field receiver"));
        let field = self.token_text(target, K::Ident).expect("checked field");
        let owner = self.typing.storage_accesses[&node.range()].clone();
        let unit_ty = super::types::lang_bare(Lang::Unit);
        let Some(base_op) = compound else {
            let value = self.expr(value_node.expect("checked assignment value"));
            let op = flick_ir::StorageOp::Store { owner, field };
            let mut store = self.storage_expr(op, vec![receiver, value], node);
            store.ty = unit_ty;
            return Stmt::Expr(store);
        };
        // Evaluate receiver once, load old value, evaluate RHS, compute result, then store.
        let span = self.span(node);
        let recv_ty = receiver.ty.clone();
        let recv_name = self.hidden("$recv");
        let recv_bt = recv_ty
            .clone()
            .map_or_default(|t| vec![(recv_name.clone(), t)]);
        let bind_recv = Stmt::let_typed(Pat::Bind(recv_name.clone()), recv_bt, receiver);

        let op_ty = self.ir_type(target.range());
        let load_op = flick_ir::StorageOp::Load {
            owner: owner.clone(),
            field: field.clone(),
        };
        let load_recv = Expr::with_ty(ExprKind::Local(recv_name.clone()), span, recv_ty.clone());
        let mut load = self.storage_expr(load_op, vec![load_recv], node);
        load.ty.clone_from(&op_ty);
        let old_name = self.hidden("$old");
        let old_bt = op_ty
            .clone()
            .map_or_default(|t| vec![(old_name.clone(), t)]);
        let bind_old = Stmt::let_typed(Pat::Bind(old_name.clone()), old_bt, load);

        let rhs = self.expr(value_node.expect("checked assignment value"));
        let op_ty = op_ty.or_else(|| rhs.ty.clone());
        let lhs = Expr::with_ty(ExprKind::Local(old_name), span, op_ty.clone());
        let combined = self.compound_binary(node.range(), base_op, lhs, rhs, op_ty, span);

        let store_recv = Expr::with_ty(ExprKind::Local(recv_name), span, recv_ty);
        let store_op = flick_ir::StorageOp::Store { owner, field };
        let mut store = self.storage_expr(store_op, vec![store_recv, combined], node);
        store.ty.clone_from(&unit_ty);
        let block = Expr::with_ty(
            ExprKind::Block(vec![bind_recv, bind_old], Box::new(store)),
            span,
            unit_ty,
        );
        Stmt::Expr(block)
    }

    pub(super) fn compound_binary(
        &mut self,
        key: Range,
        base_op: K,
        lhs: Expr,
        rhs: Expr,
        ty: Option<flick_ir::TypeRef>,
        span: Span,
    ) -> Expr {
        if let Some(generic) = self.generic_binary(key, base_op, &lhs, &rhs, ty.clone(), span) {
            return generic;
        }
        let op = match base_op {
            K::PlusPlus if self.typing.list_concat.contains(&key) => BinOp::ListConcat,
            K::PlusPlus => BinOp::Concat,
            k => BinOp::Arith(arith_of(k).unwrap_or(Arith::Add), self.num(key)),
        };
        Expr::with_ty(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span, ty)
    }
}
