impl Lower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive dispatch from compiler expression forms to ownership operations"
    )]
    fn expr(&mut self, expr: &Expr, env: &Env, block: &mut Code) -> Result<Local, LowerError> {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Lit(value) => block.emit(Operation::Literal(plain(value)), span),
            ExprKind::ServiceTag(key) => block.emit(Operation::ServiceTag(key.clone()), span),
            ExprKind::Local(name) => lookup(env, name, span),
            ExprKind::Var(name) => {
                let handle = lookup(env, name, span)?;
                block.emit(Operation::VarGet(handle), span)
            }
            ExprKind::Label(name) => block.emit(Operation::Label(name.clone()), span),
            ExprKind::Unwrap(operand) => {
                let option = self.expr(operand, env, block)?;
                block.emit(Operation::UnwrapOption(option), span)
            }
            ExprKind::Loop { condition, body } => self.loop_expr(condition, body, env, block, span),
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => self.control_loop(id, condition.as_deref(), body, *iterable, env, block, span),
            ExprKind::LoopExit { id, value } => {
                self.loop_exit(id, value.as_deref(), env, block, span)
            }
            ExprKind::Generate {
                body,
                strict,
                sync,
                limit,
            } => self.generate(body, *strict, *sync, limit.as_deref(), env, block, span),
            ExprKind::Each {
                stop,
                pat,
                source,
                body,
                ..
            } => self.each(stop.as_deref(), pat, source, body, env, block, span),
            ExprKind::Yield(value) => self.yield_expr(value, env, block, span),
            ExprKind::Global { module, name, .. } => {
                let name = Name::new(module, name);
                self.enqueue_global(&name, Some(span));
                block.emit(Operation::Global(name), span)
            }
            ExprKind::Lambda { params, body } => self.lambda(params, body, env, None, block, span),
            ExprKind::Abstract(names, body) => {
                let params = abstract_params(names);
                self.lambda(&params, body, env, None, block, span)
            }
            ExprKind::App { func, arg, .. } if func.kind.is_lang(Lang::AwaitEff) => {
                let task = self.expr(arg, env, block)?;
                block.emit(Operation::Await(task), span)
            }
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                if let Some(con) = saturated_constructor(expr) {
                    return self.saturated_constructor_expr(con, expr, env, block, span);
                }
                if let Some(local) = self.try_saturated_queue_intrinsic(expr, env, block, span)? {
                    return Ok(local);
                }
                if let Some(kind) = saturated_hamt_intrinsic(expr) {
                    return self.saturated_hamt_intrinsic_expr(kind, expr, env, block, span);
                }
                if let Some(local) = self.try_saturated_scalar_bitop(expr, env, block, span)? {
                    return Ok(local);
                }
                if let Some(local) = self.try_saturated_list_get(expr, env, block, span)? {
                    return Ok(local);
                }
                if let Some(local) = self.try_fallback_boundary_call(expr, env, block, false)? {
                    return Ok(local);
                }
                if let Some(local) = self.direct_call(expr, env, block, span)? {
                    return Ok(local);
                }
                let (function, argument) = if *arg_first {
                    let argument = self.expr(arg, env, block)?;
                    (self.expr(func, env, block)?, argument)
                } else {
                    let function = self.expr(func, env, block)?;
                    (function, self.expr(arg, env, block)?)
                };
                block.emit(Operation::Apply { function, argument }, span)
            }
            ExprKind::Block(statements, result) => self.block(statements, result, env, block),
            ExprKind::If(condition, yes, no) => {
                self.conditional(condition, yes, no, env, block, span)
            }
            ExprKind::Match(value, arms) => {
                if let Some(result) = self.checked_read(value, arms, env, block, span)? {
                    return Ok(result);
                }
                self.matching(value, arms, env, block, span)
            }
            ExprKind::Binary(BinOp::And, left, right) => {
                self.short_circuit(true, left, right, env, block, span)
            }
            ExprKind::Binary(BinOp::Or, left, right) => {
                self.short_circuit(false, left, right, env, block, span)
            }
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::NotEq), left, right)
                if self.direct.active() && (is_float(left) || is_float(right)) =>
            {
                let left = self.expr(left, env, block)?;
                let right = self.expr(right, env, block)?;
                float_equality(*op, left, right, block, span)
            }
            ExprKind::Binary(op @ (BinOp::Same | BinOp::NotSame), left, right)
                if self.direct.active() && (object_literal(left).or(object_literal(right))).is_some() =>
            {
                self.equals_literal(*op, left, right, env, block, span)
            }
            ExprKind::Binary(op, left, right) => {
                let (left, right) = match (op, constructor(left), constructor(right)) {
                    (BinOp::Same | BinOp::NotSame, Some(left), Some(right))
                        if self.direct.active() =>
                    {
                        (left, right)
                    }
                    _ => (&**left, &**right),
                };
                let left = self.expr(left, env, block)?;
                let right = self.expr(right, env, block)?;
                block.emit(
                    Operation::Binary {
                        op: *op,
                        left,
                        right,
                    },
                    span,
                )
            }
            ExprKind::Not(value) => {
                let value = self.expr(value, env, block)?;
                block.emit(Operation::Not(value), span)
            }
            ExprKind::Neg(num, value) => {
                let value = self.expr(value, env, block)?;
                block.emit(Operation::Neg { num: *num, value }, span)
            }
            ExprKind::Tuple(values) if values.is_empty() => {
                block.emit(Operation::Literal(Lit::Unit), span)
            }
            ExprKind::Tuple(values) | ExprKind::List(values) => {
                let tag = if matches!(expr.kind, ExprKind::Tuple(_)) {
                    "$tuple"
                } else {
                    "$list"
                };
                let rep = if matches!(expr.kind, ExprKind::Tuple(_))
                    && self.aggregates.is_aggregate_tag("$tuple")
                {
                    ValueRep::Aggregate
                } else {
                    ValueRep::Cell
                };
                let layout = if rep.is_cell() {
                    self.aggregates.cell_layout(tag)
                } else {
                    None
                };
                let fields = values
                    .iter()
                    .map(|value| self.expr(value, env, block))
                    .collect::<Result<_, _>>()?;
                block.emit(
                    Operation::Construct {
                        tag: tag.into(),
                        fields,
                        rep,
                        layout,
                    },
                    span,
                )
            }
            ExprKind::Record(fields) => self.record(fields, ValueRep::Cell, env, block, span),
            ExprKind::Dictionary(fields) => {
                let entries = fields
                    .iter()
                    .map(|(label, value)| {
                        Ok((
                            label.clone(),
                            memory::DictionaryEntry::Value(self.expr(value, env, block)?),
                        ))
                    })
                    .collect::<Result<_, LowerError>>()?;
                block.emit(Operation::Dictionary { entries }, span)
            }
            ExprKind::RecordOverlay(left, right) => {
                self.record_overlay(expr, left, right, env, block, span)
            }
            ExprKind::Update(object, fields) => {
                self.lower_record_update(expr, object, fields, env, block, span)
            }
            ExprKind::Field(object, field) => {
                let slot = if !self.optimize_body() {
                    None
                } else if self.aggregates.specialize_record_reads {
                    object
                        .ty
                        .as_ref()
                        .and_then(|ty| ty.record_field_slot(field))
                } else {
                    field.slot
                };
                let object = self.expr(object, env, block)?;
                let field = field.label.clone();
                let read = match slot {
                    Some(slot) => Operation::FieldSlot {
                        object,
                        field,
                        slot,
                    },
                    _ => Operation::Field { object, field },
                };
                block.emit(read, span)
            }
            ExprKind::Method { dict, name, .. } => {
                let object = self.dictionary(dict, env, block, span)?;
                block.emit(
                    Operation::Method {
                        dictionary: object,
                        field: name.clone(),
                    },
                    span,
                )
            }
            ExprKind::Dicts(inner, dictionaries) => {
                if let ExprKind::Perform { effect, op, stages } = &inner.kind {
                    let dictionaries = dictionaries
                        .iter()
                        .map(|dictionary| self.dictionary(dictionary, env, block, span))
                        .collect::<Result<Vec<_>, _>>()?;
                    return self.perform(effect, op, stages, dictionaries, block, span);
                }
                if let Some(con) = saturated_constructor(expr) {
                    return self.saturated_constructor_expr(con, expr, env, block, span);
                }
                let mut function = self.expr(inner, env, block)?;
                for dictionary in dictionaries {
                    let argument = self.dictionary(dictionary, env, block, span)?;
                    function = block.emit(Operation::Apply { function, argument }, span)?;
                }
                Ok(function)
            }
            ExprKind::Con(constructor) => {
                self.constructor(constructor, vec![], expr.ty.as_ref(), block, span)
            }
            ExprKind::Ignore(value) => {
                self.expr(value, env, block)?;
                block.emit(Operation::Literal(Lit::Unit), span)
            }
            ExprKind::Lift(value, _) => self.expr(value, env, block),
            ExprKind::Task(body) => self.task(body, env, block, span),
            ExprKind::Within(owner, call) => self.within(owner, call, env, block, span),
            ExprKind::Storage(storage) => {
                let local = self.private_storage(storage, expr.ty.as_deref(), env, block, span)?;
                if let Some(evidence) = &storage.evidence {
                    block.record_evidence(local, evidence);
                }
                Ok(local)
            }
            ExprKind::ReadOwnerEvidence => block.emit(Operation::ReadOwnerEvidence, span),
            ExprKind::WithOwnerEvidence(owner, call) => {
                let owner = self.expr(owner, env, block)?;
                self.owner_evidence(owner, call, env, block, span)
            }
            ExprKind::Await(value) => {
                let value = self.expr(value, env, block)?;
                block.emit(Operation::Await(value), span)
            }
            ExprKind::Handle(handler) if handler.is_try() => {
                self.try_only(handler, env, block, span)
            }
            ExprKind::Handle(handler) => self.handler(handler, env, block, span),
            ExprKind::Perform { effect, op, stages } => {
                self.perform(effect, op, stages, vec![], block, span)
            }
        }
    }

    fn block(
        &mut self,
        statements: &[Stmt],
        result: &Expr,
        env: &Env,
        block: &mut Code,
    ) -> Result<Local, LowerError> {
        let env = self.block_statements(statements, env, block)?;
        self.expr(result, &env, block)
    }

    fn block_statements(
        &mut self,
        statements: &[Stmt],
        env: &Env,
        block: &mut Code,
    ) -> Result<Env, LowerError> {
        let mut env = env.clone();
        for statement in statements {
            match statement {
                Stmt::Let {
                    pat: pattern,
                    value,
                    binder_types,
                } => {
                    let local = self.expr(value, &env, block)?;
                    self.pattern(pattern, local, &mut env, block, value.span)?;
                    self.name_binders(pattern, binder_types, &env, block);
                }
                Stmt::Expr(value) => {
                    self.expr(value, &env, block)?;
                }
                Stmt::Fun {
                    name,
                    rec,
                    dicts,
                    value,
                    ..
                } => {
                    let local = self.fun_stmt(name, *rec, dicts, value, &env, block)?;
                    block.name(local, name);
                    env.insert(name.clone(), local);
                }
                Stmt::Var { name, value, .. } => {
                    let init = self.expr(value, &env, block)?;
                    let handle = block.emit(Operation::VarMake(init), value.span)?;
                    env.insert(name.clone(), handle);
                }
                Stmt::Assign(name, value) => {
                    let var = lookup(&env, name, value.span)?;
                    let replacement = self.expr(value, &env, block)?;
                    block.emit(
                        Operation::VarSet {
                            var,
                            value: replacement,
                        },
                        value.span,
                    )?;
                }
            }
        }
        Ok(env)
    }

    #[inline(never)]
    fn short_circuit(
        &mut self,
        is_and: bool,
        left: &Expr,
        right: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if is_and {
            let no = Expr::new(ExprKind::Lit(Lit::Bool(false)), span);
            self.conditional(left, right, &no, env, block, span)
        } else {
            let yes = Expr::new(ExprKind::Lit(Lit::Bool(true)), span);
            self.conditional(left, &yes, right, env, block, span)
        }
    }

    #[inline(never)]
    fn fun_stmt(
        &mut self,
        name: &str,
        rec: bool,
        dicts: &[String],
        value: &Expr,
        env: &Env,
        block: &mut Code,
    ) -> Result<Local, LowerError> {
        let value = if dicts.is_empty() {
            value.clone()
        } else {
            Expr::new(
                ExprKind::Abstract(dicts.to_vec(), Box::new(value.clone())),
                value.span,
            )
        };
        if rec {
            match &value.kind {
                ExprKind::Lambda { params, body } => {
                    self.lambda(params, body, env, Some(name), block, value.span)
                }
                ExprKind::Abstract(names, body) => self.lambda(
                    &abstract_params(names),
                    body,
                    env,
                    Some(name),
                    block,
                    value.span,
                ),
                _ => Err(unsupported("recursive nonfunction", value.span)),
            }
        } else {
            self.expr(&value, env, block)
        }
    }
}

/// The constructor without fields whose tag `operand` reads: a marked function
/// compares the values, as the text of a tag takes memory. Only the comparison
/// the compiler writes for constructors reads a tag without a type of its own;
/// a field that a program calls `_tag` has one.
fn constructor(operand: &Expr) -> Option<&Expr> {
    match &operand.kind {
        ExprKind::Field(object, field)
            if field.label == "_tag"
                && operand.ty.is_none()
                && matches!(object.ty.as_deref(), Some(flick_ir::IrType::Named { .. })) =>
        {
            Some(object)
        }
        _ => None,
    }
}
