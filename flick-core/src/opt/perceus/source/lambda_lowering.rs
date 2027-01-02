// Lambdas and task bodies: closure-converted functions with their captures.

impl Lower<'_> {
    fn lambda(
        &mut self,
        params: &[Param],
        body: &Expr,
        env: &Env,
        recursive: Option<&str>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let Some((first, rest)) = params.split_first() else {
            return Err(unsupported("zero-parameter lambda", span));
        };
        let kind = self.take_debug_entry();
        let whole = Expr::new(
            ExprKind::Lambda {
                params: params.to_vec(),
                body: Box::new(body.clone()),
            },
            span,
        );
        let mut names = free(&whole);
        if let Some(name) = recursive {
            names.remove(name);
        }
        let names: Vec<_> = names.into_iter().collect();
        let captures = names
            .iter()
            .map(|name| lookup(env, name, span))
            .collect::<Result<_, _>>()?;
        let code = self.reserve(span)?;
        let mut function = Code::new(vec![0, 1]);
        let mut inside = Env::new();
        for (index, name) in names.into_iter().enumerate() {
            let value = function.emit(
                Operation::Project {
                    object: 0,
                    field: index,
                    rep: ValueRep::Cell,
                },
                span,
            )?;
            function.name(value, &name);
            inside.insert(name, value);
        }
        if let Some(name) = recursive {
            inside.insert(name.to_owned(), 0);
        }
        let saved_hr = self.higher_rank_locals.clone();
        self.bind_param(first, 1, &mut inside, &mut function, span)?;
        let saved_for = self.active_for_loop.take();
        let body_block = if rest.is_empty() {
            self.function_body(body, &inside, function, span)
        } else {
            // Later curried stages capture the OUTER recursive self. They
            // must not remap its source name to their own inner self token.
            self.lambda(rest, body, &inside, None, &mut function, span)
                .map(|result| function.finish(result).body)
        };
        self.active_for_loop = saved_for;
        self.higher_rank_locals = saved_hr;
        let body_block = body_block?;
        let mut hints: BTreeMap<_, _> = filled([(0, CandidateShape::Never)]);
        hints.extend(param_hint(first, 1));
        self.finish_with_hints(
            code,
            &SpannedFunction {
                params: vec![0, 1],
                body: body_block,
            },
            &hints,
        )?;
        let result = if rest.is_empty() {
            body.ty.clone()
        } else {
            body.ty.clone().and_then(|res| {
                rest.iter().rev().try_fold(res, |acc, param| {
                    Some(TypeRef::new(flick_ir::IrType::Fun {
                        param: param.ty.clone()?,
                        stage: param.stage,
                        result: acc,
                    }))
                })
            })
        };
        self.mark_function(code, kind, Some(span), result);
        block.emit(Operation::Closure { code, captures }, span)
    }

    /// Binds the names of `param`, whose value is `local`, in `env`.
    fn bind_param(
        &mut self,
        param: &Param,
        local: Local,
        env: &mut Env,
        function: &mut Code,
        span: Span,
    ) -> Result<(), LowerError> {
        self.pattern(&param.pat, local, env, function, span)?;
        if let (Pat::Bind(name), Some(ty)) = (&param.pat, &param.ty) {
            self.debug_types.insert(name.clone(), ty.clone());
        }
        self.name_binders(&param.pat, &param.binder_types, env, function);
        if let Pat::Bind(name) = &param.pat {
            if let Some(ty) = &param.ty
                && let Some(target) = aggregates::FallbackTarget::from_higher_rank_type(ty)
            {
                self.higher_rank_locals.insert(name.clone(), target);
            } else {
                self.higher_rank_locals.remove(name);
            }
        }
        Ok(())
    }

    /// The body of a function whose parameters `env` binds.
    fn function_body(
        &mut self,
        body: &Expr,
        env: &Env,
        mut function: Code,
        span: Span,
    ) -> Result<SpannedBlock, LowerError> {
        if loops::contains_direct_unwrap(body) {
            let result = self.function_boundary(body, env, &mut function, span)?;
            Ok(function.finish(result).body)
        } else {
            self.expr_tail(body, env, function)
        }
    }

    fn task(
        &mut self,
        body: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        let names: Vec<_> = free(body).into_iter().collect();
        let captures = names
            .iter()
            .map(|name| lookup(env, name, span))
            .collect::<Result<_, _>>()?;
        let code = self.reserve(span)?;
        let mut function = Code::new(vec![0, 1]);
        let mut inside = Env::new();
        for (field, name) in names.into_iter().enumerate() {
            let value = function.emit(
                Operation::Project {
                    object: 0,
                    field,
                    rep: ValueRep::Cell,
                },
                span,
            )?;
            function.name(value, &name);
            inside.insert(name, value);
        }
        let saved_for = self.active_for_loop.take();
        let body_block = if loops::contains_direct_unwrap(body) {
            let result = self.function_boundary(body, &inside, &mut function, span);
            self.active_for_loop = saved_for;
            function.finish(result?).body
        } else {
            let result = self.expr_tail(body, &inside, function);
            self.active_for_loop = saved_for;
            result?
        };
        self.finish_closure(
            code,
            &SpannedFunction {
                params: vec![0, 1],
                body: body_block,
            },
        )?;
        self.mark_function(code, DebugFunctionKind::Lambda, Some(span), None);
        block.emit(Operation::Task { code, captures }, span)
    }
}

/// The shape a record parameter has for a reuse of its cell.
fn param_hint(param: &Param, local: Local) -> Option<(Local, CandidateShape)> {
    match param.ty.as_deref()? {
        flick_ir::IrType::Record { fields, tail: None } => {
            Some((local, CandidateShape::RecordExact(fields.len())))
        }
        _ => None,
    }
}
