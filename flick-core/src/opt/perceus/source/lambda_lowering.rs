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
        self.pattern(&first.pat, 1, &mut inside, &mut function, span)?;
        if let (Pat::Bind(name), Some(ty)) = (&first.pat, &first.ty) {
            self.debug_types.insert(name.clone(), ty.clone());
        }
        self.name_binders(&first.pat, &first.binder_types, &inside, &mut function);
        let saved_hr = self.higher_rank_locals.clone();
        if let Pat::Bind(param_name) = &first.pat {
            if let Some(pty) = &first.ty
                && let Some(target) = aggregates::FallbackTarget::from_higher_rank_type(pty)
            {
                self.higher_rank_locals.insert(param_name.clone(), target);
            } else {
                self.higher_rank_locals.remove(param_name);
            }
        }
        let saved_for = self.active_for_loop.take();
        let body_block = if rest.is_empty() {
            if loops::contains_direct_unwrap(body) {
                let result = self.function_boundary(body, &inside, &mut function, span);
                self.active_for_loop = saved_for;
                self.higher_rank_locals = saved_hr;
                function.finish(result?).body
            } else {
                let result = self.expr_tail(body, &inside, function);
                self.active_for_loop = saved_for;
                self.higher_rank_locals = saved_hr;
                result?
            }
        } else {
            // Later curried stages capture the OUTER recursive self. They
            // must not remap its source name to their own inner self token.
            let result = self.lambda(rest, body, &inside, None, &mut function, span);
            self.active_for_loop = saved_for;
            self.higher_rank_locals = saved_hr;
            function.finish(result?).body
        };
        let mut hints = BTreeMap::from([(0, CandidateShape::Never)]);
        if let Some(flick_ir::IrType::Record { fields, tail: None }) = first.ty.as_deref() {
            hints.insert(1, CandidateShape::RecordExact(fields.len()));
        }
        self.finish_with_hints(
            code,
            &SpannedFunction {
                params: vec![0, 1],
                body: body_block,
            },
            &hints,
        )?;
        let result = if rest.is_empty() { body.ty.clone() } else { None };
        self.mark_function(code, kind, Some(span), result);
        block.emit(Operation::Closure { code, captures }, span)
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
