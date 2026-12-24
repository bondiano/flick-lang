/// Heap-boxed per-call state kept off [`Checker::apply_each`]'s recursive frame.
struct ApplyState {
    since: usize,
    parametric: bool,
    first: Option<Type>,
    borrow: Option<ActiveBorrow>,
    lent: Option<ForeignLoan>,
    layer_run_ro: Option<Type>,
    unknown: Vec<Type>,
    params: Vec<Type>,
    watched: Option<(String, String)>,
    marked: Vec<usize>,
    given: Vec<super::facts::Given>,
    end: u32,
}

/// Heap-boxed per-argument state across the recursive `Checker::argument` call.
struct FunArgStep {
    param: Box<Type>,
    effects: Option<Box<Effects>>,
    result: Box<Type>,
    provides_ro: Option<Type>,
    marks: (usize, usize, usize),
    entered_layer_run: bool,
}

impl Checker<'_> {
    #[inline(never)]
    fn constrain_layer_succeed_inputs(&mut self, head: &Node, next: &Type, span: Span) {
        if matches!(
            self.typing.names.get(&head.range()),
            Some(Ref::Value { module, name }) if lang::is(Lang::LayerSucceed, module, name)
        ) && let Some((inputs, _, _)) = self.layer_parts(next)
        {
            let io_bound = super::effects::sealed::SealedEffect::Io.row();
            let site = self.expected_site(&io_bound, super::ty::Written::default());
            self.sub_row(&inputs, &io_bound, site, span, false);
        }
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn open_apply(&mut self, head: &Node, args: &[&Node]) -> (Box<ApplyState>, Type) {
        let since = self.diagnostics.len();
        // a local `forall v. τ^v -> σ` keeps its argument out of its result
        let parametric = self.local_parametric(head);
        // `.email user`, `(fun r -> r.id) p`: a function applied where it is
        // written takes the type of its parameter from the argument, inferred
        // first, as `let r = user` would give it
        let first = self.apply_written_first(head, args);
        self.note_callee(head, args);
        let ty = self.infer(head);
        let borrow = self.begin_borrow_call(head, args);
        let lent = self.cx.ownership.lent.take().filter(|_| borrow.is_none());
        let layer_run_ro = self.layer_run_outputs(head, &ty);
        // the places a plugin watches: read before any argument, so an
        // application of a name none watches pays only the lookup
        let watched = self.watched_name(head);
        let marked = self.suspended_params(head);
        let end = args.last().map_or(head.range().1, |last| last.range().1);
        (
            Box::new(ApplyState {
                since,
                parametric,
                first,
                borrow,
                lent,
                layer_run_ro,
                unknown: Vec::new(),
                params: Vec::new(),
                watched,
                marked,
                given: Vec::new(),
                end,
            }),
            ty,
        )
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn try_gather_args(
        &mut self,
        head: &Node,
        ty: &mut Type,
        remaining: &[&Node],
        at: (usize, u32),
    ) -> bool {
        if let Some(gathered) = self.gather(head, ty, remaining, at) {
            *ty = gathered;
            true
        } else {
            false
        }
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn prepare_apply_step(
        &mut self,
        head: &Node,
        args: &[&Node],
        i: usize,
        span: Span,
        ty: &Type,
        state: &ApplyState,
    ) -> Result<Box<FunArgStep>, Type> {
        let (mut param, mut effects, result) =
            match self.callable_through(ty, (span.start, span.end), self.span(head)) {
                Type::Fun {
                    param,
                    effects,
                    stage,
                    result,
                    ..
                } => (param, effects.or_else(|| stage.empty_runtime_effects()), result),
                other => return Err(other),
            };
        self.attach_discharged_arrow(&mut param, &mut effects, &result);
        let provides_ro = effects
            .as_deref()
            .and_then(|e| e.provides.clone())
            .or_else(|| (i == 1).then(|| state.layer_run_ro.clone()).flatten());
        let marks = (
            self.cx.regions.provided.len(),
            self.cx.regions.provided_late.len(),
            self.cx.subrows.len(),
        );
        let entered_layer_run = self.begin_layer_run_arg(head, args[i], provides_ro.as_ref(), span);
        if let Some(ref b) = state.borrow {
            if i == 0 {
                self.before_borrow_receiver(b);
            } else if i == 1 {
                self.before_borrow_callback(b);
            }
        }
        Ok(Box::new(FunArgStep {
            param,
            effects,
            result,
            provides_ro,
            marks,
            entered_layer_run,
        }))
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    #[allow(clippy::too_many_arguments)]
    #[expect(
        clippy::boxed_local,
        reason = "keeps FunArgStep off apply_each's recursive stack frame"
    )]
    fn finish_fun_arg(
        &mut self,
        head: &Node,
        arg: &Node,
        i: usize,
        span: Span,
        ty: &Type,
        step: Box<FunArgStep>,
        argument: &Type,
        state: &mut ApplyState,
        defaults: &mut Vec<(Type, usize)>,
    ) -> Type {
        let FunArgStep {
            param,
            effects,
            result,
            provides_ro,
            marks,
            entered_layer_run,
        } = *step;
        if let Some(ref b) = state.borrow {
            if i == 0 {
                self.after_borrow_receiver(b);
            } else if i == 1 {
                self.after_borrow_callback(b);
            }
        }
        if let Some(loan) = &mut state.lent {
            self.lend_argument(loan, i, arg, argument);
        }
        if entered_layer_run {
            self.cx.regions.immediate_provide = None;
        }
        if let Some(ro) = provides_ro.as_ref() {
            self.finish_layer_run_arg(
                head,
                ty,
                &param,
                effects.as_deref(),
                ro,
                span,
                entered_layer_run,
                marks,
                defaults,
            );
        } else if let Some(e) = effects {
            let e = self.live_call(ty, &e);
            let local = self.in_local_stage();
            let loan = state.borrow.as_ref().filter(|_| i == 1);
            if loan.is_some_and(|b| self.nested_loan(b)) {
            } else if local && self.raises(head) {
                self.raise_locally(&e, span);
            } else if local && self.local_pass(head, &e, span) {
            } else {
                self.mark_pass(self.raises(head));
                self.call_effects(&e, span);
                self.clear_pass();
            }
        }
        let is_layer_arg = self.layer_parts(&param).is_some();
        state.params.push(*param);
        let result = self.instantiate(&result, span);
        let mut next =
            self.application_result(result, ty, argument, state.parametric && i == 0, span);
        if let (Some(borrow), 1) = (&state.borrow, i) {
            next = self.loan_result(borrow, arg, next);
        }
        if i == 1 {
            self.constrain_layer_succeed_inputs(head, &next, span);
        }
        self.refine_after_arg(i == 0, is_layer_arg, state.layer_run_ro.as_ref(), &mut next);
        self.ownership_partial_apply(next, argument)
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    #[allow(clippy::too_many_arguments)]
    fn apply_non_fun(
        &mut self,
        head: &Node,
        args: &[&Node],
        i: usize,
        span: Span,
        callable: Type,
        checked: Option<Type>,
        unknown: &mut Vec<Type>,
    ) -> Result<Option<Type>, Type> {
        match callable {
            Type::Error => {
                let inferred = checked.unwrap_or_else(|| self.infer(args[i]));
                unknown.push(inferred);
                Ok(None)
            }
            meta @ Type::Meta(_) => self
                .apply_meta(head, args, i, span, &meta, checked)
                .map(Some),
            other => Err(self.not_a_function(&other, span, (head, args, i))),
        }
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn close_apply(
        &mut self,
        head: &Node,
        args: &[&Node],
        hint: &StubHint<'_>,
        ty: &mut Type,
        state: &mut ApplyState,
    ) {
        // the pipe this application is a stage of gives the last argument
        self.cx.ownership.lent = state.lent.take().filter(|loan| loan.waits(args.len()));
        // a call that gave all but its children has none
        if !self
            .typing
            .gathered
            .contains_key(&(head.range().0, state.end))
            && let Some(gathered) = self.gather(head, ty, &[], (args.len(), state.end))
        {
            *ty = gathered;
        }
        if state.unknown.len() == args.len() && head.kind == K::NameExpr {
            self.stub_fix(state.since, head, args, &state.unknown, hint);
        }
        let watched = state.watched.take();
        let given = mem::take(&mut state.given);
        self.finish_apply(head, args, &state.params, watched, given);
    }
}
