impl Lower<'_> {
    fn reserve(&mut self, span: Span) -> Result<CodeId, LowerError> {
        let code = self.next;
        self.next = self.next.checked_add(1).ok_or(LowerError::Limit(span))?;
        Ok(code)
    }

    fn finish(&mut self, code: CodeId, function: &SpannedFunction) -> Result<(), LowerError> {
        self.finish_with_hints(code, function, &BTreeMap::new())
    }

    fn finish_closure(
        &mut self,
        code: CodeId,
        function: &SpannedFunction,
    ) -> Result<(), LowerError> {
        let hints = BTreeMap::from([(0, CandidateShape::Never)]);
        self.finish_with_hints(code, function, &hints)
    }

    /// Includes closures and helpers of the current definition, even when
    /// the VM lowers a direct entry point for an allocation check.
    fn optimize_body(&self) -> bool {
        self.optimize != Some(flick_ir::OptimizeMode::None)
    }

    fn finish_with_hints(
        &mut self,
        code: CodeId,
        spanned: &SpannedFunction,
        hints: &BTreeMap<Local, CandidateShape>,
    ) -> Result<(), LowerError> {
        let raw = Function {
            params: spanned.params.clone(),
            body: spanned.body.block.clone(),
        };
        let function = if self.enable_reuse && self.optimize_body() {
            insert_fbip_with_hints(&raw, hints)
        } else {
            insert_without_reuse(&raw)
        }
        .map_err(|error| LowerError::Ownership { code, error })?;
        let mut instr_idx = 0usize;
        let mut emits = Vec::with_capacity(spanned.body.spans.len());
        record_block_op_spans(
            code,
            &function.body,
            &spanned.body.spans,
            &mut instr_idx,
            &mut emits,
            &mut self.program.op_spans,
        );
        debug_assert_eq!(
            emits.len(),
            spanned.body.spans.len(),
            "span count mismatch for memory code {code}"
        );
        for (emit, evidence) in &spanned.body.evidence {
            self.program
                .op_evidence
                .insert((code, emits[*emit]), evidence.clone());
        }
        #[cfg(not(target_arch = "wasm32"))]
        for (emit, claim) in &spanned.body.ownership {
            self.program
                .op_ownership
                .insert((code, emits[*emit]), claim.clone());
        }
        self.program.functions.insert(code, function);
        self.record_debug_names(code, &spanned.body.names, &emits);
        Ok(())
    }

    fn enqueue_global(&mut self, name: &Name, span: Option<Span>) {
        if !self.initializers.contains_key(name) && self.queued_globals.insert(name.clone()) {
            self.pending_globals.push_back((name.clone(), span));
        }
    }

    #[cfg_attr(
        target_arch = "wasm32",
        expect(
            clippy::unused_self,
            reason = "list_fuse context is native-only because flick-backend-support is gated off wasm32"
        )
    )]
    fn maybe_fuse_list(&mut self, owner: &Name, expr: &Expr) -> Option<Expr> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            if !self.optimize_body() {
                return None;
            }
            self.list_fuse
                .as_mut()
                .and_then(|ctx| ctx.fuse_expr(owner, expr))
        }
        #[cfg(target_arch = "wasm32")]
        {
            let _ = (owner, expr);
            None
        }
    }

    fn global(&mut self, name: &Name, span: Option<Span>) -> Result<(), LowerError> {
        if self.initializers.contains_key(name) {
            return Ok(());
        }
        if name.module == "$rt" {
            return self.synth_rt_global(name, span);
        }
        let Some(&item) = self.sources.get(name) else {
            if self.external_globals.contains(name) {
                return Ok(());
            }
            return Err(LowerError::UnknownGlobal {
                name: name.clone(),
                span,
            });
        };
        let code = self.reserve(item.span)?;
        // Register before visiting the body: recursive functions refer to
        // a global symbol, never capture their own global root.
        self.initializers.insert(name.clone(), code);
        self.program.globals.push(Global {
            name: name.clone(),
            initializer: code,
        });
        if let Some(collector) = &mut self.typed {
            match &item.kind {
                ItemKind::Value { ty: Some(ty), .. } => {
                    collector.record_global_type(name.clone(), ty.clone());
                }
                ItemKind::Destructure { binder_types, .. } => {
                    if let Some((_, ty)) = binder_types.iter().find(|(b, _)| b == &name.name) {
                        collector.record_global_type(name.clone(), ty.clone());
                    }
                }
                _ => {}
            }
        }
        let mut block = Code::new(vec![]);
        let entry = matches!(&item.kind, ItemKind::Value { dicts, body, .. }
            if dicts.is_empty() && matches!(body.kind, ExprKind::Lambda { .. }));
        let saved_owner = self.enter_debug_owner(name, entry);
        let prev_in_fallback = self.current_in_fallback;
        self.current_in_fallback = self
            .aggregates
            .is_fallback_function(&name.module, &name.name);
        let value_result = match &item.kind {
            ItemKind::Value { dicts, body, .. } if self.direct.demands(name) => {
                self.curried_entry(name, dicts, body, &mut block)
            }
            ItemKind::Value { dicts, body, .. } => {
                let fused = self.maybe_fuse_list(name, body);
                let body = fused.as_ref().unwrap_or(body);
                if dicts.is_empty() {
                    if loops::contains_direct_unwrap(body) {
                        self.function_boundary(body, &Env::new(), &mut block, item.span)
                    } else {
                        self.expr(body, &Env::new(), &mut block)
                    }
                } else {
                    let body = Expr::new(
                        ExprKind::Abstract(dicts.clone(), Box::new(body.clone())),
                        body.span,
                    );
                    self.expr(&body, &Env::new(), &mut block)
                }
            }
            ItemKind::Foreign(value) => self.foreign(value, name, item.span, &mut block),
            ItemKind::Instance { info, methods } => {
                let mut fused_methods: Option<Vec<(String, Expr)>> = None;
                for (idx, (m_name, m_body)) in methods.iter().enumerate() {
                    if let Some(rewritten) = self.maybe_fuse_list(name, m_body) {
                        let list = fused_methods.get_or_insert_with(|| methods.clone());
                        list[idx] = (m_name.clone(), rewritten);
                    }
                }
                let methods = fused_methods.as_deref().unwrap_or(methods);
                self.instance(info, methods, &[], &mut block, item.span)
            }
            ItemKind::Destructure { pattern, body, .. } => {
                let fused = self.maybe_fuse_list(name, body);
                let body = fused.as_ref().unwrap_or(body);
                self.global_destructure(name, pattern, body, item.span, &mut block)
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {
                unreachable!("only value definitions are indexed")
            }
        };
        self.current_in_fallback = prev_in_fallback;
        let finished = value_result.and_then(|value| self.finish(code, &block.finish(value)));
        self.mark_function(code, DebugFunctionKind::Initializer, None, None);
        self.leave_debug_owner(saved_owner);
        finished
    }

    fn global_destructure(
        &mut self,
        name: &Name,
        pattern: &Pat,
        body: &Expr,
        span: Span,
        block: &mut Code,
    ) -> Result<Local, LowerError> {
        let bindings = memory::pattern_bindings(pattern)
            .map_err(|error| LowerError::Pattern { error, span })?;
        let field = bindings
            .iter()
            .position(|bound| bound == &name.name)
            .ok_or_else(|| LowerError::UnknownGlobal {
                name: name.clone(),
                span: Some(span),
            })?;
        let shared = Name::new(
            &name.module,
            &format!(
                "$destructure:{}:{}:{}",
                span.file.index(),
                span.start,
                span.end
            ),
        );
        if !self.initializers.contains_key(&shared) {
            let shared_code = self.reserve(span)?;
            self.initializers.insert(shared.clone(), shared_code);
            self.program.globals.push(Global {
                name: shared.clone(),
                initializer: shared_code,
            });
            let mut shared_block = Code::new(vec![]);
            let evaluated = self.expr(body, &Env::new(), &mut shared_block)?;
            let mut env = Env::new();
            self.pattern(pattern, evaluated, &mut env, &mut shared_block, span)?;
            let fields = bindings
                .iter()
                .map(|bound| lookup(&env, bound, span))
                .collect::<Result<Vec<_>, _>>()?;
            let packed = shared_block.emit(
                Operation::Construct {
                    tag: "$tuple".into(),
                    fields,
                    rep: ValueRep::Cell,
                    layout: None,
                },
                span,
            )?;
            self.finish(shared_code, &shared_block.finish(packed))?;
        }
        let tuple = block.emit(Operation::Global(shared), span)?;
        block.emit(
            Operation::Project {
                object: tuple,
                field,
                rep: ValueRep::Cell,
            },
            span,
        )
    }

    fn foreign(
        &mut self,
        value: &Foreign,
        name: &Name,
        span: Span,
        block: &mut Code,
    ) -> Result<Local, LowerError> {
        if app_fail::is_binding(value) {
            return self.app_fail(value, name, span, block);
        } else if let Some(result) = self.adapted_foreign(value, name, span, block) {
            return result;
        }
        if value.binding.module_export() == Some(("flick:rt", "listShow")) {
            if !list_show::supports(value) {
                return Err(unsupported("listShow ownership adapter", span));
            }
            return self.expr(&list_show::expression(span), &Env::new(), block);
        }
        if value.binding.module_export() == Some(("flick:rt", "fromResult")) {
            if !failures::supports(value) {
                return Err(unsupported("fromResult ownership adapter", span));
            }
            return self.intrinsic(Intrinsic::FromResult, false, vec![], block, span);
        }
        let from = value.binding.module_export().map(|(from, _)| from);
        #[cfg(not(target_arch = "wasm32"))]
        let is_embed_host = |f: &str| f == "host" || f.starts_with("host:");
        #[cfg(not(target_arch = "wasm32"))]
        let is_native_c_candidate = self.allow_native_c_ffi
            && from.is_some_and(|from| {
                !from.starts_with("flick:")
                    && !from.starts_with("plugin:")
                    && !from.starts_with("wit:")
                    && !is_embed_host(from)
            });
        // VM plugin and (native) embedder host functions are calls of the VM itself, in any lowering
        let can_bridge_foreign = from.is_some_and(|from| {
            #[cfg(not(target_arch = "wasm32"))]
            if is_embed_host(from) {
                return true;
            }
            from.starts_with("plugin:")
        }) || (self.allow_foreign_bridge
            && (!self.stdlib_foreign_only || from.is_some_and(|f| f.starts_with("flick:"))));
        let kind = match foreign_intrinsic(value) {
            #[cfg(not(target_arch = "wasm32"))]
            None if is_native_c_candidate => {
                let c_abi = c_abi::build_c_call_abi(
                    value,
                    &self.c_catalog,
                    self.declarations.as_ref(),
                    &self.module_dirs,
                    span,
                )?;
                return self.foreign_bridge_with_c_abi(value, name, span, Some(c_abi), block);
            }
            Some(Intrinsic::Host(HostPrimitive::ProcessSpawn)) | None if can_bridge_foreign => {
                return self.foreign_bridge(value, name, span, block);
            }
            Some(kind) => kind,
            None => {
                return Err(unsupported(
                    format!("foreign binding {:?}", value.binding),
                    span,
                ));
            }
        };
        if !foreign_intrinsic_adapter_valid(value, kind) {
            if can_bridge_foreign {
                return self.foreign_bridge(value, name, span, block);
            }
            return Err(unsupported("foreign ownership adapter", span));
        }
        let unit = value.adapter.result.unit && !writes(kind);
        self.intrinsic(kind, unit, vec![], block, span)
    }

    fn intrinsic(
        &mut self,
        kind: Intrinsic,
        unit: bool,
        arguments: Vec<Local>,
        block: &mut Code,
        span: Span,
    ) -> Result<Local, LowerError> {
        if arguments.len() == kind.arity() {
            let result = block.emit(
                Operation::Intrinsic {
                    kind,
                    args: arguments,
                },
                span,
            )?;
            return if unit {
                block.emit(Operation::Literal(Lit::Unit), span)
            } else {
                Ok(result)
            };
        }
        if arguments.is_empty()
            && let Some(arguments) = block.take_waiting(kind.arity())
        {
            let result = self.intrinsic(kind, unit, arguments, block, span)?;
            block.saturation = Some(Saturation::Done(result));
            return Ok(result);
        }
        let code = self.reserve(span)?;
        let mut function = Code::new(vec![0, 1]);
        let mut inside = Vec::new();
        for field in 0..arguments.len() {
            inside.push(function.emit(
                Operation::Project {
                    object: 0,
                    field,
                    rep: ValueRep::Cell,
                },
                span,
            )?);
        }
        inside.push(1);
        let result = self.intrinsic(kind, unit, inside, &mut function, span)?;
        self.finish(code, &function.finish(result))?;
        block.emit(
            Operation::Closure {
                code,
                captures: arguments,
            },
            span,
        )
    }
}

/// Records the span of each `emit` at its pre-order instruction index after
/// ownership insertion, and that index in `emits`.
fn record_block_op_spans(
    code: CodeId,
    block: &Block,
    spans: &[MemorySpan],
    instr_idx: &mut usize,
    emits: &mut Vec<usize>,
    out: &mut BTreeMap<(CodeId, usize), MemorySpan>,
) {
    for instruction in &block.instructions {
        let current = *instr_idx;
        *instr_idx += 1;
        if let Instruction::Let { value, .. } = instruction
            && !matches!(value, Operation::DropReuse(_))
            && let Some(&span) = spans.get(emits.len())
        {
            out.insert((code, current), span);
            emits.push(current);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        record_block_op_spans(code, then_, spans, instr_idx, emits, out);
        record_block_op_spans(code, else_, spans, instr_idx, emits, out);
    }
}

/// The host's environment and arguments are allocated afresh by their
/// intrinsic in Flick's representation: a host result copy or shape
/// conversion has nothing left to do.
/// An intrinsic that builds its result, so its shape needs no adapter.
fn fresh_result(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::Host(HostPrimitive::Env | HostPrimitive::Vars | HostPrimitive::Args)
            | Intrinsic::Arena(_)
    )
}

/// An intrinsic that writes, and gives its own Unit rather than a literal.
fn writes(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::PrintLine
            | Intrinsic::RefSet
            | Intrinsic::Arena(ArenaIntrinsic::Write | ArenaIntrinsic::PoolRelease)
            | Intrinsic::Host(HostPrimitive::StderrLine | HostPrimitive::StdoutWrite)
    )
}

pub(super) fn foreign_intrinsic_adapter_valid(value: &Foreign, kind: Intrinsic) -> bool {
    let adapter = &value.adapter;
    let internal_owned = matches!(
        kind,
        Intrinsic::RefMake
            | Intrinsic::RefGet
            | Intrinsic::RefSet
            | Intrinsic::RefModify
            | Intrinsic::ArenaAlloc
            | Intrinsic::ArenaGet
            | Intrinsic::Arena(_)
            | Intrinsic::ScopeRun
    );
    let callback = match kind {
        Intrinsic::RefModify => Some(1),
        Intrinsic::ScopeRun => Some(0),
        _ => None,
    };
    let callbacks_valid = adapter.callbacks.iter().enumerate().all(|(index, arity)| {
        *arity
            == if callback == Some(index) {
                Some(1)
            } else {
                None
            }
    }) && (callback
        .is_none_or(|index| adapter.callbacks.get(index) == Some(&Some(1))));
    // These are internal language operations, not a host export of
    // mutable data. Ref contents stay immutable owned values; writes
    // replace slots, and reads retain before returning. Defensive host
    // copies are therefore discharged by the intrinsic's ownership
    // contract, not erased for arbitrary foreign functions.
    let copies_valid = if internal_owned {
        adapter
            .copies
            .callbacks
            .iter()
            .enumerate()
            .all(|(index, copy)| {
                copy.as_ref()
                    .is_none_or(|(arguments, result)| match (kind, index) {
                        // The quantified Scope callback's copy metadata has
                        // no data parameters: its sole argument is an opaque
                        // owner, supplied directly by this intrinsic. Unary
                        // calling convention is checked independently above.
                        (Intrinsic::ScopeRun, 0) => arguments.is_empty() && !result,
                        (Intrinsic::RefModify, 1) => arguments.len() == 1,
                        _ => false,
                    })
            })
    } else {
        (!adapter.copies.result || fresh_result(kind))
            && (kind == Intrinsic::Show || !adapter.copies.args.contains(&true))
            && !adapter
                .copies
                .callbacks
                .iter()
                .flatten()
                .any(|(args, result)| *result || args.contains(&true))
    };
    value.dicts == 0
        && value.stages.len() == kind.arity()
        && value.taken() == kind.arity()
        && value.catch.is_none()
        && adapter.words.is_empty()
        && adapter.optional.is_empty()
        // these operations take their arguments anyway
        && (internal_owned || adapter.owned.is_empty())
        && !adapter.result.nullable
        && callbacks_valid
        && copies_valid
        && (fresh_result(kind) || matches!(adapter.result_shape, Shape::Data))
        && !adapter.shapes.iter().enumerate().any(|(index, shape)| {
            if kind == Intrinsic::ScopeRun && index == 0 {
                !matches!(shape, Shape::Fun { args, result, runtime: true, .. }
                    if args == &[Shape::Data] && matches!(result.as_ref(), Shape::Data))
            } else {
                !matches!(shape, Shape::Data)
            }
        })
}
