impl Machine<'_, '_> {
    #[expect(clippy::too_many_lines, reason = "exhaustive memory-IR Operation dispatch")]
    fn operation(&mut self, binding: Local, operation: &Operation) -> Result<(), Error> {
        self.admit_operands(operation)?;
        if self.dictionary_operation(binding, operation)?
            || self.evidence_operation(binding, operation)?
            || self.handler_operation(binding, operation)?
            || self.control_operation(binding, operation)?
        {
            return Ok(());
        }
        match operation {
            Operation::RecoveryResult { selected } => self.recovery_result(binding, *selected)?,
            Operation::Handle { .. }
            | Operation::Perform { .. }
            | Operation::ServiceTag(_)
            | Operation::VarMake(_)
            | Operation::VarGet(_)
            | Operation::VarSet { .. }
            | Operation::Loop { .. }
            | Operation::LoopExit { .. }
            | Operation::FunctionBoundary { .. }
            | Operation::UnwrapOption(_)
            | Operation::GenerateStrict { .. }
            | Operation::GenerateLazy { .. }
            | Operation::Yield(_)
            | Operation::SeqOpen(_)
            | Operation::SeqNext(_)
            | Operation::Label(_)
            | Operation::Dictionary { .. }
            | Operation::Method { .. }
            | Operation::Structure { .. }
            | Operation::ReadOwnerEvidence
            | Operation::WithOwnerEvidence { .. } => {
                unreachable!("specialized operations dispatched above")
            }
            Operation::Global(name) => self.global(name, Some(binding))?,
            Operation::Call { code, args } => self.direct_call(binding, *code, args)?,
            Operation::Within { owner, code, args } => {
                self.within(binding, *owner, *code, args)?;
            }
            Operation::Apply { function, argument } => {
                self.stage([*function, *argument])?;
                self.apply(Destination::Bind(binding))?;
            }
            Operation::Await(task) => {
                self.stage([*task])?;
                self.scratch.push(Value::Unit);
                self.await_task(Destination::Bind(binding))?;
            }
            Operation::Project { object, field, .. } => {
                self.project_value(binding, *object, *field)?;
            }
            Operation::Match {
                object, pattern, ..
            } => {
                self.match_value(binding, *object, pattern)?;
            }
            Operation::Update { object, fields } => {
                self.stage(iter::once(*object).chain(fields.iter().map(|(_, local)| *local)))?;
                let value = patterns::update(self.heap, &mut self.scratch, fields, &mut self.fuel)?;
                self.primitive_result(binding, value)?;
            }
            Operation::Field { object, field } | Operation::FieldSlot { object, field, .. } => {
                self.field_operation(binding, *object, field)?;
            }
            #[cfg(feature = "vm-plugins")]
            Operation::ForeignCall { spec, args } if plugin_of(spec.from.as_deref()).is_some() => {
                self.plugin_call(binding, spec, args)?;
            }
            #[cfg(not(target_arch = "wasm32"))]
            Operation::ForeignCall { spec, args } if spec.has_native_abi() => {
                self.native_c_call(binding, spec, args)?;
            }
            #[cfg(not(target_arch = "wasm32"))]
            Operation::ForeignCall { spec, args }
                if is_embed_host_module(spec.from.as_deref()) =>
            {
                self.embed_host_call(binding, spec, args)?;
            }
            Operation::ForeignCall { spec, args } => {
                self.foreign_call(binding, spec, args)?;
            }
            Operation::Literal(literal) => {
                let value = self.heap.literal(literal)?;
                self.store(binding, value)?;
            }
            Operation::Closure { code, captures } | Operation::Task { code, captures } => {
                self.capture(
                    binding,
                    *code,
                    captures,
                    matches!(operation, Operation::Task { .. }),
                )?;
            }
            Operation::Record { fields, .. } => self.record(binding, fields)?,
            Operation::Construct { .. }
            | Operation::ConstructWithDicts { .. }
            | Operation::BoxAggregate { .. }
            | Operation::UnboxBorrow { .. }
            | Operation::UnboxConsume { .. }
            | Operation::DropReuse(_)
            | Operation::Reuse { .. }
            | Operation::ReuseWithDicts { .. }
            | Operation::ReuseRecord { .. } => self.data_operation(binding, operation)?,
            Operation::Binary { .. }
            | Operation::Not(_)
            | Operation::Neg { .. }
            | Operation::Intrinsic { .. } => self.primitive_operation(binding, operation)?,
        }
        Ok(())
    }

    fn data_operation(&mut self, binding: Local, operation: &Operation) -> Result<(), Error> {
        match operation {
            Operation::Construct {
                tag,
                fields,
                rep,
                layout,
            } => self.construct(binding, tag, fields, &[], *rep, layout.clone()),
            Operation::ConstructWithDicts {
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => self.construct(binding, tag, fields, dicts, *rep, layout.clone()),
            Operation::BoxAggregate { value, layout } => {
                self.box_aggregate(binding, *value, layout.clone())
            }
            Operation::UnboxBorrow { object } => self.unbox_borrow(binding, *object),
            Operation::UnboxConsume { object } => self.unbox_consume(binding, *object),
            Operation::DropReuse(object) => self.drop_reuse(binding, *object),
            Operation::Reuse {
                object,
                tag,
                fields,
                rep: _,
                layout,
            } => self.reuse(binding, *object, tag, fields, &[], layout.clone()),
            Operation::ReuseWithDicts {
                object,
                tag,
                fields,
                dicts,
                rep: _,
                layout,
            } => self.reuse(binding, *object, tag, fields, dicts, layout.clone()),
            Operation::ReuseRecord { object, fields } => self.reuse_record(binding, *object, fields),
            _ => unreachable!("non-data operation"),
        }
    }

    fn field_operation(&mut self, binding: Local, object: Local, field: &str) -> Result<(), Error> {
        let receiver = peek(&self.frames.last().expect("caller").locals, object)?;
        if let Value::Object(tok) = receiver
            && let Data::ForeignHandle { execution, host_id } = self.heap.object(tok.id())?.data
        {
            return self.foreign_get_field(binding, execution, host_id, field);
        }
        let value = self.heap.project_named(receiver, field)?;
        self.store(binding, value)
    }

    fn primitive_operation(&mut self, binding: Local, operation: &Operation) -> Result<(), Error> {
        match operation {
            Operation::Binary { op, left, right } => {
                self.stage([*left, *right])?;
                if *op == BinOp::ListConcat {
                    let right_val = self.scratch.pop().expect("staged right concat operand");
                    let left_val = self.scratch.pop().expect("staged left concat operand");
                    let result = stdlib::eval_list_concat_owned(
                        self.heap,
                        left_val,
                        right_val,
                        &mut FuelCounter(&mut self.fuel),
                    )?;
                    self.store(binding, result)?;
                    return Ok(());
                }
                let result = if self.foreign.bridge_opened
                    && matches!(
                        op,
                        BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame
                    )
                    && let Some(eq) = self.try_foreign_handles_equal()?
                {
                    Value::Bool(eq == matches!(op, BinOp::Eq | BinOp::Same))
                } else {
                    stdlib::eval_binary_slice(
                        self.heap,
                        *op,
                        &self.scratch,
                        &mut FuelCounter(&mut self.fuel),
                    )?
                };
                self.primitive_result(binding, result)?;
            }
            Operation::Not(local) => {
                self.stage([*local])?;
                let result = stdlib::eval_not(&self.scratch[0])?;
                self.primitive_result(binding, result)?;
            }
            Operation::Neg { num, value } => {
                self.stage([*value])?;
                let result = stdlib::eval_neg(
                    self.heap,
                    *num,
                    &self.scratch[0],
                    &mut FuelCounter(&mut self.fuel),
                )?;
                self.primitive_result(binding, result)?;
            }
            Operation::Intrinsic { kind, args } => {
                self.stage(args.iter().copied())?;
                self.intrinsic(*kind, binding)?;
            }
            _ => unreachable!("non-primitive operation"),
        }
        Ok(())
    }

    fn admit_operands(&self, operation: &Operation) -> Result<(), Error> {
        let locals = &self.frames.last().expect("operand caller").locals;
        match operation {
            Operation::Reuse {
                object,
                fields,
                rep,
                ..
            } => {
                if !rep.is_cell() {
                    return Err(Error::AggregateReuseCandidate);
                }
                self.heap.admit_reuse_candidate(peek(locals, *object)?)?;
                for local in fields {
                    self.heap.admit_ordinary(peek(locals, *local)?)?;
                }
            }
            Operation::ReuseWithDicts {
                object,
                fields,
                dicts,
                rep,
                ..
            } => {
                if !rep.is_cell() {
                    return Err(Error::AggregateReuseCandidate);
                }
                self.heap.admit_reuse_candidate(peek(locals, *object)?)?;
                for local in fields.iter().chain(dicts) {
                    self.heap.admit_ordinary(peek(locals, *local)?)?;
                }
            }
            Operation::ReuseRecord { object, fields } => {
                self.heap.admit_reuse_candidate(peek(locals, *object)?)?;
                for (_, local) in fields {
                    self.heap.admit_ordinary(peek(locals, *local)?)?;
                }
            }
            _ => {
                for local in operation.consumed().into_iter().chain(operation.borrowed()) {
                    self.heap.admit_ordinary(peek(locals, local)?)?;
                }
            }
        }
        Ok(())
    }

    fn direct_call(&mut self, binding: Local, code: CodeId, args: &[Local]) -> Result<(), Error> {
        if (self.program.no_alloc.iter()).any(|demand| demand.code == code) {
            return Err(Error::UnsupportedOperation(
                "`@no_alloc` functions, which only the Engine runs without allocating",
            ));
        }
        self.stage(args.iter().copied())?;
        let destination = self
            .frames
            .last()
            .and_then(|frame| frame.recovery_id)
            .map_or(Destination::Bind(binding), |id| {
                Destination::RecoveryHelper { id, binding }
            });
        self.call(code, destination)
    }

    fn project_value(&mut self, binding: Local, object: Local, field: usize) -> Result<(), Error> {
        let receiver = peek(
            &self.frames.last().expect("projection caller").locals,
            object,
        )?;
        let value = self.heap.project(receiver, field)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn match_value(&mut self, binding: Local, object: Local, pattern: &Pat) -> Result<(), Error> {
        let receiver = peek(&self.frames.last().expect("pattern caller").locals, object)?;
        let value = patterns::execute(
            self.heap,
            receiver,
            pattern,
            &mut self.fuel,
            &mut self.scratch,
        )?;
        self.store(binding, value)?;
        Ok(())
    }

    fn construct(
        &mut self,
        binding: Local,
        tag: &str,
        fields: &[Local],
        dicts: &[Local],
        rep: ValueRep,
        layout: Option<CellLayout>,
    ) -> Result<(), Error> {
        self.stage(fields.iter().chain(dicts).copied())?;
        let mut fields_owned = mem::take(&mut self.scratch);
        let dicts_owned = fields_owned.split_off(fields.len());
        let value = self
            .heap
            .construct_with_rep_and_layout(tag, fields_owned, dicts_owned, rep, layout)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn box_aggregate(
        &mut self,
        binding: Local,
        value: Local,
        layout: Option<CellLayout>,
    ) -> Result<(), Error> {
        self.stage([value])?;
        let aggregate = self.scratch.remove(0);
        let boxed = self.heap.box_aggregate(aggregate, layout)?;
        self.store(binding, boxed)?;
        Ok(())
    }

    fn unbox_borrow(&mut self, binding: Local, object: Local) -> Result<(), Error> {
        let receiver = peek(&self.frames.last().expect("unbox caller").locals, object)?;
        let value = self.heap.unbox_borrow(receiver)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn unbox_consume(&mut self, binding: Local, object: Local) -> Result<(), Error> {
        self.stage([object])?;
        let boxed = self.scratch.remove(0);
        let value = self.heap.unbox_consume(boxed)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn drop_reuse(&mut self, binding: Local, object: Local) -> Result<(), Error> {
        self.stage([object])?;
        let candidate = self.scratch.remove(0);
        let token = self.heap.drop_reuse(candidate)?;
        self.store_raw(binding, token);
        Ok(())
    }

    fn reuse(
        &mut self,
        binding: Local,
        object: Local,
        tag: &str,
        fields: &[Local],
        dicts: &[Local],
        layout: Option<CellLayout>,
    ) -> Result<(), Error> {
        self.stage(iter::once(object).chain(fields.iter().chain(dicts).copied()))?;
        let candidate = self.scratch.remove(0);
        let mut fields_owned = mem::take(&mut self.scratch);
        let dicts_owned = fields_owned.split_off(fields.len());
        let value = self
            .heap
            .reuse_with_dicts_and_layout(candidate, tag, fields_owned, dicts_owned, layout)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn reuse_record(
        &mut self,
        binding: Local,
        object: Local,
        fields: &[(String, Local)],
    ) -> Result<(), Error> {
        self.stage(iter::once(object).chain(fields.iter().map(|(_, local)| *local)))?;
        let candidate = self.scratch.remove(0);
        let fields_owned = fields
            .iter()
            .map(|(name, _)| name.clone())
            .zip(mem::take(&mut self.scratch))
            .collect();
        let value = self.heap.reuse_record(candidate, fields_owned)?;
        self.store(binding, value)?;
        Ok(())
    }

    fn record(&mut self, binding: Local, fields: &[(String, Local)]) -> Result<(), Error> {
        let mut labels = BTreeSet::new();
        for (name, _) in fields {
            if !labels.insert(name) {
                return Err(Error::DuplicateField(name.clone()));
            }
        }
        self.stage(fields.iter().map(|(_, local)| *local))?;
        let fields = fields
            .iter()
            .map(|(name, _)| name.clone())
            .zip(mem::take(&mut self.scratch))
            .collect();
        let value = self.heap.allocate_record(fields);
        self.store(binding, value)?;
        Ok(())
    }

    fn restore_evidence(&mut self) {
        self.current_evidence = self.frames.last().and_then(|frame| frame.evidence);
    }
}
