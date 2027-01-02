// Cooperative single-threaded fiber contexts, spawn, park/yield, interrupt, and wake.

impl Machine<'_, '_> {
    fn swap_fiber_context(&mut self, ctx: &mut FiberContext) {
        mem::swap(&mut self.current_owner, &mut ctx.current_owner);
        mem::swap(&mut self.current_evidence, &mut ctx.current_evidence);
        mem::swap(&mut self.frames, &mut ctx.frames);
        mem::swap(&mut self.discard, &mut ctx.discard);
        mem::swap(&mut self.ready, &mut ctx.ready);
        mem::swap(&mut self.scratch, &mut ctx.scratch);
        mem::swap(&mut self.pending, &mut ctx.pending);
        mem::swap(&mut self.failure, &mut ctx.failure);
        mem::swap(&mut self.failure_elected, &mut ctx.failure_elected);
        mem::swap(&mut self.pending_handler, &mut ctx.pending_handler);
        mem::swap(&mut self.top, &mut ctx.top);
        mem::swap(&mut self.arguments, &mut ctx.arguments);
        mem::swap(&mut self.inherited_services, &mut ctx.inherited_services);
        mem::swap(&mut self.inherited_tail_ops, &mut ctx.inherited_tail_ops);
        mem::swap(&mut self.inherited_from, &mut ctx.inherited_from);
        mem::swap(&mut self.fiber_refs, &mut ctx.fiber_refs);
        mem::swap(&mut self.mask_depth, &mut ctx.mask_depth);
        mem::swap(&mut self.interrupt_requested, &mut ctx.interrupt_requested);
        mem::swap(&mut self.seeded_random, &mut ctx.seeded_random);
        mem::swap(
            &mut self.pending_resume_close,
            &mut ctx.pending_resume_close,
        );
        mem::swap(
            &mut self.pending_provide_result,
            &mut ctx.pending_provide_result,
        );
        mem::swap(&mut self.pending_layer_build, &mut ctx.pending_layer_build);
    }

    fn switch_to_fiber(&mut self, next_id: usize) {
        if next_id == self.active_fiber {
            self.quantum = FIBER_QUANTUM;
            return;
        }
        let mut next_ctx = self
            .parked_fibers
            .remove(&next_id)
            .expect("scheduled fiber context exists");
        let prev_id = self.active_fiber;
        self.swap_fiber_context(&mut next_ctx);
        self.parked_fibers.insert(prev_id, next_ctx);
        self.active_fiber = next_id;
        self.quantum = FIBER_QUANTUM;
    }

    fn snapshot_active_services(&mut self) -> Result<Vec<Value>, Error> {
        let mut reps = Vec::new();
        for frame in self.frames.iter().rev() {
            Self::collect_dest_services(&frame.destination, &self.providers, &mut reps);
        }
        let inherited = self.inherited_services.iter();
        for s in inherited.skip(self.inherited_from.services) {
            reps.push(s.representation());
        }
        fibers::duplicate_service_reps(self.heap, reps)
    }

    fn collect_dest_services(
        dest: &Destination,
        providers: &flick_vm_core::IdMap<Provider>,
        reps: &mut Vec<Value>,
    ) {
        match dest {
            Destination::LayerRun { provider, .. } => {
                if let Some(p) = providers.get(provider) {
                    reps.push(p.layer.representation());
                }
            }
            Destination::ProvideContext { context, .. } => {
                reps.push(context.representation());
            }
            Destination::WithServices { services, next } => {
                for s in services {
                    reps.push(s.representation());
                }
                Self::collect_dest_services(next, providers, reps);
            }
            Destination::RestoreMask { next, .. } | Destination::CachedComplete { next, .. } => {
                Self::collect_dest_services(next, providers, reps);
            }
            _ => {}
        }
    }

    fn snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<Value>, Error> {
        fibers::snapshot_fiber_refs(self.heap, &self.fiber_refs)
    }

    fn alloc_fiber_id(&mut self) -> usize {
        fibers::alloc_fiber_id(&mut self.next_fiber)
    }

    /// The operations of the handlers around the call, the nearest first, each with its
    /// place among them and the services of the child: those of
    /// [`Self::snapshot_active_services`], after the ones a host put before them.
    fn snapshot_active_tail_ops(&mut self, services_of_child: usize) -> Result<Vec<InstalledOperation>, Error> {
        let copy = |op: &InstalledOperation, place| InstalledOperation {
            key: op.key.clone(),
            class: OpClass::Tail,
            dicts: op.dicts,
            arity: op.arity,
            record: op.record,
            function: op.function.representation(),
            scalar_arm: None,
            unit_memo: None,
            place: Some(place),
        };
        let mut ops: Vec<InstalledOperation> = Vec::new();
        let mut services = Vec::new();
        for frame in self.frames.iter().rev() {
            if let Destination::Handle { activation, .. } = frame.destination
                && let Some(handler) = self.activations.get(&activation)
            {
                let tail = || (handler.operations.iter()).filter(|op| op.class == OpClass::Tail);
                let place = HandlerPlace {
                    activation,
                    owner: handler.owner,
                    around: InheritedFrom {
                        services: services.len(),
                        operations: ops.len() + tail().count(),
                    },
                };
                ops.extend(tail().map(|op| copy(op, place)));
            }
            Self::collect_dest_services(&frame.destination, &self.providers, &mut services);
        }
        let nearer = InheritedFrom {
            services: services.len(),
            operations: ops.len(),
        };
        let inherited = self.inherited_tail_ops.iter();
        for op in inherited.skip(self.inherited_from.operations) {
            let place = op.place.expect("place of an inherited operation");
            ops.push(copy(op, place.in_child(self.inherited_from, nearer)));
        }
        let farther = (self.inherited_services.len()).saturating_sub(self.inherited_from.services);
        let added = services_of_child.saturating_sub(nearer.services + farther);
        for place in ops.iter_mut().filter_map(|op| op.place.as_mut()) {
            place.around.services += added;
        }
        for at in 0..ops.len() {
            match self.heap.dup(&ops[at].function) {
                Ok(function) => ops[at].function = function,
                Err(err) => {
                    ops.truncate(at);
                    self.heap
                        .drop_values(ops.into_iter().map(|o| o.function).collect())?;
                    return Err(err);
                }
            }
        }
        Ok(ops)
    }

    fn spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Value,
        services: Vec<Value>,
        fiber_refs: flick_vm_core::StringMap<Value>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        let tail_ops = match self.snapshot_active_tail_ops(services.len()) {
            Ok(ops) => ops,
            Err(err) => {
                self.heap.drop_value(task)?;
                self.heap.drop_values(services)?;
                self.heap.drop_values(fiber_refs.into_values().collect())?;
                return Err(err);
            }
        };
        let track_metric = fibers::runtime_metrics_enabled(self.heap, &services);
        let child_id = self.alloc_fiber_id();
        let mut ctx = FiberContext::empty(owner, evidence);
        ctx.inherited_services = services;
        ctx.inherited_tail_ops = tail_ops;
        ctx.fiber_refs = fiber_refs;
        ctx.mask_depth = mask_depth;
        ctx.seeded_random = self.seeded_random;
        let caller = self.active_fiber;
        self.parked_fibers.insert(child_id, ctx);
        self.fiber_table.insert(child_id, FiberRecord::root());
        self.switch_to_fiber(child_id);
        self.scratch.push(task);
        self.scratch.push(Value::Unit);
        let res = self.await_task_fresh(Destination::Top);
        self.switch_to_fiber(caller);
        if let Err(err) = res {
            self.drop_failed_spawn(child_id)?;
            return Err(err);
        }
        if track_metric {
            self.runtime_fibers_started = self.runtime_fibers_started.saturating_add(1);
        }
        self.run_queue.push_back(child_id);
        Ok(child_id)
    }

    fn spawn_applied_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        func: Value,
        arg: Value,
        services: Vec<Value>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        let child_id = self.alloc_fiber_id();
        let mut ctx = FiberContext::empty(owner, evidence);
        ctx.inherited_services = services;
        ctx.mask_depth = mask_depth;
        let caller = self.active_fiber;
        self.parked_fibers.insert(child_id, ctx);
        self.fiber_table.insert(child_id, FiberRecord::root());
        self.switch_to_fiber(child_id);
        self.scratch.extend([func, arg]);
        let res = self.apply_fresh(Destination::Top);
        self.switch_to_fiber(caller);
        if let Err(err) = res {
            self.drop_failed_spawn(child_id)?;
            return Err(err);
        }
        self.run_queue.push_back(child_id);
        Ok(child_id)
    }

    fn drop_failed_spawn(&mut self, child_id: usize) -> Result<(), Error> {
        let mut roots = Vec::new();
        if let Some(ctx) = self.parked_fibers.remove(&child_id) {
            self.drain_fiber_ctx_roots(ctx, &mut roots);
        }
        self.fiber_table.remove(&child_id);
        self.heap.drop_values(roots)
    }
}
