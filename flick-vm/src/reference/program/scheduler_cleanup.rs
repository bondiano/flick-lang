// Fiber context root draining and cooperative async state cleanup for `reference`.

impl Machine<'_, '_> {
    fn drain_fiber_ctx_roots(&mut self, mut ctx: FiberContext, roots: &mut Vec<Value>) {
        roots.extend(ctx.scratch);
        roots.extend(ctx.pending);
        if let Some(c) = ctx.failure {
            roots.push(c.into_value());
        }
        roots.extend(ctx.pending_handler);
        roots.extend(ctx.top);
        roots.extend(ctx.arguments);
        roots.extend(ctx.inherited_services);
        roots.extend(ctx.inherited_tail_ops.into_iter().map(|o| o.function));
        roots.extend(ctx.fiber_refs.into_values());
        if let Some(res) = ctx.pending_provide_result.take() {
            match res {
                PendingProvideResult::Ready(_, v) => roots.push(v),
                PendingProvideResult::Failed(_, c) => roots.push(c.into_value()),
            }
        }
        if let Some((l, _, _)) = ctx.pending_layer_build.take() {
            roots.push(l);
        }
        for frame in ctx.frames {
            self.drain_frame_roots(frame, roots);
        }
        if let Some(d) = ctx.discard.take() {
            self.drain_discard_roots(d, roots);
        }
    }

    fn cleanup_async_roots(&mut self, roots: &mut Vec<Value>) {
        roots.extend(mem::take(&mut self.inherited_services));
        roots.extend(
            mem::take(&mut self.inherited_tail_ops)
                .into_iter()
                .map(|o| o.function),
        );
        self.lazy_waiters.clear();
        roots.extend(mem::take(&mut self.fiber_refs).into_values());
        for c in mem::take(&mut self.root_defects) {
            roots.push(c.into_value());
        }
        if let Some(res) = self.pending_provide_result.take() {
            match res {
                PendingProvideResult::Ready(_, v) => roots.push(v),
                PendingProvideResult::Failed(_, c) => roots.push(c.into_value()),
            }
        }
        if let Some((l, _, _)) = self.pending_layer_build.take() {
            roots.push(l);
        }
        for state in mem::take(&mut self.closing_scopes).into_values() {
            self.drain_closing_scope_roots(*state, roots);
        }
        for pp in mem::take(&mut self.pending_provides).into_values() {
            roots.push(pp.body_thunk);
            roots.extend(pp.prev_memo);
        }
        for ctx in mem::take(&mut self.parked_fibers).into_values() {
            self.drain_fiber_ctx_roots(ctx, roots);
        }
        for rec in mem::take(&mut self.fiber_table).into_values() {
            match rec.outcome {
                FiberOutcome::Running => {}
                FiberOutcome::Success(v) => roots.push(v),
                FiberOutcome::Failure(c) => roots.push(c.into_value()),
            }
            if let Some(sup) = rec.supervisor {
                roots.push(sup.callback);
                roots.extend(sup.services);
            }
        }
        self.cleanup_coords_and_groups(roots);
        self.cleanup_memo_maps(roots);
        #[cfg(not(target_arch = "wasm32"))]
        for task in mem::take(&mut self.embed_pending_tasks).into_values() {
            roots.extend(task.catch_fn);
        }
        self.run_queue.clear();
        self.timers.clear();
        self.test_clock_waiter = None;
        self.isaac_rngs.clear();
        self.pending_resume_close = None;
    }
}
