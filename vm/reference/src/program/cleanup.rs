impl CleanupHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type Loop = LoopContinueState;
    type Code = CodeId;

    fn k_execution(&self) -> usize {
        self.execution
    }

    fn k_current_owner(&self) -> usize {
        self.current_owner
    }

    fn k_heap(&self) -> &Heap {
        self.heap
    }

    fn k_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn k_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn k_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn k_push_scratch(&mut self, val: Value) {
        self.scratch.push(val);
    }

    fn k_pop_scratch(&mut self) -> Option<Value> {
        self.scratch.pop()
    }

    fn k_take_pending(&mut self) -> Option<Value> {
        self.pending.take()
    }

    fn k_set_pending_val(&mut self, val: Value) {
        self.pending = Some(val);
    }

    fn k_materialize_val(&mut self, val: Value) -> Value {
        val
    }

    fn k_failure_ref(&self) -> Option<&CauseToken> {
        self.failure.as_ref()
    }

    fn k_take_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn k_set_failure_unelected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = false;
    }

    fn k_clear_failure_elected(&mut self) {
        self.failure_elected = false;
    }

    fn k_take_discard(&mut self) -> Option<Discard> {
        self.discard.take()
    }

    fn k_set_discard(&mut self, discard: Discard) {
        self.discard = Some(discard);
    }

    fn k_generators_mut(&mut self) -> &mut CleanupGeneratorMap<Vec<Frame>, CodeId, Local, Value> {
        &mut self.generators
    }

    fn k_extend_captured(target: &mut Vec<Frame>, more: Vec<Frame>) {
        target.extend(more);
    }

    fn k_drain_captured_roots(&mut self, frames: Vec<Frame>, roots: &mut Vec<Value>) {
        for gen_frame in frames {
            self.drain_frame_roots(gen_frame, roots);
        }
    }

    fn k_frames_is_empty(frames: &Vec<Frame>) -> bool {
        frames.is_empty()
    }

    fn k_release_operands(&mut self) -> Result<(), Error> {
        self.release_operands()
    }

    fn k_restore_heap_limit(&mut self) {
        self.restore_heap_limit();
    }

    fn k_cleanup_machine(&mut self) -> Result<(), Error> {
        self.cleanup()
    }
}

impl Machine<'_, '_> {
    fn owner_handle(&self, index: usize) -> OwnerHandle {
        kernel_evidence::owner_handle(self.heap, self.execution, index)
    }

    fn owner_index(&self, value: &Value) -> Result<usize, Error> {
        kernel_evidence::owner_index(self.heap, self.execution, self.owners.len(), value)
    }

    /// Detach every arena slot and unrun finalizer before dropping owners.
    fn close_owner(&mut self, owner: usize) -> Result<(), Error> {
        scopes::close_owner_sync(self.heap, &mut self.owners, owner)
    }

    /// Only owned runtime roots are drained. The heap's occupied slots are
    /// never scanned to choose objects for disposal.
    fn cleanup(&mut self) -> Result<(), Error> {
        let mut roots = mem::take(&mut self.scratch);
        roots.extend(self.pending.take());
        if let Some(cause) = self.failure.take() {
            roots.push(cause.into_value());
        }
        roots.extend(self.pending_handler.take());
        roots.extend(self.top.take());
        roots.extend(self.arguments.drain(..));
        let active_frames = mem::take(&mut self.frames);
        for frame in active_frames {
            self.drain_frame_roots(frame, &mut roots);
        }
        self.cleanup_handlers(&mut roots);
        let mut gens = mem::take(&mut self.generators);
        kernel_cleanup::drain_generators(&mut gens, &mut roots, |frames, out| {
            for frame in frames {
                self.drain_frame_roots(frame, out);
            }
        });
        self.cleanup_recoveries(&mut roots);
        self.cleanup_async_roots(&mut roots);
        self.cleanup_foreign_roots(&mut roots);
        for provider in mem::take(&mut self.providers).into_values() {
            roots.push(provider.layer);
            if let MemoRestore::Restore(Some(prev_memo)) = provider.restore_memo {
                roots.push(prev_memo);
            }
        }
        roots.extend(mem::take(&mut self.globals).into_values().flatten());
        // Scope arenas and any unrun finalizers close even on fuel exhaustion.
        let mut failure = None;
        for owner in (0..self.owners.len()).rev() {
            if let Err(error) = self.close_owner(owner) {
                failure.get_or_insert(error);
            }
        }
        kernel_lazy::detach_root_cells_and_lazies::<Self>(
            self.heap,
            &mut self.cells,
            &mut self.lazies,
            &mut roots,
            &mut failure,
        );
        self.host_services.take_http_handlers(&mut roots);
        let released = self.heap.drop_values(roots);
        while self
            .heap
            .pop_dropped_continuation(self.execution)
            .is_some()
        {}
        let bridge_res = self.finish_foreign_bridge();
        failure.map_or(released.and(bridge_res), Err)
    }
}
