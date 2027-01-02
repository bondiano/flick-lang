impl ContinuationHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type End = Destination;
    type OpKey = RefOpKey;
    type Scalar = ();
    type Memo = ();

    fn c_execution(&self) -> usize {
        self.execution
    }

    fn c_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn c_current_owner(&self) -> usize {
        self.current_owner
    }

    fn c_set_current_owner(&mut self, owner: usize) {
        self.current_owner = owner;
    }

    fn c_set_current_evidence(&mut self, ev: Option<OwnerEvidence>) {
        self.current_evidence = ev;
    }

    fn c_restore_evidence(&mut self) {
        self.restore_evidence();
    }

    fn c_frames_len(&self) -> usize {
        self.frames.len()
    }

    fn c_frames_count(frames: &Vec<Frame>) -> usize {
        frames.len()
    }

    fn c_restore_frames(&mut self, frames: Vec<Frame>) {
        self.frames.extend(frames);
    }

    fn c_drain_captured_roots(&mut self, frames: Vec<Frame>, roots: &mut Vec<Value>) {
        for frame in frames {
            self.drain_frame_roots(frame, roots);
        }
    }

    fn c_drain_end_roots(&mut self, dest: Destination, roots: &mut Vec<Value>) {
        self.drain_destination_roots(dest, roots);
    }

    fn c_set_last_defect_span(&mut self, _span: Option<MemorySpan>) {}

    fn c_handler_epoch(&self) -> u64 {
        0
    }

    fn c_set_handler_epoch(&mut self, _epoch: u64) {}

    fn c_bump_handler_epoch(&mut self) {}

    fn c_transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        self.transfer_fuel(frames)
    }

    fn c_check_stack_depth(&self, extra_frames: usize) -> Result<(), Error> {
        self.check_stack_depth(extra_frames)
    }

    fn c_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn c_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn c_take_pending(&mut self) -> Option<Value> {
        self.pending.take()
    }

    fn c_set_pending(&mut self, val: Option<Value>) {
        self.pending = val;
    }

    fn c_take_pending_handler(&mut self) -> Option<Value> {
        self.pending_handler.take()
    }

    fn c_set_pending_handler(&mut self, val: Option<Value>) {
        self.pending_handler = val;
    }

    fn c_take_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn c_set_failure(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
    }

    fn c_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn c_set_inherited_from(&mut self, from: InheritedFrom) {
        self.inherited_from = from;
    }

    fn c_take_failure_clear_elected(&mut self) -> Option<CauseToken> {
        let cause = self.failure.take();
        self.failure_elected = false;
        cause
    }

    fn c_activations_mut(&mut self) -> &mut flick_vm_core::IdMap<Activation> {
        &mut self.activations
    }

    fn c_segments_mut(&mut self) -> &mut flick_vm_core::IdMap<Segment> {
        &mut self.segments
    }

    fn c_continuations_mut(&mut self) -> &mut flick_vm_core::IdMap<CapturedSlot> {
        &mut self.continuations
    }

    fn c_invocations_mut(&mut self) -> &mut flick_vm_core::IdMap<Invocation> {
        &mut self.invocations
    }

    fn c_apply_invocation_step(
        &mut self,
        callee: Value,
        arg: Value,
        id: usize,
    ) -> Result<(), Error> {
        self.scratch.extend([callee, arg]);
        self.apply(Destination::Invocation(id))
    }

    fn c_apply_discontinue(
        &mut self,
        callee: Value,
        arg: Value,
        cont_id: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([callee, arg]);
        self.apply(Destination::Discontinue { cont_id, binding })
    }

    fn c_apply_handler_return(
        &mut self,
        ret: Value,
        value: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([ret, value]);
        self.apply(Destination::Bind(binding))
    }

    fn c_record_tail_unit_memo(&mut self, _slot: Option<(usize, usize)>, _value: &Value) {}

    fn c_should_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn c_begin_recovery(&mut self, binding: Local) -> Result<(), Error> {
        self.begin_recovery(binding)
    }

    fn c_end_is_store(dest: &Destination) -> Option<Local> {
        let Destination::Bind(binding) = dest else {
            return None;
        };
        Some(*binding)
    }

    fn c_pop_tail_resume_binding(&mut self, cont_id: usize, binding: Local) -> Option<Local> {
        let top = self.frames.last()?;
        if top.block.resolve(self.program).is_ok_and(|blk| {
            top.at == blk.instructions.len()
                && matches!(blk.exit, Exit::Return(ret) if ret == binding)
        }) && top.locals.is_empty()
            && top.vars.is_empty()
            && top.iterators.is_empty()
            && top.recovery_id.is_none()
            && (matches!(top.destination, Destination::Bind(_))
                || matches!(top.destination, Destination::Discontinue { cont_id: c, .. } if c == cont_id))
        {
            let popped = self.frames.pop().expect("tail-resume frame");
            match popped.destination {
                Destination::Bind(outer) | Destination::Discontinue { binding: outer, .. } => {
                    Some(outer)
                }
                _ => unreachable!("matched tail-resume destination"),
            }
        } else {
            None
        }
    }

    fn c_retarget_handle_binding(captured: &mut CapturedContinuation, target_binding: Local) {
        if let Some(bottom) = captured.frames.first_mut()
            && let Destination::Handle {
                binding: handle_binding,
                ..
            } = &mut bottom.destination
        {
            *handle_binding = target_binding;
        }
    }

    fn c_set_discontinue_discard(&mut self, frames: Vec<Frame>, binding: Local, value: Value) {
        self.discard = Some(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::DeliverValue { binding, value },
            aborted: true,
        });
    }

    fn c_set_resume_failure_discard(&mut self, frames: Vec<Frame>, cause: Option<CauseToken>) {
        self.discard = Some(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::ResumeRunning {
                saved_failure: cause,
                propagate_exit: true,
            },
            aborted: true,
        });
    }

    fn c_take_discard_roots(&mut self, roots: &mut Vec<Value>) {
        if let Some(discard) = self.discard.take() {
            self.drain_discard_roots(discard, roots);
        }
    }
}
