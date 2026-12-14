//! One executing selector owns the whole cause; result markers never become values.
use std::collections::BTreeMap;

use flick_vm_kernel::recovery::{
    self as kernel_recovery, RecoveryHost, RecoverySelectorInputs, cleanup_recoveries,
};

use super::{
    CauseToken, Data, Destination, Error, Heap, Local, Machine, ObjectId, OwnerEvidence,
    RecoveryState, Value,
};

impl RecoveryHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn r_execution(&self) -> usize {
        self.execution
    }

    fn r_heap(&self) -> &Heap {
        self.heap
    }

    fn r_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn r_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn r_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn r_current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn r_current_evidence_mut(&mut self) -> &mut Option<OwnerEvidence> {
        &mut self.current_evidence
    }

    fn r_recoveries(&self) -> &BTreeMap<usize, RecoveryState> {
        &self.recoveries
    }

    fn r_recoveries_mut(&mut self) -> &mut BTreeMap<usize, RecoveryState> {
        &mut self.recoveries
    }

    fn r_recovery_selector_inputs(
        &mut self,
    ) -> RecoverySelectorInputs<'_, Heap, Value, CauseToken, Local> {
        RecoverySelectorInputs {
            heap: self.heap,
            fuel: &mut self.fuel,
            failure: &mut self.failure,
            failure_elected: &mut self.failure_elected,
            recoveries: &mut self.recoveries,
            next_recovery: &mut self.next_recovery,
            pending_handler: &mut self.pending_handler,
            current_owner: self.current_owner,
            current_evidence: self.current_evidence,
        }
    }

    fn r_executing_recovery_id(&self) -> Option<usize> {
        self.frames.last().and_then(|frame| frame.recovery_id)
    }

    fn r_checked_closure_rep(&self, rep: &Value) -> Result<(), Error> {
        self.check_selected(rep)
    }

    fn r_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn r_store_validated_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store_raw(binding, val);
        Ok(())
    }

    fn r_take_pending(&mut self) -> Option<Value> {
        self.pending.take()
    }

    fn r_pending_marker_rep(&self) -> Result<Value, Error> {
        Ok(self
            .pending
            .as_ref()
            .expect("rooted selector result")
            .representation())
    }

    fn r_take_opt_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn r_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken> {
        self.failure.replace(cause)
    }

    fn r_set_failure_elected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = true;
    }

    fn r_is_failure_elected(&self) -> bool {
        self.failure_elected
    }

    fn r_failure_ref(&self) -> Option<&CauseToken> {
        self.failure.as_ref()
    }

    fn r_has_sandbox_abort(&self) -> bool {
        self.sandbox.abort.is_some()
    }

    fn r_interrupt_requested(&self) -> Option<u64> {
        self.interrupt_requested
    }

    fn r_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn r_apply_recovery_selection(
        &mut self,
        selector: Value,
        argument: Value,
        id: usize,
    ) -> Result<(), Error> {
        self.scratch.push(selector);
        self.scratch.push(argument);
        self.apply(Destination::RecoverySelection { id })
    }

    fn r_apply_recovery_body(
        &mut self,
        body: Value,
        binding: Local,
        owner: usize,
        evidence: Option<OwnerEvidence>,
    ) -> Result<(), Error> {
        self.scratch.extend([body, Value::Unit]);
        self.apply(Destination::RecoveryBody {
            binding,
            owner,
            evidence,
        })
    }
}

impl Machine<'_, '_> {
    pub(super) fn prepare_failure(&mut self) -> Result<(), Error> {
        kernel_recovery::prepare_failure(self)
    }

    pub(super) fn begin_recovery(&mut self, binding: Local) -> Result<(), Error> {
        kernel_recovery::begin_recovery(self, binding)
    }

    fn check_selected(&self, value: &Value) -> Result<(), Error> {
        self.heap.admit_ordinary(value)?;
        let Value::Object(token) = value else {
            return Err(Error::ExpectedClosure);
        };
        let Data::Closure {
            execution, code, ..
        } = &self.heap.object(token.id())?.data
        else {
            return Err(Error::ExpectedClosure);
        };
        if *execution != self.execution {
            return Err(Error::ForeignClosure);
        }
        let function = self
            .program
            .functions
            .get(code)
            .ok_or(Error::InvalidProgram(super::memory::Error::UnknownCode(
                *code,
            )))?;
        if function.params.len() != 2 {
            return Err(Error::ArgumentCount {
                expected: 2,
                actual: function.params.len(),
            });
        }
        Ok(())
    }

    pub(super) fn recovery_result(
        &mut self,
        binding: Local,
        selected: Option<Local>,
    ) -> Result<(), Error> {
        self.stage(selected)?;
        let selected_val = selected.map(|_| self.scratch.pop().expect("selected closure root"));
        kernel_recovery::exec_recovery(self, binding, selected_val)
    }

    pub(super) fn store_transport(
        &mut self,
        binding: Local,
        value: Value,
        id: usize,
    ) -> Result<(), Error> {
        kernel_recovery::store_transport(self, binding, value, id)
    }

    pub(super) fn complete_recovery(&mut self, id: usize) -> Result<(), Error> {
        kernel_recovery::complete_recovery(self, id)
    }

    pub(super) fn abandon_recovery(&mut self, id: usize) -> Result<(), Error> {
        kernel_recovery::abandon_recovery_host(self, id)
    }

    pub(super) fn cleanup_recoveries(&mut self, roots: &mut Vec<Value>) {
        cleanup_recoveries(self.heap, &mut self.recoveries, roots);
    }
}
