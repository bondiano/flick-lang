//! Shared typed-error recovery (`Try` / `RecoveryResult`) and failure
//! election state and transitions across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::{CauseToken, Data, Error, Heap, Reason, Value, charge_fuel_u64 as charge};
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::evidence::OwnerEvidence;
use crate::value::KernelValue;

/// Whole-cause ownership state saved while running a typed-error recovery
/// selector closure (`try` / `RecoveryResult`).
pub struct RecoveryState<B> {
    pub original: CauseToken,
    pub binding: B,
    pub owner: usize,
    pub evidence: Option<OwnerEvidence>,
}

/// Validates and extracts a `Data::RecoveryResult` selector marker belonging to
/// `(execution, id)`.
pub fn recovery_marker<B>(
    heap: &Heap,
    execution: usize,
    recoveries: &BTreeMap<usize, RecoveryState<B>>,
    value: &Value,
    id: usize,
) -> Result<Option<Value>, Error> {
    let Value::Object(token) = value else {
        return Err(Error::ExpectedRecoveryResult);
    };
    let Data::RecoveryResult {
        execution: marker_exec,
        recovery_id,
        selected,
    } = &heap.object(token.id())?.data
    else {
        return Err(Error::ExpectedRecoveryResult);
    };
    if *marker_exec != execution || *recovery_id != id || !recoveries.contains_key(&id) {
        return Err(Error::ForeignRecoveryResult);
    }
    Ok(selected.as_ref().map(Value::representation))
}

/// Decodes a `Prelude.Result.Ok` or `Prelude.Result.Err` tagged value,
/// returning `Ok(Ok(val))` for `Ok` or `Ok(Err(err_val))` for `Err`.
pub fn unpack_result_value(heap: &mut Heap, val: &Value) -> Result<Result<Value, Value>, Error> {
    let Value::Object(token) = val else {
        return Err(Error::ExpectedResult);
    };
    let Data::Tagged {
        tag,
        ordinary_fields,
        fields,
        ..
    } = &heap.object(token.id())?.data
    else {
        return Err(Error::ExpectedResult);
    };
    if *ordinary_fields != 1
        || fields.len() != 1
        || !matches!(tag.as_str(), "Prelude.Result.Ok" | "Prelude.Result.Err")
    {
        return Err(Error::ExpectedResult);
    }
    let failed = tag == "Prelude.Result.Err";
    let payload = heap.project(val, 0)?;
    if failed {
        Ok(Err(payload))
    } else {
        Ok(Ok(payload))
    }
}

/// Elects a winning defect if `failure` contains mixed `Fail`/`Die` reasons.
pub fn elect_pending_failure(
    heap: &mut Heap,
    fuel: &mut u64,
    failure: &mut Option<CauseToken>,
    failure_elected: &mut bool,
) -> Result<(), Error> {
    if *failure_elected {
        return Ok(());
    }
    let cause = failure.as_ref().expect("failure root");
    if let Some(elected) = heap.elect_failure(cause, fuel)? {
        let original = failure.replace(elected).expect("original failure");
        heap.drop_cause(original)?;
    }
    *failure_elected = true;
    Ok(())
}

/// Drops all saved recovery cause roots during teardown.
pub fn cleanup_recoveries<B>(
    recoveries: &mut BTreeMap<usize, RecoveryState<B>>,
    roots: &mut Vec<Value>,
) {
    roots.extend(
        mem::take(recoveries)
            .into_values()
            .map(|state| state.original.into_value()),
    );
}

/// Abandons recovery `id` during frame unwind, restoring saved owner/evidence
/// and dropping the retained cause token.
pub fn abandon_recovery<B>(
    heap: &mut Heap,
    recoveries: &mut BTreeMap<usize, RecoveryState<B>>,
    current_owner: &mut usize,
    current_evidence: &mut Option<OwnerEvidence>,
    id: usize,
) -> Result<(), Error> {
    let state = recoveries.remove(&id).ok_or(Error::ForeignRecoveryResult)?;
    *current_owner = state.owner;
    *current_evidence = state.evidence;
    heap.drop_cause(state.original)
}

/// Validates and starts a recovery selector invocation if the elected failure
/// contains a typed `Fail` payload without any `Die`. Returns `Ok(Some((id,
/// duplicated_payload, selector)))` when a selector must be invoked, or
/// `Ok(None)` if the failure must continue unwinding (after dropping the unused
/// selector).
#[expect(
    clippy::too_many_arguments,
    reason = "shared recovery initiation borrows machine fields disjointly"
)]
pub fn start_recovery_selector<B: Copy, Sel>(
    heap: &mut Heap,
    fuel: &mut u64,
    failure: &mut Option<CauseToken>,
    failure_elected: &mut bool,
    recoveries: &mut BTreeMap<usize, RecoveryState<B>>,
    next_recovery: &mut usize,
    current_owner: usize,
    current_evidence: Option<OwnerEvidence>,
    binding: B,
    pending_selector: &mut Option<Sel>,
    drop_selector: impl FnOnce(&mut Heap, Sel) -> Result<(), Error>,
) -> Result<Option<(usize, Value, Sel)>, Error> {
    elect_pending_failure(heap, fuel, failure, failure_elected)?;
    let original = failure.as_ref().expect("failure root");
    let has_die = heap
        .cause_reasons(original)?
        .any(|reason| matches!(reason, Reason::Die(_)));
    if has_die {
        *failure_elected = false;
        elect_pending_failure(heap, fuel, failure, failure_elected)?;
        let unused = pending_selector.take().expect("unused selector");
        drop_selector(heap, unused)?;
        return Ok(None);
    }
    let Some(payload) = heap.first_fail(original, fuel)? else {
        let unused = pending_selector.take().expect("unused selector");
        drop_selector(heap, unused)?;
        return Ok(None);
    };
    let payload_rep = payload.representation();
    charge(fuel, 1)?;
    let id = *next_recovery;
    *next_recovery = id.checked_add(1).ok_or(Error::RecoveryIdentityOverflow)?;
    recoveries.insert(
        id,
        RecoveryState {
            original: failure.take().expect("eligible whole cause"),
            binding,
            owner: current_owner,
            evidence: current_evidence,
        },
    );
    charge(fuel, 1)?;
    let argument = heap.dup(&payload_rep)?;
    let sel = pending_selector.take().expect("rooted selector");
    Ok(Some((id, argument, sel)))
}

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// failure election, recovery selection, transport checking, and interrupt skipping.
pub trait RecoveryHost {
    type Val: KernelValue;
    type Binding: Copy;

    fn r_execution(&self) -> usize;
    fn r_heap(&self) -> &Heap;
    fn r_heap_mut(&mut self) -> &mut Heap;
    fn r_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn r_scratch_mut(&mut self) -> &mut Vec<Value>;
    fn r_current_owner_mut(&mut self) -> &mut usize;
    fn r_current_evidence_mut(&mut self) -> &mut Option<OwnerEvidence>;
    fn r_recoveries(&self) -> &BTreeMap<usize, RecoveryState<Self::Binding>>;
    fn r_recoveries_mut(&mut self) -> &mut BTreeMap<usize, RecoveryState<Self::Binding>>;
    fn r_recovery_selector_inputs(
        &mut self,
    ) -> RecoverySelectorInputs<'_, Self::Val, Self::Binding>;

    fn r_executing_recovery_id(&self) -> Option<usize>;
    fn r_checked_closure_rep(&self, rep: &Value) -> Result<(), Error>;
    fn r_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn r_store_validated_val(
        &mut self,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;

    fn r_take_pending(&mut self) -> Option<Self::Val>;
    fn r_pending_marker_rep(&self) -> Result<Value, Error>;
    fn r_take_opt_failure(&mut self) -> Option<CauseToken>;
    fn r_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken>;
    fn r_set_failure_elected(&mut self, cause: CauseToken);
    fn r_is_failure_elected(&self) -> bool;
    fn r_failure_ref(&self) -> Option<&CauseToken>;
    fn r_has_sandbox_abort(&self) -> bool;
    fn r_interrupt_requested(&self) -> Option<u64>;
    fn r_mask_depth(&self) -> usize;

    fn r_apply_recovery_selection(
        &mut self,
        selector: Self::Val,
        argument: Value,
        id: usize,
    ) -> Result<(), Error>;
    fn r_apply_recovery_body(
        &mut self,
        body: Value,
        binding: Self::Binding,
        owner: usize,
        evidence: Option<OwnerEvidence>,
    ) -> Result<(), Error>;
}

/// Mutable state tuple borrowed simultaneously by [`begin_recovery`].
pub struct RecoverySelectorInputs<'a, V, B> {
    pub heap: &'a mut Heap,
    pub fuel: &'a mut u64,
    pub failure: &'a mut Option<CauseToken>,
    pub failure_elected: &'a mut bool,
    pub recoveries: &'a mut BTreeMap<usize, RecoveryState<B>>,
    pub next_recovery: &'a mut usize,
    pub pending_handler: &'a mut Option<V>,
    pub current_owner: usize,
    pub current_evidence: Option<OwnerEvidence>,
}

/// Elects the winning failure cause once on entry to unwinding/recovery.
pub fn prepare_failure<H: RecoveryHost>(host: &mut H) -> Result<(), Error> {
    if host.r_is_failure_elected() {
        return Ok(());
    }
    let Some(cid) = host.r_failure_ref().map(CauseToken::object_id) else {
        return Ok(());
    };
    let elected = {
        let (heap, fuel) = host.r_heap_and_fuel_mut();
        let tmp = heap.dup_cause_id(cid)?;
        let res = heap.elect_failure(&tmp, fuel);
        heap.drop_cause(tmp)?;
        res?
    };
    if let Some(elected) = elected
        && let Some(prev) = host.r_replace_failure(elected)
    {
        host.r_heap_mut().drop_cause(prev)?;
    }
    let cur = host.r_take_opt_failure().expect("failure root");
    host.r_set_failure_elected(cur);
    Ok(())
}

/// Checks if an unmasked interrupt/abort should bypass an error handler or `Catch*`
/// destination, rewriting the pending failure into an interrupt cause when bypassed.
pub fn skip_interrupted_handler<H: RecoveryHost>(host: &mut H) -> Result<bool, Error> {
    if host.r_has_sandbox_abort() {
        return Ok(true);
    }
    let Some(by) = host.r_interrupt_requested() else {
        return Ok(false);
    };
    if host.r_mask_depth() > 0 {
        return Ok(false);
    }
    let prev = host.r_take_opt_failure();
    let fid = usize::try_from(by).ok();
    let res = {
        let (heap, fuel) = host.r_heap_and_fuel_mut();
        primitives::strip_fail_and_add_interrupt(heap, prev.as_ref(), fid, &mut FuelCounter(fuel))
    };
    if let Some(p) = prev {
        host.r_heap_mut().drop_cause(p)?;
    }
    host.r_set_failure_elected(res?);
    Ok(true)
}

/// Starts typed-error recovery selection using `pending_handler`.
pub fn begin_recovery<H: RecoveryHost>(host: &mut H, binding: H::Binding) -> Result<(), Error> {
    let sel = {
        let inp = host.r_recovery_selector_inputs();
        start_recovery_selector(
            inp.heap,
            inp.fuel,
            inp.failure,
            inp.failure_elected,
            inp.recoveries,
            inp.next_recovery,
            inp.current_owner,
            inp.current_evidence,
            binding,
            inp.pending_handler,
            |heap, v| {
                let mut roots = Vec::new();
                v.push_roots(&mut roots);
                heap.drop_values(roots)
            },
        )?
    };
    let Some((id, argument, selector)) = sel else {
        return Ok(());
    };
    host.r_apply_recovery_selection(selector, argument, id)
}

/// Abandons an active recovery selection when unwinding across `RecoverySelection`.
pub fn abandon_recovery_host<H: RecoveryHost>(host: &mut H, id: usize) -> Result<(), Error> {
    let state = host
        .r_recoveries_mut()
        .remove(&id)
        .ok_or(Error::ForeignRecoveryResult)?;
    *host.r_current_owner_mut() = state.owner;
    *host.r_current_evidence_mut() = state.evidence;
    host.r_heap_mut().drop_cause(state.original)
}

/// Validates and returns the enclosing recovery ID inside a selector helper.
pub fn executing_recovery<H: RecoveryHost>(host: &H) -> Result<usize, Error> {
    let id = host
        .r_executing_recovery_id()
        .ok_or(Error::RecoveryOutsideSelection)?;
    if !host.r_recoveries().contains_key(&id) {
        return Err(Error::ForeignRecoveryResult);
    }
    Ok(id)
}

/// Allocates a `Data::RecoveryResult` marker from optional selected closure `val`
/// and stores it into `binding` via [`store_transport`].
pub fn exec_recovery<H: RecoveryHost>(
    host: &mut H,
    binding: H::Binding,
    selected: Option<Value>,
) -> Result<(), Error> {
    let has_selected = selected.is_some();
    if let Some(val) = selected {
        host.r_scratch_mut().push(val);
    }
    let id = executing_recovery(host)?;
    let selected_val = if has_selected {
        let rep = host
            .r_scratch_mut()
            .last()
            .expect("selected closure root")
            .representation();
        host.r_heap_mut().admit_ordinary(&rep)?;
        host.r_checked_closure_rep(&rep)?;
        {
            let (_, fuel) = host.r_heap_and_fuel_mut();
            charge(fuel, 1)?;
        }
        host.r_scratch_mut().pop()
    } else {
        {
            let (_, fuel) = host.r_heap_and_fuel_mut();
            charge(fuel, 1)?;
        }
        None
    };
    let execution = host.r_execution();
    let marker = host.r_heap_mut().allocate(Data::RecoveryResult {
        execution,
        recovery_id: id,
        selected: selected_val,
    });
    store_transport(host, binding, H::Val::from_value(marker), id)
}

/// Validates and stores a recovery transport value (`RecoveryResult` marker or ordinary value).
pub fn store_transport<H: RecoveryHost>(
    host: &mut H,
    binding: H::Binding,
    val: H::Val,
    id: usize,
) -> Result<(), Error> {
    if executing_recovery(host)? != id {
        host.r_drop_val(val)?;
        return Err(Error::ForeignRecoveryResult);
    }
    if val.needs_heap_drop() {
        let raw = val.try_as_value_rep().expect("heap recovery transport");
        host.r_scratch_mut().push(raw);
        let top = host
            .r_scratch_mut()
            .last()
            .expect("transport root")
            .representation();
        if let Value::Object(tok) = &top
            && matches!(
                host.r_heap().object(tok.id())?.data,
                Data::RecoveryResult { .. }
            )
        {
            recovery_marker(
                host.r_heap(),
                host.r_execution(),
                host.r_recoveries(),
                &top,
                id,
            )?;
        } else {
            host.r_heap_mut().admit_ordinary(&top)?;
        }
        let validated = host.r_scratch_mut().pop().expect("validated transport");
        host.r_store_validated_val(binding, H::Val::from_value(validated))
    } else {
        host.r_store_validated_val(binding, val)
    }
}

/// Finishes `RecoverySelection(id)`: invokes the selected recovery body on hit or
/// restores the original whole cause on miss.
pub fn complete_recovery<H: RecoveryHost>(host: &mut H, id: usize) -> Result<(), Error> {
    let marker = host.r_pending_marker_rep()?;
    let selected = recovery_marker(
        host.r_heap(),
        host.r_execution(),
        host.r_recoveries(),
        &marker,
        id,
    )?;
    if let Some(sel_rep) = &selected {
        host.r_checked_closure_rep(sel_rep)?;
    }
    if let Some(sel_rep) = selected {
        let (heap, fuel) = host.r_heap_and_fuel_mut();
        charge(fuel, 1)?;
        let body = heap.dup(&sel_rep)?;
        host.r_scratch_mut().push(body);
    }
    let marker_val = host.r_take_pending().expect("selector result");
    host.r_drop_val(marker_val)?;
    let state = host
        .r_recoveries_mut()
        .remove(&id)
        .ok_or(Error::ForeignRecoveryResult)?;
    *host.r_current_owner_mut() = state.owner;
    *host.r_current_evidence_mut() = state.evidence;
    if let Some(body) = host.r_scratch_mut().pop() {
        host.r_heap_mut().drop_cause(state.original)?;
        host.r_apply_recovery_body(body, state.binding, state.owner, state.evidence)
    } else {
        host.r_set_failure_elected(state.original);
        Ok(())
    }
}
