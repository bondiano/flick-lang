//! Shared async-boundary, masked-cleanup, fiber-ref, cached-cell, and cutoff
//! end/destination handlers across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::{CauseToken, Data, Error, ExitData, Heap, Reason, Value};
use flick_vm_stdlib::runtime::coop::extract_opt_value;
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::async_types::{CachedCellState, CachedEntry};
use crate::scopes::{BracketOutcome, ClosingScopeState, ScopeOutcome};
use crate::unwind::{Discard, peek_discard_exit_cause};
use crate::value::KernelValue;

/// Host abstraction implemented by Reference and Engine `Machine` types to share
/// async, `bracket/ensuring/on_exit`, cached cell, mask, and environment frame
/// completion, unwinding, and discard paths.
pub trait AsyncEndHost {
    type Val: KernelValue;
    type Binding: Copy;
    type Frames;
    type Loop;
    type End;

    fn a_heap_mut(&mut self) -> &mut Heap;
    fn a_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn a_virtual_now_ns(&self) -> u64;
    fn a_mask_depth(&self) -> usize;
    fn a_set_mask_depth(&mut self, depth: usize);
    fn a_current_owner_mut(&mut self) -> &mut usize;
    fn a_fiber_refs_mut(&mut self) -> &mut BTreeMap<String, Value>;
    fn a_cached_cells_mut(&mut self) -> &mut BTreeMap<usize, CachedCellState>;

    fn a_take_pending(&mut self) -> Self::Val;
    fn a_take_opt_pending(&mut self) -> Option<Self::Val>;
    fn a_set_pending_value(&mut self, val: Value);
    fn a_materialize_val(&mut self, val: Self::Val) -> Value;
    fn a_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn a_take_failure(&mut self) -> CauseToken;
    fn a_take_opt_failure(&mut self) -> Option<CauseToken>;
    fn a_set_failure_elected(&mut self, cause: CauseToken);
    fn a_clear_failure_elected(&mut self);
    fn a_set_failure_unelected(&mut self, cause: CauseToken);
    fn a_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn a_store_value(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;

    fn a_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn a_skip_interrupted_handler(&mut self) -> Result<bool, Error>;
    fn a_deliver_end(&mut self, next: Self::End) -> Result<(), Error>;
    fn a_fail_end(&mut self, next: Self::End) -> Result<(), Error>;

    fn a_take_discard(&mut self) -> Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop>;
    fn a_set_discard(
        &mut self,
        discard: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
    );
    fn a_discard_aborted(&self) -> bool;

    fn a_owner_needs_async_close(&self, owner: usize) -> bool;
    fn a_close_extra_owner(&mut self, owner: usize) -> Result<(), Error>;
    fn a_close_owner_sync(&mut self, owner: usize) -> Result<(), Error>;
    fn a_begin_close_scope_discard(
        &mut self,
        owner: usize,
        previous: usize,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
        exit_override: Option<CauseToken>,
    ) -> Result<(), Error>;

    fn a_await_discard_cleanup_done(
        &mut self,
        task: Self::Val,
        saved_mask: usize,
        masked: bool,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
    ) -> Result<(), Error>;
    fn a_apply_on_exit_discard_run_fin(
        &mut self,
        decide: Self::Val,
        exit_val: Value,
        saved_mask: usize,
        masked: bool,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
    ) -> Result<(), Error>;
    fn a_await_ensuring_done(
        &mut self,
        finalizer: Self::Val,
        outcome: BracketOutcome<Self::Val>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_apply_on_exit_run_fin(
        &mut self,
        decide: Self::Val,
        exit_val: Value,
        outcome: BracketOutcome<Self::Val>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_await_on_exit_finish(
        &mut self,
        task: Value,
        outcome: BracketOutcome<Self::Val>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_apply_catch_cause(
        &mut self,
        handler: Self::Val,
        cause: CauseToken,
        binding: Self::Binding,
    ) -> Result<(), Error>;
}

pub fn finish_masked_cleanup_ok<H: AsyncEndHost>(
    host: &mut H,
    outcome: BracketOutcome<H::Val>,
    saved_mask: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    host.a_set_mask_depth(saved_mask);
    match outcome {
        BracketOutcome::Success(val) => match host.a_check_active_interrupt() {
            Ok(true) => host.a_drop_val(val),
            Ok(false) => host.a_store_val(binding, val),
            Err(err) => {
                host.a_drop_val(val)?;
                Err(err)
            }
        },
        BracketOutcome::Failure(cause) => {
            host.a_set_failure_elected(cause);
            Ok(())
        }
    }
}

pub fn finish_masked_cleanup_err<H: AsyncEndHost>(
    host: &mut H,
    outcome: BracketOutcome<H::Val>,
    saved_mask: usize,
) -> Result<(), Error> {
    host.a_set_mask_depth(saved_mask);
    match outcome {
        BracketOutcome::Success(val) => {
            host.a_drop_val(val)?;
            host.a_clear_failure_elected();
            Ok(())
        }
        BracketOutcome::Failure(orig) => {
            let combined = if let Some(secondary) = host.a_take_opt_failure() {
                let res = {
                    let (heap, fuel) = host.a_heap_and_fuel_mut();
                    primitives::join_causes(heap, &orig, &secondary, &mut FuelCounter(fuel))
                };
                host.a_heap_mut().drop_cause(orig)?;
                host.a_heap_mut().drop_cause(secondary)?;
                res?
            } else {
                orig
            };
            host.a_set_failure_unelected(combined);
            Ok(())
        }
    }
}

pub fn complete_cached_cell<H: AsyncEndHost>(
    host: &mut H,
    cell_id: usize,
    next: H::End,
) -> Result<(), Error> {
    let reg = host.a_take_pending();
    let val = host.a_materialize_val(reg);
    let dup = host.a_heap_mut().dup(&val)?;
    let now_ns = host.a_virtual_now_ns();
    if let Some(cell) = host.a_cached_cells_mut().get_mut(&cell_id) {
        let expires_ns = cell.ttl_ns.map(|ttl| now_ns.saturating_add(ttl));
        let old = mem::replace(
            &mut cell.entry,
            CachedEntry::Ready {
                value: dup,
                expires_ns,
            },
        );
        if let CachedEntry::Ready { value, .. } = old {
            host.a_heap_mut().drop_value(value)?;
        }
    } else {
        host.a_heap_mut().drop_value(dup)?;
    }
    host.a_set_pending_value(val);
    host.a_deliver_end(next)
}

pub fn deliver_restore_mask<H: AsyncEndHost>(
    host: &mut H,
    saved_mask: usize,
    check_on_exit: bool,
    next: H::End,
) -> Result<(), Error> {
    host.a_set_mask_depth(saved_mask);
    if check_on_exit && host.a_check_active_interrupt()? {
        if let Some(v) = host.a_take_opt_pending() {
            host.a_drop_val(v)?;
        }
        host.a_fail_end(next)
    } else {
        host.a_deliver_end(next)
    }
}

pub fn deliver_discard_cleanup_done<H: AsyncEndHost>(
    host: &mut H,
    saved_mask: usize,
    masked: bool,
    paused: Discard<H::Frames, H::Val, H::Binding, H::Loop>,
) -> Result<(), Error> {
    let ignored = host.a_take_pending();
    host.a_drop_val(ignored)?;
    if masked {
        host.a_set_mask_depth(saved_mask);
    }
    host.a_set_discard(paused);
    Ok(())
}

pub fn deliver_on_exit_discard_run_fin<H: AsyncEndHost>(
    host: &mut H,
    saved_mask: usize,
    masked: bool,
    paused: Discard<H::Frames, H::Val, H::Binding, H::Loop>,
) -> Result<(), Error> {
    let opt = host.a_take_pending();
    let opt_val = host.a_materialize_val(opt);
    if let Some(task) = extract_opt_value(host.a_heap_mut(), opt_val)? {
        host.a_await_discard_cleanup_done(H::Val::from_value(task), saved_mask, masked, paused)
    } else {
        if masked {
            host.a_set_mask_depth(saved_mask);
        }
        host.a_set_discard(paused);
        Ok(())
    }
}

pub fn deliver_ensuring_finish<H: AsyncEndHost>(
    host: &mut H,
    finalizer: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let val = host.a_take_pending();
    let saved_mask = host.a_mask_depth();
    host.a_set_mask_depth(saved_mask + 1);
    host.a_await_ensuring_done(finalizer, BracketOutcome::Success(val), saved_mask, binding)
}

pub fn deliver_on_exit_decide<H: AsyncEndHost>(
    host: &mut H,
    interruptible: bool,
    decide: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.a_take_pending();
    let val = host.a_materialize_val(reg);
    let saved_mask = host.a_mask_depth();
    if !interruptible {
        host.a_set_mask_depth(saved_mask + 1);
    }
    let dup = host.a_heap_mut().dup(&val)?;
    let exit_val = host
        .a_heap_mut()
        .allocate(Data::Exit(ExitData::Success(dup)));
    host.a_apply_on_exit_run_fin(
        decide,
        exit_val,
        BracketOutcome::Success(H::Val::from_value(val)),
        saved_mask,
        binding,
    )
}

pub fn deliver_on_exit_run_fin<H: AsyncEndHost>(
    host: &mut H,
    outcome: BracketOutcome<H::Val>,
    saved_mask: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    let opt = host.a_take_pending();
    let opt_val = host.a_materialize_val(opt);
    if let Some(task) = extract_opt_value(host.a_heap_mut(), opt_val)? {
        host.a_await_on_exit_finish(task, outcome, saved_mask, binding)
    } else {
        finish_masked_cleanup_ok(host, outcome, saved_mask, binding)
    }
}

pub fn deliver_timed_finish<H: AsyncEndHost>(
    host: &mut H,
    start_ns: u64,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.a_take_pending();
    let val = host.a_materialize_val(reg);
    let elapsed = host.a_virtual_now_ns().saturating_sub(start_ns);
    let dur = primitives::allocate_duration_nanos(host.a_heap_mut(), elapsed);
    let pair = host.a_heap_mut().construct("$tuple", vec![dur, val])?;
    host.a_store_value(binding, pair)
}

pub fn deliver_restore_fiber_ref<H: AsyncEndHost>(
    host: &mut H,
    key: String,
    previous: Option<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let old = match previous {
        Some(v) => host.a_fiber_refs_mut().insert(key, v),
        None => host.a_fiber_refs_mut().remove(&key),
    };
    if let Some(v) = old {
        host.a_heap_mut().drop_value(v)?;
    }
    let val = host.a_take_pending();
    host.a_store_val(binding, val)
}

pub fn deliver_restore_env_refs<H: AsyncEndHost>(
    host: &mut H,
    previous: BTreeMap<String, Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let old = mem::replace(host.a_fiber_refs_mut(), previous);
    host.a_heap_mut().drop_values(old.into_values().collect())?;
    let val = host.a_take_pending();
    host.a_store_val(binding, val)
}

pub fn unwind_or_die<H: AsyncEndHost>(host: &mut H) -> Result<(), Error> {
    let cause = host.a_take_failure();
    let converted = {
        let (heap, fuel) = host.a_heap_and_fuel_mut();
        primitives::fails_to_dies_cause(heap, &cause, &mut FuelCounter(fuel))
    };
    host.a_heap_mut().drop_cause(cause)?;
    host.a_set_failure_elected(converted?);
    Ok(())
}

pub fn unwind_on_exit_decide<H: AsyncEndHost>(
    host: &mut H,
    interruptible: bool,
    decide: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let cause = host.a_take_failure();
    let saved_mask = host.a_mask_depth();
    if !interruptible {
        host.a_set_mask_depth(saved_mask + 1);
    }
    let dup = host.a_heap_mut().dup_cause(&cause)?;
    let exit_val = host
        .a_heap_mut()
        .allocate(Data::Exit(ExitData::Failure(dup.into_value())));
    host.a_apply_on_exit_run_fin(
        decide,
        exit_val,
        BracketOutcome::Failure(cause),
        saved_mask,
        binding,
    )
}

pub fn unwind_catch_cause<H: AsyncEndHost>(
    host: &mut H,
    handler: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    if host.a_skip_interrupted_handler()? {
        return host.a_drop_val(handler);
    }
    let cause = host.a_take_failure();
    host.a_clear_failure_elected();
    host.a_apply_catch_cause(handler, cause, binding)
}

pub fn unwind_restore_fiber_ref<H: AsyncEndHost>(
    host: &mut H,
    key: String,
    previous: Option<Value>,
) -> Result<(), Error> {
    let old = match previous {
        Some(v) => host.a_fiber_refs_mut().insert(key, v),
        None => host.a_fiber_refs_mut().remove(&key),
    };
    if let Some(v) = old {
        host.a_heap_mut().drop_value(v)?;
    }
    Ok(())
}

pub fn discard_close_scope<H: AsyncEndHost>(
    host: &mut H,
    owner: usize,
    previous: usize,
) -> Result<(), Error> {
    if host.a_owner_needs_async_close(owner) {
        let aborted = host.a_discard_aborted();
        let exit_override = if aborted {
            let (heap, fuel) = host.a_heap_and_fuel_mut();
            Some(heap.cause(&[Reason::Fail(&Value::Unit)], fuel)?)
        } else {
            None
        };
        let paused = host.a_take_discard();
        return host.a_begin_close_scope_discard(owner, previous, paused, exit_override);
    }
    host.a_close_extra_owner(owner)?;
    host.a_close_owner_sync(owner)?;
    *host.a_current_owner_mut() = previous;
    Ok(())
}

pub fn discard_on_exit_decide<H: AsyncEndHost>(
    host: &mut H,
    interruptible: bool,
    decide: H::Val,
    roots: Vec<Value>,
) -> Result<(), Error> {
    let paused = host.a_take_discard();
    host.a_heap_mut().drop_values(roots)?;
    let exit_val = if let Some(cause) = peek_discard_exit_cause(&paused.next) {
        let dup = match host.a_heap_mut().dup_cause(cause) {
            Ok(dup) => dup,
            Err(err) => {
                host.a_set_discard(paused);
                host.a_drop_val(decide)?;
                return Err(err);
            }
        };
        host.a_heap_mut()
            .allocate(Data::Exit(ExitData::Failure(dup.into_value())))
    } else {
        host.a_heap_mut()
            .allocate(Data::Exit(ExitData::Success(Value::Unit)))
    };
    let saved_mask = host.a_mask_depth();
    if !interruptible {
        host.a_set_mask_depth(saved_mask + 1);
    }
    host.a_apply_on_exit_discard_run_fin(decide, exit_val, saved_mask, !interruptible, paused)
}

pub fn is_closing_scope_cutoff<V, B, D>(
    heap: &Heap,
    state: &ClosingScopeState<V, B, D>,
) -> Result<bool, Error> {
    match &state.outcome {
        ScopeOutcome::Discard(_) => Ok(true),
        ScopeOutcome::Failure(c)
        | ScopeOutcome::ChildClose {
            inherited_exit: Some(c),
            ..
        } => has_interrupt_reason(heap, c),
        ScopeOutcome::Normal { .. }
        | ScopeOutcome::ChildClose {
            inherited_exit: None,
            ..
        } => Ok(false),
    }
}

pub fn has_interrupt_reason(heap: &Heap, cause: &CauseToken) -> Result<bool, Error> {
    Ok(heap
        .cause_reasons(cause)?
        .any(|reason| matches!(reason, Reason::Interrupt { .. })))
}
