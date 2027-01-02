//! Shared async-boundary, masked-cleanup, fiber-ref, cached-cell, and cutoff
//! end/destination handlers across Reference and Engine VMs.

use std::mem;

use flick_vm_core::{Error, StringMap};

use crate::async_types::{CachedCellState, CachedEntry};
use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scopes::{BracketOutcome, ClosingScopeState, ScopeOutcome};
use crate::signals::SignalHeap;
use crate::unwind::{Discard, peek_discard_exit_cause};
use crate::value::{KernelCause, KernelValue};

/// Host abstraction implemented by Reference and Engine `Machine` types to share
/// async, `bracket/ensuring/on_exit`, cached cell, mask, and environment frame
/// completion, unwinding, and discard paths.
pub trait AsyncEndHost {
    type Id: Copy + Eq + Ord;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Frames;
    type Loop;
    type End;

    fn a_heap_mut(&mut self) -> &mut Self::Heap;
    fn a_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);
    fn a_virtual_now_ns(&self) -> u64;
    fn a_mask_depth(&self) -> usize;
    fn a_set_mask_depth(&mut self, depth: usize);
    fn a_current_owner_mut(&mut self) -> &mut usize;
    fn a_fiber_refs_mut(&mut self) -> &mut StringMap<Self::Val>;
    fn a_cached_cells_mut(&mut self) -> &mut flick_vm_core::IdMap<CachedCellState<Self::Val>>;

    fn a_take_pending(&mut self) -> Self::Val;
    fn a_take_opt_pending(&mut self) -> Option<Self::Val>;
    fn a_set_pending_value(&mut self, val: Self::Val);
    fn a_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn a_take_failure(&mut self) -> Self::Cause;
    fn a_take_opt_failure(&mut self) -> Option<Self::Cause>;
    fn a_set_failure_elected(&mut self, cause: Self::Cause);
    fn a_clear_failure_elected(&mut self);
    fn a_set_failure_unelected(&mut self, cause: Self::Cause);
    fn a_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;

    fn a_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn a_skip_interrupted_handler(&mut self) -> Result<bool, Error>;
    fn a_deliver_end(&mut self, next: Self::End) -> Result<(), Error>;
    fn a_fail_end(&mut self, next: Self::End) -> Result<(), Error>;

    fn a_take_discard(
        &mut self,
    ) -> Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>;
    fn a_set_discard(
        &mut self,
        discard: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>,
    );
    fn a_discard_aborted(&self) -> bool;

    fn a_owner_needs_async_close(&self, owner: usize) -> bool;
    fn a_close_extra_owner(&mut self, owner: usize) -> Result<(), Error>;
    fn a_close_owner_sync(&mut self, owner: usize) -> Result<(), Error>;
    fn a_begin_close_scope_discard(
        &mut self,
        owner: usize,
        previous: usize,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>,
        exit_override: Option<Self::Cause>,
    ) -> Result<(), Error>;

    fn a_await_discard_cleanup_done(
        &mut self,
        task: Self::Val,
        saved_mask: usize,
        masked: bool,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>,
    ) -> Result<(), Error>;
    fn a_apply_on_exit_discard_run_fin(
        &mut self,
        decide: Self::Val,
        exit_val: Self::Val,
        saved_mask: usize,
        masked: bool,
        paused: Discard<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>,
    ) -> Result<(), Error>;
    fn a_await_ensuring_done(
        &mut self,
        finalizer: Self::Val,
        outcome: BracketOutcome<Self::Val, Self::Cause>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_apply_on_exit_run_fin(
        &mut self,
        decide: Self::Val,
        exit_val: Self::Val,
        outcome: BracketOutcome<Self::Val, Self::Cause>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_await_on_exit_finish(
        &mut self,
        task: Self::Val,
        outcome: BracketOutcome<Self::Val, Self::Cause>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn a_apply_catch_cause(
        &mut self,
        handler: Self::Val,
        cause: Self::Cause,
        binding: Self::Binding,
    ) -> Result<(), Error>;
}

pub fn finish_masked_cleanup_ok<H: AsyncEndHost>(
    host: &mut H,
    outcome: BracketOutcome<H::Val, H::Cause>,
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
    outcome: BracketOutcome<H::Val, H::Cause>,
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
                    heap.k_join_causes(&orig, &secondary, fuel)
                };
                host.a_heap_mut().k_drop_cause(orig)?;
                host.a_heap_mut().k_drop_cause(secondary)?;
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
    let val = host.a_take_pending();
    let dup = host.a_heap_mut().k_dup(&val)?;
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
            host.a_heap_mut().k_drop(value)?;
        }
    } else {
        host.a_heap_mut().k_drop(dup)?;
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
    paused: Discard<H::Frames, H::Val, H::Binding, H::Loop, H::Cause>,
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
    paused: Discard<H::Frames, H::Val, H::Binding, H::Loop, H::Cause>,
) -> Result<(), Error> {
    let opt = host.a_take_pending();
    if let Some(task) = host.a_heap_mut().k_extract_opt(opt)? {
        host.a_await_discard_cleanup_done(task, saved_mask, masked, paused)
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
    let val = host.a_take_pending();
    let saved_mask = host.a_mask_depth();
    if !interruptible {
        host.a_set_mask_depth(saved_mask + 1);
    }
    let dup = host.a_heap_mut().k_dup(&val)?;
    let exit_val = host.a_heap_mut().k_alloc_exit(true, dup);
    host.a_apply_on_exit_run_fin(
        decide,
        exit_val,
        BracketOutcome::Success(val),
        saved_mask,
        binding,
    )
}

pub fn deliver_on_exit_run_fin<H: AsyncEndHost>(
    host: &mut H,
    outcome: BracketOutcome<H::Val, H::Cause>,
    saved_mask: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    let opt = host.a_take_pending();
    if let Some(task) = host.a_heap_mut().k_extract_opt(opt)? {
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
    let val = host.a_take_pending();
    let elapsed = host.a_virtual_now_ns().saturating_sub(start_ns);
    let dur = host.a_heap_mut().k_allocate_duration_nanos(elapsed);
    let pair = host.a_heap_mut().k_construct_tuple(vec![dur, val])?;
    host.a_store_val(binding, pair)
}

pub fn deliver_restore_fiber_ref<H: AsyncEndHost>(
    host: &mut H,
    key: String,
    previous: Option<H::Val>,
    binding: H::Binding,
) -> Result<(), Error> {
    let old = match previous {
        Some(v) => host.a_fiber_refs_mut().insert(key, v),
        None => host.a_fiber_refs_mut().remove(&key),
    };
    if let Some(v) = old {
        host.a_heap_mut().k_drop(v)?;
    }
    let val = host.a_take_pending();
    host.a_store_val(binding, val)
}

pub fn deliver_restore_env_refs<H: AsyncEndHost>(
    host: &mut H,
    previous: StringMap<H::Val>,
    binding: H::Binding,
) -> Result<(), Error> {
    let old = mem::replace(host.a_fiber_refs_mut(), previous);
    host.a_heap_mut()
        .k_drop_values(old.into_values().collect())?;
    let val = host.a_take_pending();
    host.a_store_val(binding, val)
}

pub fn unwind_or_die<H: AsyncEndHost>(host: &mut H) -> Result<(), Error> {
    let cause = host.a_take_failure();
    let converted = {
        let (heap, fuel) = host.a_heap_and_fuel_mut();
        heap.k_fails_to_dies_cause(&cause, fuel)
    };
    host.a_heap_mut().k_drop_cause(cause)?;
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
    let dup = host.a_heap_mut().k_dup_cause_as_val(&cause)?;
    let exit_val = host.a_heap_mut().k_alloc_exit(false, dup);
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
    match host.a_skip_interrupted_handler() {
        Ok(false) => {}
        skipped => {
            host.a_drop_val(handler)?;
            return skipped.map(|_| ());
        }
    }
    let cause = host.a_take_failure();
    host.a_clear_failure_elected();
    host.a_apply_catch_cause(handler, cause, binding)
}

pub fn unwind_restore_fiber_ref<H: AsyncEndHost>(
    host: &mut H,
    key: String,
    previous: Option<H::Val>,
) -> Result<(), Error> {
    let old = match previous {
        Some(v) => host.a_fiber_refs_mut().insert(key, v),
        None => host.a_fiber_refs_mut().remove(&key),
    };
    if let Some(v) = old {
        host.a_heap_mut().k_drop(v)?;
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
            let unit = H::Val::unit();
            Some(heap.k_cause(&[KernelReason::Fail(&unit)], fuel)?)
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
    roots: Vec<H::Val>,
) -> Result<(), Error> {
    let paused = host.a_take_discard();
    host.a_heap_mut().k_drop_values(roots)?;
    let exit_val = if let Some(cause) = peek_discard_exit_cause(&paused.next) {
        let dup = match host.a_heap_mut().k_dup_cause_as_val(cause) {
            Ok(dup) => dup,
            Err(err) => {
                host.a_set_discard(paused);
                host.a_drop_val(decide)?;
                return Err(err);
            }
        };
        host.a_heap_mut().k_alloc_exit(false, dup)
    } else {
        host.a_heap_mut().k_alloc_exit(true, H::Val::unit())
    };
    let saved_mask = host.a_mask_depth();
    if !interruptible {
        host.a_set_mask_depth(saved_mask + 1);
    }
    host.a_apply_on_exit_discard_run_fin(decide, exit_val, saved_mask, !interruptible, paused)
}

pub fn is_closing_scope_cutoff<H: SignalHeap, V, B, D, Id>(
    heap: &H,
    state: &ClosingScopeState<V, B, D, H::Cause, Id>,
) -> Result<bool, Error> {
    match &state.outcome {
        ScopeOutcome::Discard(_) => Ok(true),
        ScopeOutcome::Failure(c)
        | ScopeOutcome::ChildClose {
            inherited_exit: Some(c),
            ..
        } => is_cut_off(heap, c),
        ScopeOutcome::Normal { .. }
        | ScopeOutcome::ChildClose {
            inherited_exit: None,
            ..
        } => Ok(false),
    }
}

/// Whether what ended with `cause` was stopped from outside: interrupted, or left for a
/// handler.
pub fn is_cut_off<H: SignalHeap>(heap: &H, cause: &H::Cause) -> Result<bool, Error> {
    Ok(heap.k_cause_has_interrupt(cause)? || heap.k_cause_unwinds(cause)?)
}
