//! Scope finalizer registration, execution, cause aggregation, and scope
//! outcome delivery across Reference and Engine VMs.

use flick_vm_core::{DefectSpec, Error};

use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scope_close::{BoxedClosingScope, ScopeCloseHost, step_close_scope};
use crate::scopes::{ClosingScopeState, Finalizer, ScopeOutcome, finalizer_roots};
use crate::value::{KernelCause, KernelValue};

/// Registers a user finalizer on `current_owner`, running it inline (masked) if
/// the owner is already finalizing or raising a defect if closed.
pub fn register_scope_finalizer<H: ScopeCloseHost>(
    host: &mut H,
    binding: H::Binding,
    finalizer: Finalizer<H::Val, H::Id>,
) -> Result<(), Error> {
    let owner = *host.current_owner_mut();
    if host.owners_slice()[owner].is_closed() {
        host.push_finalizer_roots_to_scratch(finalizer);
        return host.raise_owner_closed_defect(DefectSpec::arena_owner_closed());
    }
    if host.owners_slice()[owner].is_finalizing() {
        let exit_id = host.owners_slice()[owner]
            .exit_cause
            .as_ref()
            .map(KernelCause::object_id);
        let exit_cause = match exit_id {
            Some(id) => Some(host.scope_heap_mut().k_dup_cause_id(id)?),
            None => None,
        };
        let saved_mask = host.mask_depth();
        *host.mask_depth_mut() = saved_mask + 1;
        let res = run_single_finalizer(
            host,
            finalizer,
            exit_cause.as_ref(),
            None,
            Some(binding),
            Some(saved_mask),
        );
        if let Some(c) = exit_cause {
            host.scope_heap_mut().k_drop_cause(c)?;
        }
        return res;
    }
    host.owners_slice_mut()[owner].finalizers.push(finalizer);
    host.trace_register_finalizer(owner);
    host.deliver_scope_normal_val(Some(binding), H::Val::unit())
}

/// Runs a single user finalizer (`Task`, `WithCause`, `WithExit`, or `Release`)
/// for either owner close or inline registration during finalization.
pub fn run_single_finalizer<H: ScopeCloseHost>(
    host: &mut H,
    finalizer: Finalizer<H::Val, H::Id>,
    exit_cause: Option<&H::Cause>,
    next_state: Option<BoxedClosingScope<H>>,
    dst: Option<H::Binding>,
    saved_mask: Option<usize>,
) -> Result<(), Error> {
    match finalizer {
        Finalizer::Task { task, services } => {
            host.bump_handler_epoch();
            host.start_finalizer_await(task, services, next_state, dst, saved_mask)
        }
        Finalizer::WithCause { func, services } => {
            let arg = option_of_cause(host.scope_heap_mut(), exit_cause);
            start_finalizer_with(host, func, arg, services, next_state, dst, saved_mask)
        }
        Finalizer::WithExit { func, services } => {
            let exit = exit_of_cause(host.scope_heap_mut(), exit_cause);
            start_finalizer_with(host, func, exit, services, next_state, dst, saved_mask)
        }
        Finalizer::Release {
            value,
            release_fn,
            services,
        } => {
            host.bump_handler_epoch();
            host.start_finalizer_apply(release_fn, value, services, next_state, dst, saved_mask)
        }
        Finalizer::CloseChildOwner(_) | Finalizer::ReleaseMemo { .. } => {
            unreachable!("structural finalizers handled in step_close_finalizer")
        }
    }
}

fn option_of_cause<K: KernelHeap>(heap: &mut K, cause: Option<&K::Cause>) -> Result<K::Val, Error> {
    let cause = cause.map(|c| heap.k_dup_cause_as_val(c)).transpose()?;
    heap.k_construct_option(cause)
}

fn exit_of_cause<K: KernelRuntimeHeap>(
    heap: &mut K,
    cause: Option<&K::Cause>,
) -> Result<K::Val, Error> {
    Ok(match cause {
        Some(cause) => {
            let dup = heap.k_dup_cause_as_val(cause)?;
            heap.k_alloc_exit(false, dup)
        }
        None => heap.k_alloc_exit(true, K::Val::unit()),
    })
}

/// Applies a finalizer to the outcome it reads. Without memory for that value
/// the finalizer and the scope it closes are released here: nobody else holds them.
fn start_finalizer_with<H: ScopeCloseHost>(
    host: &mut H,
    func: H::Val,
    arg: Result<H::Val, Error>,
    services: Vec<H::Val>,
    next_state: Option<BoxedClosingScope<H>>,
    dst: Option<H::Binding>,
    saved_mask: Option<usize>,
) -> Result<(), Error> {
    match arg {
        Ok(arg) => {
            host.bump_handler_epoch();
            host.start_finalizer_apply(func, arg, services, next_state, dst, saved_mask)
        }
        Err(err) => {
            let mut roots = services;
            roots.push(func);
            if let Some(state) = next_state {
                host.drain_closing_scope_roots(*state, &mut roots);
            }
            host.scope_heap_mut().k_drop_values(roots)?;
            if let Some(depth) = saved_mask {
                *host.mask_depth_mut() = depth;
            }
            Err(err)
        }
    }
}

/// Records failure from a closing-scope finalizer and advances remaining LIFO
/// finalizers.
pub fn finalizer_failed<H: ScopeCloseHost>(
    host: &mut H,
    mut state: BoxedClosingScope<H>,
) -> Result<(), Error> {
    let cause = host.take_failure_cause().expect("finalizer failure cause");
    state.finalizer_failure = Some(match state.finalizer_failure.take() {
        None => cause,
        Some(prev) => {
            let combined = {
                let (heap, fuel) = host.heap_and_fuel_mut();
                heap.k_concat_causes(&prev, &cause, fuel)
            };
            host.scope_heap_mut().k_drop_cause(prev)?;
            host.scope_heap_mut().k_drop_cause(cause)?;
            match combined {
                Ok(c) => c,
                Err(err) => {
                    let mut roots = Vec::new();
                    host.drain_closing_scope_roots(*state, &mut roots);
                    host.scope_heap_mut().k_drop_values(roots)?;
                    return Err(err);
                }
            }
        }
    });
    step_close_scope(host, state)
}

fn attach_pending_interrupt<H: ScopeCloseHost>(
    host: &mut H,
    mut cause: H::Cause,
    elect_on_fail: bool,
) -> Result<H::Cause, Error> {
    if !elect_on_fail
        && host.mask_depth() == 0
        && let Some(by) = host.pending_interrupt_by()
    {
        let has_int = host.scope_heap_mut().k_cause_has_interrupt(&cause)?;
        if !has_int {
            let int_c = match host.make_interrupt_cause(by) {
                Ok(c) => c,
                Err(err) => {
                    host.scope_heap_mut().k_drop_cause(cause)?;
                    return Err(err);
                }
            };
            let res = {
                let (heap, fuel) = host.heap_and_fuel_mut();
                heap.k_join_causes(&cause, &int_c, fuel)
            };
            host.scope_heap_mut().k_drop_cause(cause)?;
            host.scope_heap_mut().k_drop_cause(int_c)?;
            cause = res?;
        }
    }
    Ok(cause)
}

/// Completes a closed scope's body outcome alongside any accumulated finalizer
/// failure.
pub fn complete_scope_outcome<H: ScopeCloseHost>(
    host: &mut H,
    outcome: ScopeOutcome<H::Val, H::Binding, H::Discard, H::Cause, H::Id>,
    finalizer_failure: Option<H::Cause>,
    elect_on_fail: bool,
) -> Result<(), Error> {
    match outcome {
        ScopeOutcome::ChildClose {
            mut parent,
            inherited_exit,
        } => {
            if let Some(c) = inherited_exit {
                host.scope_heap_mut().k_drop_cause(c)?;
            }
            if let Some(cf) = finalizer_failure {
                parent.finalizer_failure = Some(match parent.finalizer_failure.take() {
                    None => cf,
                    Some(prev) => {
                        let comb = {
                            let (heap, fuel) = host.heap_and_fuel_mut();
                            heap.k_concat_causes(&prev, &cf, fuel)
                        };
                        host.scope_heap_mut().k_drop_cause(prev)?;
                        host.scope_heap_mut().k_drop_cause(cf)?;
                        match comb {
                            Ok(c) => c,
                            Err(err) => {
                                host.closing_scopes_mut().insert(parent.owner, parent);
                                return Err(err);
                            }
                        }
                    }
                });
            }
            step_close_scope(host, parent)
        }
        ScopeOutcome::Normal { binding, value } => {
            if let Some(cause) = finalizer_failure {
                host.drop_scope_val(value)?;
                let cause = attach_pending_interrupt(host, cause, elect_on_fail)?;
                host.set_failure_cause(cause, !elect_on_fail);
            } else if !elect_on_fail {
                match host.check_active_interrupt_for_scope() {
                    Ok(true) => host.drop_scope_val(value)?,
                    Ok(false) => host.deliver_scope_normal_val(binding, value)?,
                    Err(err) => {
                        host.drop_scope_val(value)?;
                        return Err(err);
                    }
                }
            } else {
                host.deliver_scope_normal_val(binding, value)?;
            }
            Ok(())
        }
        ScopeOutcome::Failure(cause) => {
            let joined = if let Some(fin_cause) = finalizer_failure {
                let res = {
                    let (heap, fuel) = host.heap_and_fuel_mut();
                    heap.k_join_causes(&cause, &fin_cause, fuel)
                };
                host.scope_heap_mut().k_drop_cause(cause)?;
                host.scope_heap_mut().k_drop_cause(fin_cause)?;
                res?
            } else {
                cause
            };
            let joined = attach_pending_interrupt(host, joined, elect_on_fail)?;
            host.set_failure_cause(joined, !elect_on_fail);
            Ok(())
        }
        ScopeOutcome::Discard(discard) => {
            if let Some(fin_cause) = finalizer_failure {
                host.escalate_discard(*discard, fin_cause, elect_on_fail)
            } else {
                host.set_active_discard(*discard);
                Ok(())
            }
        }
    }
}

/// Drains every retained root from a suspended [`ClosingScopeState`] (used when
/// tearing down an incomplete fiber).
pub fn drain_closing_scope_roots_shared<H: KernelHeap, B, D>(
    heap: &H,
    state: ClosingScopeState<H::Val, B, D, H::Cause, H::Id>,
    roots: &mut Vec<H::Val>,
    mut drain_discard: impl FnMut(D, &mut Vec<H::Val>),
) {
    let mut stack = vec![state];
    while let Some(cur) = stack.pop() {
        for fin in cur.remaining {
            finalizer_roots(fin, roots);
        }
        if let Some(c) = cur.exit_override {
            roots.push(heap.k_cause_to_val(c));
        }
        if let Some(c) = cur.finalizer_failure {
            roots.push(heap.k_cause_to_val(c));
        }
        match cur.outcome {
            ScopeOutcome::Normal { value, .. } => value.push_roots(roots),
            ScopeOutcome::Failure(c) => roots.push(heap.k_cause_to_val(c)),
            ScopeOutcome::Discard(d) => drain_discard(*d, roots),
            ScopeOutcome::ChildClose {
                parent,
                inherited_exit,
            } => {
                if let Some(c) = inherited_exit {
                    roots.push(heap.k_cause_to_val(c));
                }
                stack.push(*parent);
            }
        }
    }
}
