//! Shared C0–C6 scope closing state machine, hook driving, and child-owner
//! retirement across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::fmt;
use std::mem;

use flick_vm_core::{DefectSpec, Error};

use crate::async_types::ParkReason;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scope_finalizers::{complete_scope_outcome, run_single_finalizer};
use crate::scopes::{
    ClosePhase, ClosingScopeState, Finalizer, OwnerHook, OwnerPhase, OwnerState, ScopeOutcome,
    close_owner_sync, owner_needs_async_close,
};
use crate::value::{KernelCause, KernelValue};

pub type BoxedClosingScope<H> = Box<
    ClosingScopeState<
        <H as ScopeCloseHost>::Val,
        <H as ScopeCloseHost>::Binding,
        <H as ScopeCloseHost>::Discard,
        <H as ScopeCloseHost>::Cause,
        <H as ScopeCloseHost>::Id,
    >,
>;

/// Host interface connecting Reference and Engine `Machine`s to the shared
/// C0–C6 scope closing state machine.
pub trait ScopeCloseHost: Sized {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Discard;

    fn has_extra_owner_work(&self, _owner: usize) -> bool {
        false
    }
    fn close_extra_owner(&mut self, _owner: usize) -> Result<(), Error> {
        Ok(())
    }
    fn trace_register_finalizer(&mut self, _owner: usize) {}
    fn trace_snapshot_owner_fins(&mut self, _owner: usize) {}
    fn trace_pop_finalizer(&mut self, _owner: usize) {}
    fn trace_retire_owner(&mut self, _owner: usize, _previous: usize, _resuming_unwind: bool) {}
    fn bump_handler_epoch(&mut self) {}

    fn scope_heap_mut(&mut self) -> &mut Self::Heap;
    fn owners_slice(&self) -> &[OwnerState<Self::Val, Self::Cause, Self::Id>];
    fn owners_slice_mut(&mut self) -> &mut [OwnerState<Self::Val, Self::Cause, Self::Id>];
    fn heap_and_owners_mut(
        &mut self,
    ) -> (
        &mut Self::Heap,
        &mut [OwnerState<Self::Val, Self::Cause, Self::Id>],
    );
    fn closing_scopes_mut(&mut self) -> &mut BTreeMap<usize, BoxedClosingScope<Self>>;
    fn active_fiber_id(&self) -> usize;
    fn current_owner_mut(&mut self) -> &mut usize;
    fn mask_depth(&self) -> usize;
    fn mask_depth_mut(&mut self) -> &mut usize;
    fn fuel_mut(&mut self) -> &mut u64;
    fn heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);

    fn peek_discard_exit_cause<'a>(&self, discard: &'a Self::Discard) -> Option<&'a Self::Cause>;
    fn drain_closing_scope_roots(
        &mut self,
        state: ClosingScopeState<Self::Val, Self::Binding, Self::Discard, Self::Cause, Self::Id>,
        roots: &mut Vec<Self::Val>,
    );

    fn stop_fiber_group_for_close(
        &mut self,
        group_id: usize,
        owner: usize,
    ) -> Result<Option<usize>, Error>;
    fn request_fiber_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn park_for_scope(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn release_memo_observer(
        &mut self,
        memo_id: usize,
        layer_id: Self::Id,
        entry_owner: usize,
    ) -> Option<usize>;

    fn push_finalizer_roots_to_scratch(&mut self, fin: Finalizer<Self::Val, Self::Id>);
    fn raise_owner_closed_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;

    fn start_finalizer_await(
        &mut self,
        task: Self::Val,
        services: Vec<Self::Val>,
        next_state: Option<BoxedClosingScope<Self>>,
        dst: Option<Self::Binding>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error>;

    fn start_finalizer_apply(
        &mut self,
        func: Self::Val,
        arg: Self::Val,
        services: Vec<Self::Val>,
        next_state: Option<BoxedClosingScope<Self>>,
        dst: Option<Self::Binding>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error>;

    fn take_failure_cause(&mut self) -> Option<Self::Cause>;
    fn set_failure_cause(&mut self, cause: Self::Cause, elected: bool);
    fn pending_interrupt_by(&self) -> Option<u64>;
    fn make_interrupt_cause(&mut self, by: u64) -> Result<Self::Cause, Error>;
    fn check_active_interrupt_for_scope(&mut self) -> Result<bool, Error>;
    fn drop_scope_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn deliver_scope_normal_val(
        &mut self,
        binding: Option<Self::Binding>,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn escalate_discard(
        &mut self,
        discard: Self::Discard,
        fin_cause: Self::Cause,
        elect_on_fail: bool,
    ) -> Result<(), Error>;
    fn set_active_discard(&mut self, discard: Self::Discard);
}

pub(crate) fn state_exit_cause_id<H: ScopeCloseHost>(
    host: &H,
    state: &ClosingScopeState<H::Val, H::Binding, H::Discard, H::Cause, H::Id>,
) -> Option<H::Id> {
    state
        .exit_override
        .as_ref()
        .or(match &state.outcome {
            ScopeOutcome::Failure(c) => Some(c),
            ScopeOutcome::ChildClose { inherited_exit, .. } => inherited_exit.as_ref(),
            ScopeOutcome::Discard(discard) => host.peek_discard_exit_cause(discard),
            ScopeOutcome::Normal { .. } => None,
        })
        .map(KernelCause::object_id)
}

/// Begins closing `owner`, performing synchronous teardown immediately if no
/// hooks/children/watchers/finalizers remain or driving the async close loop.
pub fn begin_close_scope_with_override<H: ScopeCloseHost>(
    host: &mut H,
    owner: usize,
    previous: usize,
    outcome: ScopeOutcome<H::Val, H::Binding, H::Discard, H::Cause, H::Id>,
    exit_override: Option<H::Cause>,
    elect_on_fail: bool,
) -> Result<(), Error> {
    let extra = host.has_extra_owner_work(owner);
    if !owner_needs_async_close(host.owners_slice(), owner, extra) {
        if !host.owners_slice()[owner].is_closed() {
            host.owners_slice_mut()[owner].phase = OwnerPhase::Closing;
        }
        if let Some(c) = exit_override {
            host.scope_heap_mut().k_drop_cause(c)?;
        }
        host.close_extra_owner(owner)?;
        let (heap, owners) = host.heap_and_owners_mut();
        close_owner_sync(heap, owners, owner)?;
        *host.current_owner_mut() = previous;
        let resuming_unwind = matches!(outcome, ScopeOutcome::Failure(_));
        host.trace_retire_owner(owner, previous, resuming_unwind);
        return complete_scope_outcome(host, outcome, None, elect_on_fail);
    }
    host.owners_slice_mut()[owner].phase = OwnerPhase::Closing;
    *host.current_owner_mut() = owner;
    let state = Box::new(ClosingScopeState {
        owner,
        previous,
        phase: ClosePhase::Hooks,
        remaining: Vec::new(),
        outcome,
        exit_override,
        finalizer_failure: None,
        elect_on_fail,
        saved_mask: host.mask_depth(),
        masked: false,
    });
    step_close_scope(host, state)
}

/// Resumes closing `owner` after a hook or child wait unparks this fiber.
pub fn resume_owner_close<H: ScopeCloseHost>(host: &mut H, owner: usize) -> Result<(), Error> {
    let Some(state) = host.closing_scopes_mut().remove(&owner) else {
        return Ok(());
    };
    step_close_scope(host, state)
}

/// Runs the C0–C6 close state machine until parked, invoking a finalizer, or
/// retired.
pub fn step_close_scope<H: ScopeCloseHost>(
    host: &mut H,
    mut state: BoxedClosingScope<H>,
) -> Result<(), Error> {
    loop {
        *host.current_owner_mut() = state.owner;
        match state.phase {
            ClosePhase::Hooks | ClosePhase::PostHooks => {
                let Some(next) = step_close_hooks(host, state)? else {
                    return Ok(());
                };
                state = next;
            }
            ClosePhase::Children => {
                let children: Vec<usize> = host.owners_slice()[state.owner]
                    .children
                    .iter()
                    .copied()
                    .collect();
                let me = host.active_fiber_id() as u64;
                for child in children {
                    if let Err(err) = host.request_fiber_interrupt(child, me) {
                        host.closing_scopes_mut().insert(state.owner, state);
                        return Err(err);
                    }
                }
                if host.owners_slice()[state.owner].watchers > 0 {
                    let owner = state.owner;
                    let active = host.active_fiber_id();
                    host.owners_slice_mut()[owner].close_waiter = Some(active);
                    host.closing_scopes_mut().insert(owner, state);
                    return host.park_for_scope(ParkReason::OwnerChildren { owner });
                }
                state.phase = ClosePhase::PostHooks;
            }
            ClosePhase::Finalizers => {
                let Some(next) = step_close_finalizer(host, state)? else {
                    return Ok(());
                };
                state = next;
            }
        }
    }
}

fn step_close_hooks<H: ScopeCloseHost>(
    host: &mut H,
    mut state: BoxedClosingScope<H>,
) -> Result<Option<BoxedClosingScope<H>>, Error> {
    if let Some(OwnerHook::StopFiberGroup(gid)) =
        host.owners_slice_mut()[state.owner].hooks.pop_front()
    {
        let wait = match host.stop_fiber_group_for_close(gid, state.owner) {
            Ok(w) => w,
            Err(err) => {
                host.closing_scopes_mut().insert(state.owner, state);
                return Err(err);
            }
        };
        if wait.is_some() {
            let owner = state.owner;
            let active = host.active_fiber_id();
            host.owners_slice_mut()[owner].close_waiter = Some(active);
            host.closing_scopes_mut().insert(owner, state);
            host.park_for_scope(ParkReason::OwnerHook { owner })?;
            return Ok(None);
        }
        return Ok(Some(state));
    }
    if state.phase == ClosePhase::Hooks {
        state.phase = ClosePhase::Children;
    } else {
        let owner = state.owner;
        if let Err(err) = host.close_extra_owner(owner) {
            host.closing_scopes_mut().insert(owner, state);
            return Err(err);
        }
        if !host.owners_slice()[owner].hooks.is_empty() {
            return Ok(Some(state));
        }
        if !host.owners_slice()[owner].children.is_empty()
            || host.owners_slice()[owner].watchers > 0
        {
            state.phase = ClosePhase::Children;
            return Ok(Some(state));
        }
        let exit_id = state_exit_cause_id(host, &state);
        let exit_dup = match exit_id {
            Some(id) => match host.scope_heap_mut().k_dup_cause_id(id) {
                Ok(d) => Some(d),
                Err(err) => {
                    host.closing_scopes_mut().insert(owner, state);
                    return Err(err);
                }
            },
            None => None,
        };
        let o = &mut host.owners_slice_mut()[owner];
        o.phase = OwnerPhase::Finalizing;
        o.exit_cause = exit_dup;
        state.remaining = mem::take(&mut o.finalizers);
        host.trace_snapshot_owner_fins(owner);
        let saved_mask = host.mask_depth();
        state.saved_mask = saved_mask;
        *host.mask_depth_mut() = saved_mask + 1;
        state.masked = true;
        state.phase = ClosePhase::Finalizers;
    }
    Ok(Some(state))
}

fn step_close_finalizer<H: ScopeCloseHost>(
    host: &mut H,
    mut state: BoxedClosingScope<H>,
) -> Result<Option<BoxedClosingScope<H>>, Error> {
    let Some(finalizer) = state.remaining.pop() else {
        let owner = state.owner;
        if let Err(err) = host.close_extra_owner(owner) {
            host.closing_scopes_mut().insert(owner, state);
            return Err(err);
        }
        let previous = state.previous;
        let outcome = state.outcome;
        let finalizer_failure = state.finalizer_failure;
        let elect_on_fail = state.elect_on_fail;
        if let Some(c) = state.exit_override {
            host.scope_heap_mut().k_drop_cause(c)?;
        }
        if state.masked {
            *host.mask_depth_mut() = state.saved_mask;
        }
        let (heap, owners) = host.heap_and_owners_mut();
        close_owner_sync(heap, owners, owner)?;
        *host.current_owner_mut() = previous;
        let resuming_unwind =
            matches!(outcome, ScopeOutcome::Failure(_)) || finalizer_failure.is_some();
        host.trace_retire_owner(owner, previous, resuming_unwind);
        complete_scope_outcome(host, outcome, finalizer_failure, elect_on_fail)?;
        return Ok(None);
    };
    host.trace_pop_finalizer(state.owner);
    match finalizer {
        Finalizer::CloseChildOwner(child_owner) => {
            if host.owners_slice()[child_owner].is_closed() {
                return Ok(Some(state));
            }
            close_child_owner_for_finalizer(host, child_owner, state)?;
            Ok(None)
        }
        Finalizer::ReleaseMemo {
            memo_id,
            layer_id,
            entry_owner,
        } => {
            if let Some(scope_owner) = host.release_memo_observer(memo_id, layer_id, entry_owner)
                && !host.owners_slice()[scope_owner].is_closed()
            {
                close_child_owner_for_finalizer(host, scope_owner, state)?;
                return Ok(None);
            }
            Ok(Some(state))
        }
        user_fin => {
            let exit_id = state_exit_cause_id(host, &state);
            let exit_cause = match exit_id {
                Some(id) => Some(host.scope_heap_mut().k_dup_cause_id(id)?),
                None => None,
            };
            let res =
                run_single_finalizer(host, user_fin, exit_cause.as_ref(), Some(state), None, None);
            if let Some(c) = exit_cause {
                host.scope_heap_mut().k_drop_cause(c)?;
            }
            res.map(|()| None)
        }
    }
}

fn close_child_owner_for_finalizer<H: ScopeCloseHost>(
    host: &mut H,
    child_owner: usize,
    state: BoxedClosingScope<H>,
) -> Result<(), Error> {
    let inherited_id = state_exit_cause_id(host, &state);
    let inherited_exit = match inherited_id {
        Some(id) => Some(host.scope_heap_mut().k_dup_cause_id(id)?),
        None => None,
    };
    let parent_owner = state.owner;
    begin_close_scope_with_override(
        host,
        child_owner,
        parent_owner,
        ScopeOutcome::ChildClose {
            parent: state,
            inherited_exit,
        },
        None,
        false,
    )
}
