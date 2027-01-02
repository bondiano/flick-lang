//! Shared `AcquireRelease`, `Bracket`, `Uninterruptible`, `CaptureExit`, and
//! `CatchDefect` execution and unwinding helpers across Reference and Engine VMs.

use std::fmt;

use flick_vm_core::{DefectSpec, Error};

use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scopes::{BracketOutcome, Finalizer};
use crate::value::{KernelCause, KernelValue};

/// Host abstraction implemented by Reference and Engine `Machine` types to share
/// resource bracket, uninterruptible mask, exit capture, and defect catch paths.
pub trait ResourceHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn rs_heap(&self) -> &Self::Heap;
    fn rs_heap_mut(&mut self) -> &mut Self::Heap;
    fn rs_current_owner(&self) -> usize;
    fn rs_owner_is_finalizing_or_closed(&self, owner: usize) -> bool;
    fn rs_push_owner_finalizer(&mut self, owner: usize, fin: Finalizer<Self::Val, Self::Id>);
    fn rs_snapshot_active_services(&mut self) -> Result<Vec<Self::Val>, Error>;

    fn rs_mask_depth(&self) -> usize;
    fn rs_set_mask_depth(&mut self, depth: usize);

    fn rs_take_pending(&mut self) -> Self::Val;
    fn rs_materialize_val(&mut self, val: Self::Val) -> Self::Val;
    fn rs_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn rs_store_value(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;

    fn rs_failure_ref(&self) -> Option<&Self::Cause>;
    fn rs_take_opt_failure(&mut self) -> Option<Self::Cause>;
    fn rs_clear_failure_elected(&mut self);
    fn rs_skip_interrupted_handler(&mut self) -> Result<bool, Error>;
    /// Fails the fiber when an interruption waits for the end of a mask.
    fn rs_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn rs_raise_defect(&mut self, spec: DefectSpec) -> Result<(), Error>;

    fn rs_await_acquire_register(
        &mut self,
        acquire: Self::Val,
        saved_mask: usize,
        owner: usize,
        release: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn rs_await_bracket_use(
        &mut self,
        acquire: Self::Val,
        saved_mask: usize,
        use_fn: Self::Val,
        release_fn: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn rs_await_uninterruptible(
        &mut self,
        task: Self::Val,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;

    fn rs_apply_bracket_release(
        &mut self,
        use_fn: Self::Val,
        resource: Self::Val,
        saved_resource: Self::Val,
        release_fn: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn rs_apply_bracket_finish(
        &mut self,
        release_fn: Self::Val,
        resource: Self::Val,
        outcome: BracketOutcome<Self::Val, Self::Cause>,
        saved_mask: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn rs_apply_catch_defect_handler(
        &mut self,
        handler: Self::Val,
        msg: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
}

/// Starts `AcquireRelease`, checking whether the current owner is still open.
pub fn start_acquire_release<H: ResourceHost>(
    host: &mut H,
    acquire: H::Val,
    release: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let owner = host.rs_current_owner();
    if host.rs_owner_is_finalizing_or_closed(owner) {
        let mut roots = Vec::new();
        acquire.push_roots(&mut roots);
        release.push_roots(&mut roots);
        host.rs_heap_mut().k_drop_values(roots)?;
        return host.rs_raise_defect(DefectSpec::arena_owner_closed());
    }
    let saved_mask = host.rs_mask_depth();
    host.rs_set_mask_depth(saved_mask + 1);
    host.rs_await_acquire_register(acquire, saved_mask, owner, release, binding)
}

/// Starts `Bracket` acquisition under an incremented interrupt mask.
pub fn start_bracket<H: ResourceHost>(
    host: &mut H,
    acquire: H::Val,
    use_fn: H::Val,
    release_fn: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let saved_mask = host.rs_mask_depth();
    host.rs_set_mask_depth(saved_mask + 1);
    host.rs_await_bracket_use(acquire, saved_mask, use_fn, release_fn, binding)
}

/// Starts `Uninterruptible` task execution under an incremented interrupt mask.
pub fn start_uninterruptible<H: ResourceHost>(
    host: &mut H,
    task: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let saved_mask = host.rs_mask_depth();
    host.rs_set_mask_depth(saved_mask + 1);
    host.rs_await_uninterruptible(task, saved_mask, binding)
}

/// Completes normal `AcquireRegister`: duplicates resource for finalizer registration
/// and delivers the resource to `binding`. An interruption that waited for the
/// end of the acquisition comes after both, so the resource is released.
pub fn deliver_acquire_register<H: ResourceHost>(
    host: &mut H,
    owner: usize,
    release: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.rs_take_pending();
    let value = host.rs_materialize_val(reg);
    let dup = match host.rs_heap_mut().k_dup(&value) {
        Ok(dup) => dup,
        Err(err) => {
            let mut roots = vec![value];
            release.push_roots(&mut roots);
            host.rs_heap_mut().k_drop_values(roots)?;
            return Err(err);
        }
    };
    let services = host.rs_snapshot_active_services()?;
    host.rs_push_owner_finalizer(
        owner,
        Finalizer::Release {
            value: dup,
            release_fn: release,
            services,
        },
    );
    host.rs_store_value(binding, value)?;
    host.rs_check_active_interrupt().map(drop)
}

/// Completes normal `BracketUse`: duplicates acquired resource and calls `use_fn(resource)`.
/// An interruption that waited for the end of the acquisition ends that call.
pub fn deliver_bracket_use<H: ResourceHost>(
    host: &mut H,
    use_fn: H::Val,
    release_fn: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.rs_take_pending();
    let resource = host.rs_materialize_val(reg);
    let saved = match host.rs_heap_mut().k_dup(&resource) {
        Ok(dup) => dup,
        Err(err) => {
            let mut roots = vec![resource];
            use_fn.push_roots(&mut roots);
            release_fn.push_roots(&mut roots);
            host.rs_heap_mut().k_drop_values(roots)?;
            return Err(err);
        }
    };
    host.rs_apply_bracket_release(use_fn, resource, saved, release_fn, binding)?;
    host.rs_check_active_interrupt().map(drop)
}

/// Completes normal `BracketRelease`: masks interrupts and calls `release_fn(resource)`.
pub fn deliver_bracket_release<H: ResourceHost>(
    host: &mut H,
    resource: H::Val,
    release_fn: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let value = host.rs_take_pending();
    let saved_mask = host.rs_mask_depth();
    host.rs_set_mask_depth(saved_mask + 1);
    host.rs_apply_bracket_finish(
        release_fn,
        resource,
        BracketOutcome::Success(value),
        saved_mask,
        binding,
    )
}

/// Completes normal `CaptureExit` destination: wraps returned value in `Exit.Success`.
pub fn deliver_capture_exit<H: ResourceHost>(
    host: &mut H,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.rs_take_pending();
    let value = host.rs_materialize_val(reg);
    let exit = host.rs_heap_mut().k_alloc_exit(true, value);
    host.rs_store_value(binding, exit)
}

/// Unwinds `CaptureExit`: captures failure cause unless an unmasked interrupt skips it.
pub fn unwind_capture_exit<H: ResourceHost>(
    host: &mut H,
    binding: H::Binding,
) -> Result<(), Error> {
    if host.rs_skip_interrupted_handler()? {
        return Ok(());
    }
    let cause = host.rs_take_opt_failure().expect("captured exit failure");
    host.rs_clear_failure_elected();
    let cause_val = host.rs_heap().k_cause_to_val(cause);
    let exit = host.rs_heap_mut().k_alloc_exit(false, cause_val);
    host.rs_store_value(binding, exit)
}

/// Unwinds `BracketRelease` after a body failure: masks interrupts and calls `release_fn(resource)`.
pub fn unwind_bracket_release<H: ResourceHost>(
    host: &mut H,
    resource: H::Val,
    release_fn: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let cause = host.rs_take_opt_failure().expect("bracket body failure");
    let saved_mask = host.rs_mask_depth();
    host.rs_set_mask_depth(saved_mask + 1);
    host.rs_apply_bracket_finish(
        release_fn,
        resource,
        BracketOutcome::Failure(cause),
        saved_mask,
        binding,
    )
}

/// Unwinds `CatchDefect`: invokes `handler(msg)` if the failure contains a `Die` defect.
pub fn unwind_catch_defect<H: ResourceHost>(
    host: &mut H,
    handler: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    match host.rs_skip_interrupted_handler() {
        Ok(false) => {}
        skipped => {
            host.rs_drop_val(handler)?;
            return skipped.map(|_| ());
        }
    }
    let defect_msg = host
        .rs_failure_ref()
        .map(|c| host.rs_heap().k_first_defect_message(c.object_id()))
        .transpose()?
        .flatten();
    if let Some(msg) = defect_msg {
        if let Some(cause) = host.rs_take_opt_failure() {
            host.rs_heap_mut().k_drop_cause(cause)?;
        }
        host.rs_clear_failure_elected();
        let msg_val = host.rs_heap_mut().k_alloc_string(msg);
        host.rs_apply_catch_defect_handler(handler, msg_val, binding)
    } else {
        host.rs_drop_val(handler)
    }
}
