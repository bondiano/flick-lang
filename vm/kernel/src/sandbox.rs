//! Sandbox capability enforcement, resource limit metering, and LIFO finalizer
//! unwinding shared across Reference and Engine VMs.

use std::fmt;
use std::mem;

use flick_core::ir::memory::ForeignCallSpec;
use flick_vm_core::Error;
use flick_vm_core::sandbox::{
    Capability, CapabilityDeniedError, CapabilitySet, LimitKind, SandboxConfig, WallDeadline,
    required_capability_for_foreign_call,
};

use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::observer::KernelObserver;
use crate::value::{KernelCause, KernelValue};

/// Bounded fuel granted while running LIFO scope finalizers after a resource
/// limit fires, so cleanup finalizers execute while adversarial finalizers
/// remain bounded.
pub const FINALIZER_GRACE_FUEL: u64 = 16_384;

/// Additional stack-frame headroom granted while running LIFO scope finalizers
/// after `max_stack_depth` or another limit fires.
pub const FINALIZER_GRACE_STACK: usize = 64;

/// Check wall-clock deadlines every 64 VM steps (cheap bitwise mask).
pub const WALL_TIME_CHECK_MASK: u64 = 63;

/// Reason a sandboxed execution entered bounded LIFO finalization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SandboxAbort {
    Limit(LimitKind),
    CapabilityDenied {
        capability: Capability,
        binding: String,
    },
    /// The original call error survives any attempts to close a trapped instance.
    #[cfg(feature = "vm-plugins")]
    Plugin(String),
    Abandoned,
}

impl SandboxAbort {
    /// Converts this sandbox abort reason into its external [`Error`].
    pub fn into_error(self) -> Error {
        match self {
            Self::Limit(kind) => Error::LimitExceeded(kind),
            Self::CapabilityDenied {
                capability,
                binding,
            } => Error::CapabilityDenied {
                capability,
                binding,
            },
            #[cfg(feature = "vm-plugins")]
            Self::Plugin(message) => Error::Plugin(message),
            Self::Abandoned => Error::OutOfFuel,
        }
    }
}

/// Prior heap byte limit saved when installing a sandboxed byte ceiling.
#[derive(Default)]
pub enum SavedHeapLimit {
    #[default]
    Unchanged,
    Restore(Option<usize>),
}

/// Shared runtime sandbox configuration, limit tracking, and abort latch.
pub struct SandboxRuntime {
    pub capabilities: CapabilitySet,
    pub fuel_limited: bool,
    pub max_stack_depth: Option<usize>,
    pub wall_deadline: Option<WallDeadline>,
    pub step_counter: u64,
    pub abort: Option<SandboxAbort>,
    pub saved_heap_limit: SavedHeapLimit,
}

impl SandboxRuntime {
    /// Whether the run bounds its fuel, stack, wall time or heap: work moved
    /// to another VM would escape those bounds.
    pub const fn bounds_work(&self) -> bool {
        self.fuel_limited
            || self.max_stack_depth.is_some()
            || self.wall_deadline.is_some()
            || matches!(self.saved_heap_limit, SavedHeapLimit::Restore(_))
    }
}

impl Default for SandboxRuntime {
    fn default() -> Self {
        Self {
            capabilities: CapabilitySet::all(),
            fuel_limited: false,
            max_stack_depth: None,
            wall_deadline: None,
            step_counter: 0,
            abort: None,
            saved_heap_limit: SavedHeapLimit::Unchanged,
        }
    }
}

/// Converts a static capability check error into [`Error::CapabilityDenied`].
pub fn sandbox_error_to_vm_error(err: CapabilityDeniedError) -> Error {
    Error::CapabilityDenied {
        capability: err.capability,
        binding: err.binding,
    }
}

/// Host interface through which Reference and Engine machines share sandbox
/// configuration, metering checks, and unwind initiation.
pub trait SandboxHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Observer: KernelObserver;

    fn sandbox_ref(&self) -> &SandboxRuntime;
    fn sandbox_mut(&mut self) -> &mut SandboxRuntime;
    fn frame_depth(&self) -> usize;
    fn sandbox_heap(&self) -> &Self::Heap;
    fn sandbox_heap_mut(&mut self) -> &mut Self::Heap;
    fn sandbox_fuel_mut(&mut self) -> &mut u64;

    /// Clears pending fiber park state on the active fiber when aborting.
    fn clear_active_fiber_parked(&mut self);

    /// Releases staged operands and drops any pending/pending-handler values.
    fn release_pending_on_sandbox_abort(&mut self) -> Result<(), Error>;

    /// Replaces the current raised/elected failure with `cause`, returning any
    /// prior cause to drop.
    fn replace_failure_for_sandbox_abort(&mut self, cause: Self::Cause) -> Option<Self::Cause>;

    /// Marks the failure as elected so unwinding starts immediately.
    fn mark_failure_elected_for_abort(&mut self);

    /// Synchronizes any fast-loop attention mask after sandbox state changes.
    fn sync_sandbox_attention(&mut self) {}
}

/// Installs capability, fuel, stack, wall-clock, and heap limits from `config`.
pub fn configure_sandbox<H: SandboxHost>(host: &mut H, config: &SandboxConfig) {
    {
        let sb = host.sandbox_mut();
        sb.capabilities = config.capabilities;
        sb.max_stack_depth = config.limits.max_stack_depth;
        sb.wall_deadline = config.limits.start_wall_deadline();
        sb.step_counter = 0;
        sb.abort = None;
        if config.limits.fuel.is_some() {
            sb.fuel_limited = true;
        }
    }
    if let Some(fuel) = config.limits.fuel {
        *host.sandbox_fuel_mut() = fuel;
    }
    if config.limits.heap_bytes.is_some() {
        let prev = host.sandbox_heap().k_byte_limit();
        host.sandbox_mut().saved_heap_limit = SavedHeapLimit::Restore(prev);
        host.sandbox_heap_mut()
            .k_set_byte_limit(config.limits.heap_bytes);
    }
    host.sync_sandbox_attention();
}

/// Restores the heap byte limit saved when entering [`configure_sandbox`].
pub fn restore_heap_limit<H: SandboxHost>(host: &mut H) {
    if let SavedHeapLimit::Restore(prev) = mem::replace(
        &mut host.sandbox_mut().saved_heap_limit,
        SavedHeapLimit::Unchanged,
    ) {
        host.sandbox_heap_mut().k_set_byte_limit(prev);
    }
    host.sync_sandbox_attention();
}

/// Takes and clears the active sandbox abort, updating attention state.
pub fn take_sandbox_abort<H: SandboxHost>(host: &mut H) -> Option<SandboxAbort> {
    let abort = host.sandbox_mut().abort.take();
    if abort.is_some() {
        host.sync_sandbox_attention();
    }
    abort
}

/// Checks stack depth against `max_stack_depth` (with grace headroom while
/// running LIFO finalizers after an abort).
pub fn check_stack_depth<H: SandboxHost>(host: &H, added_frames: usize) -> Result<(), Error> {
    let sb = host.sandbox_ref();
    let Some(limit) = sb.max_stack_depth else {
        return Ok(());
    };
    let effective = if sb.abort.is_some() {
        limit.saturating_add(FINALIZER_GRACE_STACK)
    } else {
        limit
    };
    if host.frame_depth().saturating_add(added_frames) > effective {
        return Err(Error::LimitExceeded(LimitKind::StackDepth));
    }
    Ok(())
}

/// Enforces capability requirements for a bridged foreign/C call specification.
pub fn check_foreign_call_capability(
    capabilities: CapabilitySet,
    spec: &ForeignCallSpec,
) -> Result<(), Error> {
    if let Some((capability, binding)) = required_capability_for_foreign_call(spec)
        && !capabilities.contains(capability)
    {
        return Err(Error::CapabilityDenied {
            capability,
            binding,
        });
    }
    Ok(())
}

/// Enforces `Capability::Ffi` before loading or invoking native symbols.
pub fn check_ffi_capability(capabilities: CapabilitySet, binding: &str) -> Result<(), Error> {
    if !capabilities.contains(Capability::Ffi) {
        return Err(Error::CapabilityDenied {
            capability: Capability::Ffi,
            binding: binding.to_owned(),
        });
    }
    Ok(())
}

/// Checks heap byte cap and wall-clock deadline before executing a step.
/// Returns `Ok(true)` if a limit fired and sandbox unwind was initiated.
pub fn check_sandbox_pre_step<H: SandboxHost>(host: &mut H) -> Result<bool, Error> {
    if host.sandbox_ref().abort.is_some() {
        return Ok(false);
    }
    if host.sandbox_heap().k_is_byte_limit_exceeded() {
        begin_sandbox_unwind(host, SandboxAbort::Limit(LimitKind::HeapMemory))?;
        return Ok(true);
    }
    let expired = {
        let sb = host.sandbox_mut();
        if let Some(deadline) = &sb.wall_deadline {
            let check_now = (sb.step_counter & WALL_TIME_CHECK_MASK) == 0;
            sb.step_counter = sb.step_counter.wrapping_add(1);
            check_now && deadline.is_expired()
        } else {
            false
        }
    };
    if expired {
        begin_sandbox_unwind(host, SandboxAbort::Limit(LimitKind::WallTime))?;
        return Ok(true);
    }
    Ok(false)
}

/// Checks whether the just-executed step crossed the heap byte cap.
pub fn check_sandbox_post_step<H: SandboxHost>(host: &mut H) -> Result<(), Error> {
    if host.sandbox_ref().abort.is_none() && host.sandbox_heap().k_is_byte_limit_exceeded() {
        begin_sandbox_unwind(host, SandboxAbort::Limit(LimitKind::HeapMemory))?;
    }
    Ok(())
}

/// Intercepts sandbox violations and plugin faults for bounded LIFO unwinding.
pub fn handle_sandbox_step_result<H: SandboxHost>(
    host: &mut H,
    res: Result<(), Error>,
) -> Result<(), Error> {
    let Err(err) = res else {
        return check_sandbox_post_step(host);
    };
    if host.sandbox_ref().abort.is_some() {
        // A release can itself call the failed component. Unwind that
        // finalizer under the remaining grace budget, preserving the first fault.
        #[cfg(feature = "vm-plugins")]
        if matches!(err, Error::Plugin(_)) {
            return interrupt_for_abort(host);
        }
        return Err(take_sandbox_abort(host).map_or(err, SandboxAbort::into_error));
    }
    match err {
        #[cfg(feature = "vm-plugins")]
        Error::Plugin(message) => begin_sandbox_unwind(host, SandboxAbort::Plugin(message)),
        Error::LimitExceeded(kind) => begin_sandbox_unwind(host, SandboxAbort::Limit(kind)),
        Error::CapabilityDenied {
            capability,
            binding,
        } => begin_sandbox_unwind(
            host,
            SandboxAbort::CapabilityDenied {
                capability,
                binding,
            },
        ),
        Error::OutOfFuel if host.sandbox_ref().fuel_limited => {
            begin_sandbox_unwind(host, SandboxAbort::Limit(LimitKind::Fuel))
        }
        other => Err(other),
    }
}

/// Transitions the running execution into bounded LIFO finalizer unwinding for
/// `abort`.
pub fn begin_sandbox_unwind<H: SandboxHost>(
    host: &mut H,
    abort: SandboxAbort,
) -> Result<(), Error> {
    if host.sandbox_ref().abort.is_some() {
        return Err(abort.into_error());
    }
    host.sandbox_mut().abort = Some(abort);
    host.clear_active_fiber_parked();
    // Temporarily lift the heap cap so LIFO scope finalizers can allocate
    // cleanup values/messages; `restore_heap_limit` restores it on exit.
    host.sandbox_heap_mut().k_clear_byte_limit_exceeded();
    host.sandbox_heap_mut().k_set_byte_limit(None);
    *host.sandbox_fuel_mut() = FINALIZER_GRACE_FUEL;
    interrupt_for_abort(host)
}

fn interrupt_for_abort<H: SandboxHost>(host: &mut H) -> Result<(), Error> {
    host.release_pending_on_sandbox_abort()?;
    let mut fuel = *host.sandbox_fuel_mut();
    let cause_res = host
        .sandbox_heap_mut()
        .k_cause(&[KernelReason::Interrupt { fiber_id: None }], &mut fuel);
    *host.sandbox_fuel_mut() = fuel;
    let cause = cause_res?;
    if let Some(prev) = host.replace_failure_for_sandbox_abort(cause) {
        host.sandbox_heap_mut().k_drop_cause(prev)?;
    }
    host.mark_failure_elected_for_abort();
    host.sync_sandbox_attention();
    Ok(())
}
