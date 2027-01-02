//! Shared semantic kernel for the Flick VM (`flick-vm-reference` and
//! `flick-vm-engine`).
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.

#![forbid(unsafe_code)]
#![allow(
    clippy::many_single_char_names,
    reason = "VM semantic kernel algorithms use concise names matching the formal specs"
)]
#![allow(
    clippy::type_complexity,
    reason = "trait-parameterized kernel host signatures carry generic state containers directly"
)]

pub mod arena_blocks;
pub mod arenas;
pub mod async_ends;
pub mod async_types;
pub mod buffer_pools;
pub mod c_ffi;
pub mod cleanup;
pub mod continuations;
pub mod coords;
pub mod coords_done;
pub mod debug;
pub mod deferred;
pub mod evidence;
pub mod fiber_groups;
pub mod fiber_groups_stop;
pub mod fibers;
pub mod fibers_wake;
pub mod generators;
pub mod handlers;
pub mod impl_flat_heap;
pub mod impl_flat_heap_rt;
pub mod impl_ref_heap;
pub mod impl_ref_heap_cells;
pub mod impl_ref_heap_layers;
pub mod inherited;
pub mod kernel_heap;
pub mod kernel_heap_rt;
pub mod layer_build;
pub mod layer_context;
pub mod layer_merge;
pub mod layers;
pub mod lazy;
pub mod manual_scope;
pub mod observer;
pub mod plugins;
pub mod race;
pub mod reclaim;
pub mod recovery;
pub mod resources;
pub mod sandbox;
pub mod scalar_handlers;
pub mod scheduler;
pub mod scheduler_fibers;
pub mod scope_close;
pub mod scope_finalizers;
pub mod scopes;
pub mod signals;
pub mod unwind;
pub mod value;

pub use async_types::{
    AllMode, CachedCellState, CachedEntry, CoordKind, CoordState, DeferredOutcome, DeferredState,
    FiberGroupEntry, FiberGroupKind, FiberGroupState, FiberOutcome, FiberRecord, FiberWaitKind,
    FiberWaiter, FirstTurn, GeneratorRun, GeneratorSlot, LayerBuildTarget, MemoEntry,
    MemoEntryState, MemoMapState, MemoRestore, ParkReason, PendingHostTask, PendingPluginWait,
    PendingProvide, PendingProvideResult, Provider, SupervisorHook, TestClockAdvance, TimeoutKind,
    TimerAction, TimerEntry,
};
pub use evidence::OwnerEvidence;
pub use flick_vm_core::keyed_slab::{IdMap, KeyedSlab, StringMap};
pub use inherited::{HandlerPlace, InheritedFrom};
pub use kernel_heap::{KernelHeap, KernelReason};
pub use kernel_heap_rt::KernelRuntimeHeap;
pub use observer::{KernelObserver, NoopObserver};
pub use recovery::RecoveryState;
pub use sandbox::{
    FINALIZER_GRACE_FUEL, FINALIZER_GRACE_STACK, SandboxAbort, SandboxHost, SandboxRuntime,
    SavedHeapLimit, WALL_TIME_CHECK_MASK, sandbox_error_to_vm_error,
};
pub use scope_close::ScopeCloseHost;
pub use scopes::{
    BracketOutcome, ClosePhase, ClosingScopeState, Finalizer, OwnerHook, OwnerPhase, OwnerState,
    ScopeOutcome,
};
pub use value::{
    KernelCause, KernelContextOutcome, KernelExitData, KernelFrames, KernelLanguageExit,
    KernelLazyStep, KernelOutcome, KernelRegs, KernelSeqKind, KernelSeqNext, KernelValue,
};
