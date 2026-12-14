//! Frame, compact register-value, global, loop, recovery, owner-evidence, and end types for the Engine.

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::VecDeque;

pub(super) use super::machine_frame::{Frame, MainStage};
use flick_vm_core::flat::{FlatCause, FlatId, FlatVal};
use flick_vm_kernel::fibers::FiberContext as KernelFiberContext;
use flick_vm_kernel::handlers::{
    Activation as KActivation, CapturedContinuation as KCapturedContinuation,
    CapturedSlot as KCapturedSlot, InstalledOperation as KInstalledOperation,
    Invocation as KInvocation, InvocationEnd as KInvocationEnd, Segment as KSegment,
};
pub(super) use flick_vm_kernel::handlers::{CachedHandlerHit, PerformLookup};
pub(super) use flick_vm_kernel::unwind::{Discard as KDiscard, TransferNext as KTransferNext};
use flick_vm_kernel::{
    AllMode as KAllMode, BracketOutcome as KBracketOutcome, CachedCellState as KCachedCellState,
    CachedEntry as KCachedEntry, ClosingScopeState as KClosingScopeState,
    CoordState as KCoordState, DeferredState as KDeferredState,
    FiberGroupState as KFiberGroupState, FiberOutcome as KFiberOutcome,
    FiberRecord as KFiberRecord, FiberWaitKind as KFiberWaitKind, FiberWaiter as KFiberWaiter,
    Finalizer as KFinalizer, GeneratorRun as KGeneratorRun, GeneratorSlot as KGeneratorSlot,
    LayerBuildTarget as KLayerBuildTarget, MemoMapState as KMemoMapState,
    OwnerState as KOwnerState, ParkReason as KParkReason, PendingProvide as KPendingProvide,
    RecoveryState as KRecoveryState, ScopeOutcome as KScopeOutcome,
    SupervisorHook as KSupervisorHook, TestClockAdvance as KTestClockAdvance,
    TimerAction as KTimerAction, TimerEntry as KTimerEntry,
};
pub(super) use flick_vm_kernel::{MemoRestore, OwnerEvidence};
use flick_vm_stdlib::cli::CliRunState;
use flick_vm_stdlib::{FlatListCbState, FlatListSortState};

use super::machine_try_fuse::UnitArmMemo;
use super::opt_scalar_handlers::FoldedScalarArm;

#[derive(Default)]
pub(super) struct CapturedFrames {
    pub(super) frames: Vec<Frame>,
    pub(super) registers: Vec<FlatVal>,
}

pub(super) type TransferNext = KTransferNext<CapturedFrames, FlatVal, usize, LoopState, FlatCause>;
pub(super) type Discard = KDiscard<CapturedFrames, FlatVal, usize, LoopState, FlatCause>;

pub(super) type InstalledOperation =
    KInstalledOperation<usize, FlatVal, FoldedScalarArm, UnitArmMemo>;
pub(super) type Activation = KActivation<InstalledOperation, FlatVal>;
pub(super) type Segment = KSegment<CapturedFrames, usize>;
pub(super) type CapturedContinuation = KCapturedContinuation<CapturedFrames, usize>;
pub(super) type CapturedSlot = KCapturedSlot<CapturedFrames, usize>;
pub(super) type InvocationEnd = KInvocationEnd<usize>;
pub(super) type Invocation = KInvocation<FlatVal, usize>;

pub(super) type Finalizer = KFinalizer<FlatVal, FlatId>;
pub(super) type OwnerState = KOwnerState<FlatVal, FlatCause, FlatId>;
pub(super) type BracketOutcome = KBracketOutcome<FlatVal, FlatCause>;
pub(super) type ScopeOutcome = KScopeOutcome<FlatVal, usize, Discard, FlatCause, FlatId>;
pub(super) type ClosingScopeState = KClosingScopeState<FlatVal, usize, Discard, FlatCause, FlatId>;
pub(super) type RecoveryState = KRecoveryState<usize, FlatCause>;
pub(super) type LayerBuildTarget = KLayerBuildTarget<usize>;
pub(super) type FiberContext =
    KernelFiberContext<FlatVal, Frame, Discard, InstalledOperation, Vec<FlatVal>, FlatCause>;
pub(super) type FiberOutcome = KFiberOutcome<FlatVal, FlatCause>;
pub(super) type FiberWaitKind = KFiberWaitKind<usize>;
pub(super) type FiberWaiter = KFiberWaiter<usize>;
pub(super) type SupervisorHook = KSupervisorHook<FlatVal>;
pub(super) type ParkReason = KParkReason<usize, FlatId>;
pub(super) type FiberRecord = KFiberRecord<usize, FlatVal, FlatCause, FlatId>;
pub(super) type TimerAction = KTimerAction<usize>;
pub(super) type TimerEntry = KTimerEntry<usize>;
pub(super) type TestClockAdvance = KTestClockAdvance<usize>;
pub(super) type FiberGroupState = KFiberGroupState<usize, FlatVal, FlatCause>;
pub(super) type DeferredState = KDeferredState<usize, FlatVal>;
pub(super) type CachedEntry = KCachedEntry<FlatVal>;
pub(super) type CachedCellState = KCachedCellState<FlatVal>;
pub(super) type AllMode = KAllMode;
pub(super) type CoordState = KCoordState<usize, FlatVal, FlatCause>;
pub(super) type GeneratorRun = KGeneratorRun<CapturedFrames, usize, usize, FlatVal>;
pub(super) type GeneratorSlot = KGeneratorSlot<CapturedFrames, usize, usize, FlatVal>;
pub(super) type PendingProvide = KPendingProvide<usize, FlatVal>;
pub(super) type MemoMapState = KMemoMapState<usize, FlatVal, FlatCause, FlatId>;
pub(super) type Provider = flick_vm_kernel::Provider<FlatVal>;
pub(super) type PendingProvideResult = flick_vm_kernel::PendingProvideResult<FlatVal, FlatCause>;
pub(crate) type RegVal = FlatVal;

pub(crate) enum GlobalState {
    Empty,
    Initializing,
    Ready(FlatVal),
}

pub(super) struct LoopState {
    pub(super) id: usize,
    pub(super) code: usize,
    pub(super) args: Vec<FlatVal>,
    pub(super) dst: usize,
}

/// Cold/large frame completion actions stored behind [`End::Cold`] to keep
/// [`End`] (`<= 24` B) and [`Frame`] (`<= 96` B) compact on every hot call.
pub(super) enum ColdEnd {
    Modify {
        cell_id: FlatId,
        cell_val: FlatVal,
        dst: usize,
    },
    Loop(LoopState),
    GenerateStrict {
        items: Vec<FlatVal>,
        remaining: Option<usize>,
        dst: usize,
    },
    LazyComplete {
        lazy_id: FlatId,
        lazy_exec: usize,
        dst: usize,
    },
    Try {
        selector: FlatVal,
        dst: usize,
    },
    CatchDefect {
        handler: FlatVal,
        dst: usize,
    },
    RecoveryBody {
        dst: usize,
        owner: usize,
        evidence: Option<OwnerEvidence>,
    },
    CloseScope {
        owner: usize,
        previous: usize,
        dst: Option<usize>,
    },
    AcquireRegister {
        owner: usize,
        release: FlatVal,
        dst: usize,
    },
    BracketUse {
        use_fn: FlatVal,
        release_fn: FlatVal,
        dst: usize,
    },
    BracketRelease {
        resource: FlatVal,
        release_fn: FlatVal,
        dst: usize,
    },
    BracketFinish {
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    },
    RestoreMask {
        saved_mask: usize,
        check_on_exit: bool,
        next: Box<End>,
    },
    DiscardCleanupDone {
        saved_mask: usize,
        masked: bool,
        paused: Box<Discard>,
    },
    OnExitDiscardRunFin {
        saved_mask: usize,
        masked: bool,
        paused: Box<Discard>,
    },
    EnsuringFinish {
        finalizer: FlatVal,
        dst: usize,
    },
    EnsuringDone {
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    },
    OnExitDecide {
        interruptible: bool,
        decide: FlatVal,
        dst: usize,
    },
    OnExitRunFin {
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    },
    OnExitFinish {
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    },
    CatchCause {
        handler: FlatVal,
        dst: usize,
    },
    ProvideContext {
        context: FlatVal,
        dst: usize,
    },
    WithServices {
        services: Vec<FlatVal>,
        next: Box<End>,
    },
    RestoreFiberRef {
        key: String,
        previous: Option<FlatVal>,
        dst: usize,
    },
    RestoreOwnerEvidence {
        previous: usize,
        evidence: Option<OwnerEvidence>,
        dst: usize,
    },
    RestoreEnvRefs {
        previous: BTreeMap<String, FlatVal>,
        dst: usize,
    },
    RestoreRandom {
        previous: Option<usize>,
        rng_id: usize,
        dst: usize,
    },
    LayerBuildFinish {
        inner_owner: usize,
        parent_scope: usize,
        prev_owner: usize,
        prev_ev: Option<OwnerEvidence>,
        prev_memo: Option<FlatVal>,
        memo_entry: Option<(usize, FlatId)>,
        or_die: bool,
        target: LayerBuildTarget,
    },
    #[cfg(not(target_arch = "wasm32"))]
    NativeCallback {
        req_id: u64,
        remaining_args: VecDeque<FlatVal>,
    },
}

pub(super) enum End {
    Top,
    Store(usize),
    StoreMulti {
        dsts: [u32; 4],
        len: u8,
    },
    Global {
        id: usize,
        dst: usize,
    },
    CliStep {
        state: Box<CliRunState>,
        dst: usize,
    },
    ListSort {
        state: Box<FlatListSortState>,
        dst: usize,
    },
    ListCb {
        state: Box<FlatListCbState>,
        dst: usize,
    },
    FunctionBoundary {
        dst: usize,
    },
    GeneratorStep {
        gen_id: usize,
        dst: usize,
    },
    CaptureExit {
        dst: usize,
    },
    RecoverySelection {
        id: usize,
    },
    RecoveryHelper {
        id: usize,
        dst: usize,
    },
    Handle {
        activation: usize,
        dst: usize,
    },
    Discontinue {
        cont_id: usize,
        dst: usize,
    },
    Invocation(usize),
    LayerRun {
        provider: usize,
        dst: usize,
    },
    ClosingScope {
        state: Box<ClosingScopeState>,
    },
    RestoreOwner {
        previous: usize,
        dst: usize,
    },
    OrDie {
        dst: usize,
    },
    TimedFinish {
        start_ns: u64,
        dst: usize,
    },
    CachedComplete {
        cell_id: usize,
        next: Box<End>,
    },
    DiscardFinalizer,
    Cold(Box<ColdEnd>),
}

impl End {
    #[inline]
    pub(super) fn cold(cold: ColdEnd) -> Self {
        Self::Cold(Box::new(cold))
    }

    #[inline]
    pub(super) fn store_multi(slots: &[usize]) -> Self {
        debug_assert!(slots.len() <= 4);
        let mut dsts = [0u32; 4];
        for (dst, &slot) in dsts.iter_mut().zip(slots) {
            *dst = u32::try_from(slot).expect("register slot fits u32");
        }
        Self::StoreMulti {
            dsts,
            len: u8::try_from(slots.len()).expect("multi-return arity fits u8"),
        }
    }
}
