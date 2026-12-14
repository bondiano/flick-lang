//! Frame, compact register-value, global, loop, recovery, owner-evidence, and end types for the Engine.

use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::VecDeque;
use std::mem;

use flick_vm_core::{CellHandle, Error, LazyHandle, ObjectId, ObjectToken, Value, VarHandle};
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
    KernelValue, LayerBuildTarget as KLayerBuildTarget, MemoMapState as KMemoMapState,
    OwnerState as KOwnerState, ParkReason as KParkReason, PendingProvide as KPendingProvide,
    RecoveryState as KRecoveryState, ScopeOutcome as KScopeOutcome,
    SupervisorHook as KSupervisorHook, TestClockAdvance as KTestClockAdvance,
    TimerAction as KTimerAction, TimerEntry as KTimerEntry,
};
pub(super) use flick_vm_kernel::{MemoRestore, OwnerEvidence, PendingProvideResult, Provider};
use flick_vm_stdlib::cli::CliRunState;

use super::machine_try_fuse::UnitArmMemo;
use super::opcode::Immediate;
use super::opt_scalar_handlers::FoldedScalarArm;

#[derive(Default)]
pub(super) struct CapturedFrames {
    pub(super) frames: Vec<Frame>,
    pub(super) registers: Vec<RegVal>,
}

pub(super) type TransferNext = KTransferNext<CapturedFrames, RegVal, usize, LoopState>;
pub(super) type Discard = KDiscard<CapturedFrames, RegVal, usize, LoopState>;

pub(super) type InstalledOperation =
    KInstalledOperation<usize, RegVal, FoldedScalarArm, UnitArmMemo>;
pub(super) type Activation = KActivation<InstalledOperation, RegVal>;
pub(super) type Segment = KSegment<CapturedFrames, usize>;
pub(super) type CapturedContinuation = KCapturedContinuation<CapturedFrames, usize>;
pub(super) type CapturedSlot = KCapturedSlot<CapturedFrames, usize>;
pub(super) type InvocationEnd = KInvocationEnd<usize>;
pub(super) type Invocation = KInvocation<RegVal, usize>;

pub(super) type Finalizer = KFinalizer<RegVal>;
pub(super) type OwnerState = KOwnerState<RegVal>;
pub(super) type BracketOutcome = KBracketOutcome<RegVal>;
pub(super) type ScopeOutcome = KScopeOutcome<RegVal, usize, Discard>;
pub(super) type ClosingScopeState = KClosingScopeState<RegVal, usize, Discard>;
pub(super) type RecoveryState = KRecoveryState<usize>;
pub(super) type LayerBuildTarget = KLayerBuildTarget<usize>;
pub(super) type FiberContext =
    KernelFiberContext<RegVal, Frame, Discard, InstalledOperation, Vec<RegVal>>;
pub(super) type FiberOutcome = KFiberOutcome;
pub(super) type FiberWaitKind = KFiberWaitKind<usize>;
pub(super) type FiberWaiter = KFiberWaiter<usize>;
pub(super) type SupervisorHook = KSupervisorHook;
pub(super) type ParkReason = KParkReason<usize>;
pub(super) type FiberRecord = KFiberRecord<usize>;
pub(super) type TimerAction = KTimerAction<usize>;
pub(super) type TimerEntry = KTimerEntry<usize>;
pub(super) type TestClockAdvance = KTestClockAdvance<usize>;
pub(super) type FiberGroupState = KFiberGroupState<usize>;
pub(super) type DeferredState = KDeferredState<usize>;
pub(super) type CachedEntry = KCachedEntry;
pub(super) type CachedCellState = KCachedCellState;
pub(super) type AllMode = KAllMode;
pub(super) type CoordState = KCoordState<usize>;
pub(super) type GeneratorRun = KGeneratorRun<CapturedFrames, usize, usize>;
pub(super) type GeneratorSlot = KGeneratorSlot<CapturedFrames, usize, usize>;
pub(super) type PendingProvide = KPendingProvide<usize>;
pub(super) type MemoMapState = KMemoMapState<usize>;

/// Compact register value stored directly in the flat register stack (`#1819`).
///
/// - `Empty` replaces `Option<RegVal>` so vacant slots incur zero extra tag overhead.
/// - Hot scalars, heap `Object` tokens, and captureless `StaticClosure` values live
///   inline within 32 bytes (power-of-two stride, 2 slots per 64-byte cache line).
/// - Cold/large `Value` variants (`Aggregate`, handles) stay boxed in `Other`;
///   only `Value::Aggregate` requires ordinary admission or counted heap drops.
#[derive(Debug)]
pub(crate) enum RegVal {
    Empty,
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float(f64),
    Float32(f32),
    Object(ObjectToken),
    StaticClosure(usize),
    ReuseNull,
    Other(Box<Value>),
}

impl RegVal {
    #[inline]
    pub(crate) const fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    #[inline]
    pub(crate) const fn is_occupied(&self) -> bool {
        !self.is_empty()
    }

    #[inline]
    pub(crate) fn needs_admit(&self) -> bool {
        match self {
            Self::Object(_) | Self::ReuseNull => true,
            Self::Other(boxed) => matches!(boxed.as_ref(), Value::Aggregate { .. }),
            _ => false,
        }
    }

    #[inline]
    pub(crate) fn needs_heap_drop(&self) -> bool {
        match self {
            Self::Object(_) => true,
            Self::Other(boxed) => matches!(boxed.as_ref(), Value::Aggregate { .. }),
            _ => false,
        }
    }

    #[inline]
    pub(crate) const fn from_immediate(imm: Immediate) -> Self {
        match imm {
            Immediate::Unit => Self::Unit,
            Immediate::Bool(v) => Self::Bool(v),
            Immediate::Int(v) => Self::Int(v),
            Immediate::Int8(v) => Self::Int8(v),
            Immediate::Int16(v) => Self::Int16(v),
            Immediate::Int64(v) => Self::Int64(v),
            Immediate::UInt8(v) => Self::UInt8(v),
            Immediate::UInt16(v) => Self::UInt16(v),
            Immediate::UInt32(v) => Self::UInt32(v),
            Immediate::UInt64(v) => Self::UInt64(v),
            Immediate::Float(v) => Self::Float(v),
            Immediate::Float32(v) => Self::Float32(v),
        }
    }

    #[inline]
    pub(crate) fn from_value(val: Value) -> Self {
        match val {
            Value::Unit => Self::Unit,
            Value::Bool(v) => Self::Bool(v),
            Value::Int(v) => Self::Int(v),
            Value::Int8(v) => Self::Int8(v),
            Value::Int16(v) => Self::Int16(v),
            Value::Int64(v) => Self::Int64(v),
            Value::UInt8(v) => Self::UInt8(v),
            Value::UInt16(v) => Self::UInt16(v),
            Value::UInt32(v) => Self::UInt32(v),
            Value::UInt64(v) => Self::UInt64(v),
            Value::Float(v) => Self::Float(v),
            Value::Float32(v) => Self::Float32(v),
            Value::Object(tok) => Self::Object(tok),
            Value::ReuseNull => Self::ReuseNull,
            other => Self::Other(Box::new(other)),
        }
    }

    #[inline]
    pub(crate) fn into_non_closure_value(self) -> Value {
        match self {
            Self::Unit => Value::Unit,
            Self::Bool(v) => Value::Bool(v),
            Self::Int(v) => Value::Int(v),
            Self::Int8(v) => Value::Int8(v),
            Self::Int16(v) => Value::Int16(v),
            Self::Int64(v) => Value::Int64(v),
            Self::UInt8(v) => Value::UInt8(v),
            Self::UInt16(v) => Value::UInt16(v),
            Self::UInt32(v) => Value::UInt32(v),
            Self::UInt64(v) => Value::UInt64(v),
            Self::Float(v) => Value::Float(v),
            Self::Float32(v) => Value::Float32(v),
            Self::Object(tok) => Value::Object(tok),
            Self::ReuseNull => Value::ReuseNull,
            Self::Other(boxed) => *boxed,
            Self::Empty | Self::StaticClosure(_) => {
                unreachable!("expected non-closure occupied RegVal")
            }
        }
    }

    #[inline]
    pub(crate) fn value_rep(&self) -> Result<Value, Error> {
        match self {
            Self::Unit => Ok(Value::Unit),
            Self::Bool(v) => Ok(Value::Bool(*v)),
            Self::Int(v) => Ok(Value::Int(*v)),
            Self::Int8(v) => Ok(Value::Int8(*v)),
            Self::Int16(v) => Ok(Value::Int16(*v)),
            Self::Int64(v) => Ok(Value::Int64(*v)),
            Self::UInt8(v) => Ok(Value::UInt8(*v)),
            Self::UInt16(v) => Ok(Value::UInt16(*v)),
            Self::UInt32(v) => Ok(Value::UInt32(*v)),
            Self::UInt64(v) => Ok(Value::UInt64(*v)),
            Self::Float(v) => Ok(Value::Float(*v)),
            Self::Float32(v) => Ok(Value::Float32(*v)),
            Self::Object(tok) => Ok(Value::Object(ObjectToken::from_raw(tok.id()))),
            Self::ReuseNull => Ok(Value::ReuseNull),
            Self::Other(boxed) => Ok(boxed.representation()),
            Self::StaticClosure(_) => Err(Error::ExpectedObject),
            Self::Empty => Err(Error::NoToken(0)),
        }
    }

    #[inline]
    pub(crate) fn clone_rep(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Unit => Self::Unit,
            Self::Bool(v) => Self::Bool(*v),
            Self::Int(v) => Self::Int(*v),
            Self::Int8(v) => Self::Int8(*v),
            Self::Int16(v) => Self::Int16(*v),
            Self::Int64(v) => Self::Int64(*v),
            Self::UInt8(v) => Self::UInt8(*v),
            Self::UInt16(v) => Self::UInt16(*v),
            Self::UInt32(v) => Self::UInt32(*v),
            Self::UInt64(v) => Self::UInt64(*v),
            Self::Float(v) => Self::Float(*v),
            Self::Float32(v) => Self::Float32(*v),
            Self::Object(tok) => Self::Object(ObjectToken::from_raw(tok.id())),
            Self::StaticClosure(code) => Self::StaticClosure(*code),
            Self::ReuseNull => Self::ReuseNull,
            Self::Other(boxed) => Self::Other(Box::new(boxed.representation())),
        }
    }

    #[inline]
    pub(crate) const fn object_id(&self) -> Option<ObjectId> {
        match self {
            Self::Object(tok) => Some(tok.id()),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn as_var(&self) -> Result<VarHandle, Error> {
        match self {
            Self::Other(boxed) => match boxed.as_ref() {
                Value::Var(handle) => Ok(VarHandle::from_raw(handle.id(), handle.execution())),
                _ => Err(Error::ExpectedVar),
            },
            Self::StaticClosure(_) => Err(Error::ExpectedObject),
            Self::Empty => Err(Error::NoToken(0)),
            _ => Err(Error::ExpectedVar),
        }
    }
}

pub(crate) enum GlobalState {
    Empty,
    Initializing,
    Ready(RegVal),
}

pub(super) struct LoopState {
    pub(super) id: usize,
    pub(super) code: usize,
    pub(super) args: Vec<RegVal>,
    pub(super) dst: usize,
}

impl KernelValue for RegVal {
    #[inline]
    fn unit() -> Self {
        Self::Unit
    }

    #[inline]
    fn from_bool(b: bool) -> Self {
        Self::Bool(b)
    }

    #[inline]
    fn from_int(n: i32) -> Self {
        Self::Int(n)
    }

    #[inline]
    fn from_float(f: f64) -> Self {
        Self::Float(f)
    }

    #[inline]
    fn reuse_null() -> Self {
        Self::ReuseNull
    }

    #[inline]
    fn from_value(value: Value) -> Self {
        Self::from_value(value)
    }

    #[inline]
    fn try_as_value_rep(&self) -> Option<Value> {
        self.value_rep().ok()
    }

    #[inline]
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    #[inline]
    fn as_int(&self) -> Option<i32> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    #[inline]
    fn as_object_id(&self) -> Option<ObjectId> {
        self.object_id()
    }

    #[inline]
    fn needs_heap_drop(&self) -> bool {
        self.needs_heap_drop()
    }

    #[inline]
    fn clone_rep(&self) -> Self {
        self.clone_rep()
    }

    #[inline]
    fn push_roots(self, roots: &mut Vec<Value>) {
        if self.needs_heap_drop() {
            roots.push(self.into_non_closure_value());
        }
    }
}

/// Cold/large frame completion actions stored behind [`End::Cold`] to keep
/// [`End`] (`<= 24` B) and [`Frame`] (`<= 96` B) compact on every hot call.
pub(super) enum ColdEnd {
    Modify {
        cell: CellHandle,
        dst: usize,
    },
    Loop(LoopState),
    GenerateStrict {
        items: Vec<Value>,
        remaining: Option<usize>,
        dst: usize,
    },
    LazyComplete {
        lazy: LazyHandle,
        dst: usize,
    },
    Try {
        selector: RegVal,
        dst: usize,
    },
    CatchDefect {
        handler: RegVal,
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
        release: RegVal,
        dst: usize,
    },
    BracketUse {
        use_fn: RegVal,
        release_fn: RegVal,
        dst: usize,
    },
    BracketRelease {
        resource: Value,
        release_fn: RegVal,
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
        finalizer: RegVal,
        dst: usize,
    },
    EnsuringDone {
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    },
    OnExitDecide {
        interruptible: bool,
        decide: RegVal,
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
        handler: RegVal,
        dst: usize,
    },
    ProvideContext {
        context: Value,
        dst: usize,
    },
    WithServices {
        services: Vec<Value>,
        next: Box<End>,
    },
    RestoreFiberRef {
        key: String,
        previous: Option<Value>,
        dst: usize,
    },
    RestoreOwnerEvidence {
        previous: usize,
        evidence: Option<OwnerEvidence>,
        dst: usize,
    },
    RestoreEnvRefs {
        previous: BTreeMap<String, Value>,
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
        prev_memo: Option<Value>,
        memo_entry: Option<(usize, ObjectId)>,
        or_die: bool,
        target: LayerBuildTarget,
    },
    #[cfg(not(target_arch = "wasm32"))]
    NativeCallback {
        req_id: u64,
        remaining_args: VecDeque<Value>,
    },
}

pub(super) enum End {
    Top,
    Store(usize),
    StoreMulti { dsts: [u32; 4], len: u8 },
    Global { id: usize, dst: usize },
    CliStep { state: Box<CliRunState>, dst: usize },
    FunctionBoundary { dst: usize },
    GeneratorStep { gen_id: usize, dst: usize },
    CaptureExit { dst: usize },
    RecoverySelection { id: usize },
    RecoveryHelper { id: usize, dst: usize },
    Handle { activation: usize, dst: usize },
    Discontinue { cont_id: usize, dst: usize },
    Invocation(usize),
    LayerRun { provider: usize, dst: usize },
    ClosingScope { state: Box<ClosingScopeState> },
    RestoreOwner { previous: usize, dst: usize },
    OrDie { dst: usize },
    TimedFinish { start_ns: u64, dst: usize },
    CachedComplete { cell_id: usize, next: Box<End> },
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

/// Sparse frame-owned resources allocated only when a frame creates `let mut`
/// vars, opens iterators, or runs inside a recovery helper.
#[derive(Default)]
pub(super) struct FrameExtras {
    pub(super) vars: Vec<Value>,
    pub(super) iterators: Vec<Value>,
    pub(super) recovery_id: Option<usize>,
}

pub(super) struct Frame {
    pub(super) code: usize,
    pub(super) pc: usize,
    pub(super) base: usize,
    pub(super) extras: Option<Box<FrameExtras>>,
    pub(super) evidence: Option<OwnerEvidence>,
    pub(super) end: End,
}

impl Frame {
    #[inline]
    pub(super) fn new(code: usize, base: usize, evidence: Option<OwnerEvidence>, end: End) -> Self {
        Self {
            code,
            pc: 0,
            base,
            extras: None,
            evidence,
            end,
        }
    }

    #[inline]
    pub(super) fn with_recovery(
        code: usize,
        base: usize,
        recovery_id: Option<usize>,
        evidence: Option<OwnerEvidence>,
        end: End,
    ) -> Self {
        let extras = recovery_id.map(|id| {
            Box::new(FrameExtras {
                vars: Vec::new(),
                iterators: Vec::new(),
                recovery_id: Some(id),
            })
        });
        Self {
            code,
            pc: 0,
            base,
            extras,
            evidence,
            end,
        }
    }

    #[inline]
    pub(super) fn recovery_id(&self) -> Option<usize> {
        self.extras.as_deref().and_then(|e| e.recovery_id)
    }

    #[inline]
    pub(super) fn has_resources(&self) -> bool {
        self.extras
            .as_deref()
            .is_some_and(|e| !e.vars.is_empty() || !e.iterators.is_empty())
    }

    #[inline]
    pub(super) fn has_tail_blockers(&self) -> bool {
        self.extras.as_deref().is_some_and(|e| {
            !e.vars.is_empty() || !e.iterators.is_empty() || e.recovery_id.is_some()
        })
    }

    #[inline]
    pub(super) fn push_var(&mut self, root: Value) {
        self.extras
            .get_or_insert_with(|| Box::new(FrameExtras::default()))
            .vars
            .push(root);
    }

    #[inline]
    pub(super) fn push_iterator(&mut self, root: Value) {
        self.extras
            .get_or_insert_with(|| Box::new(FrameExtras::default()))
            .iterators
            .push(root);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MainStage {
    Root { main: usize },
    RootValue { main: usize },
    Function,
    Task,
    Done,
}

const _: () = assert!(
    mem::size_of::<RegVal>() <= 32,
    "RegVal size regressed above 32 bytes"
);
const _: () = assert!(
    mem::size_of::<End>() <= 24,
    "End enum size regressed above 24 bytes"
);
const _: () = assert!(
    mem::size_of::<Frame>() <= 96,
    "Frame size regressed above 96 bytes"
);
