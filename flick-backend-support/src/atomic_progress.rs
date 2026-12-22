//! Per-operation atomic progress guarantees and preflight checks per backend
//! profile (`#1291`).
//!
//! Truthfully distinguishes:
//! - semantic atomicity vs preemptive hardware lock-free progress,
//! - conditional progress (where allocation, GC safepoints, or arbitrary caller
//!   retry callbacks enter the cost model — never inheriting unconditional
//!   lock-free guarantees),
//! - cooperative single-threaded execution (`flick/js`, `flick/vm`),
//! - unsupported profiles (`flick/wasm`).

mod preflight;

pub use preflight::{preflight, profile_report_json};

/// Target/runtime profile whose atomic progress guarantees are queried.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicProfile {
    /// Preemptive multi-threaded native Go (`flick/go`, `sync/atomic`).
    GoNative,
    /// Cooperative single-threaded JS runtime (`flick/js`).
    JsCooperative,
    /// Cooperative reference-counted VM (`flick/vm`).
    VmCooperative,
    /// Single-threaded Wasm component/WASI target without verified atomic publication (`flick/wasm`).
    WasmCore,
}

impl AtomicProfile {
    #[must_use]
    pub fn from_backend_id(id: &str) -> Option<Self> {
        match id {
            "flick/go" => Some(Self::GoNative),
            "flick/js" => Some(Self::JsCooperative),
            "flick/vm" => Some(Self::VmCooperative),
            "flick/wasm" => Some(Self::WasmCore),
            _ => None,
        }
    }

    #[must_use]
    pub const fn id(self) -> &'static str {
        match self {
            Self::GoNative => "flick/go",
            Self::JsCooperative => "flick/js",
            Self::VmCooperative => "flick/vm",
            Self::WasmCore => "flick/wasm",
        }
    }

    #[must_use]
    pub const fn execution_model(self) -> &'static str {
        match self {
            Self::GoNative => "preemptive-multithreaded-gc",
            Self::JsCooperative => "cooperative-single-threaded-gc",
            Self::VmCooperative => "cooperative-single-threaded-rc",
            Self::WasmCore => "single-threaded-wasm-no-atomic-publication",
        }
    }

    #[must_use]
    pub const fn required_descriptor_capabilities(self) -> &'static [&'static str] {
        match self {
            Self::GoNative => &[
                flick_ir::STORAGE_PUBLICATION_CAPABILITY,
                flick_ir::STORAGE_PUBLICATION_GC_STRATEGY,
                flick_ir::ATOMIC_PROGRESS_SCALAR_LOCK_FREE,
                flick_ir::ATOMIC_PROGRESS_SNAPSHOT_CONDITIONAL,
            ],
            Self::JsCooperative => &[
                flick_ir::STORAGE_PUBLICATION_CAPABILITY,
                flick_ir::STORAGE_PUBLICATION_GC_STRATEGY,
                flick_ir::ATOMIC_PROGRESS_COOPERATIVE,
            ],
            Self::VmCooperative => &[
                flick_ir::STORAGE_PUBLICATION_CAPABILITY,
                flick_ir::STORAGE_PUBLICATION_RC_STRATEGY,
                flick_ir::ATOMIC_PROGRESS_COOPERATIVE,
            ],
            Self::WasmCore => &[],
        }
    }
}

/// Atomic operation family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicOperation {
    ScalarLoad,
    ScalarStore,
    ScalarSwap,
    ScalarFetchAddSub,
    ScalarCompareExchange,
    SnapshotLoad,
    SnapshotStore,
    SnapshotSwap,
    SnapshotCompareExchange,
    SnapshotTryModify,
    SnapshotModifyRetry,
}

impl AtomicOperation {
    pub const ALL: [Self; 11] = [
        Self::ScalarLoad,
        Self::ScalarStore,
        Self::ScalarSwap,
        Self::ScalarFetchAddSub,
        Self::ScalarCompareExchange,
        Self::SnapshotLoad,
        Self::SnapshotStore,
        Self::SnapshotSwap,
        Self::SnapshotCompareExchange,
        Self::SnapshotTryModify,
        Self::SnapshotModifyRetry,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::ScalarLoad => "Atomic.load_field",
            Self::ScalarStore => "Atomic.store_field",
            Self::ScalarSwap => "Atomic.swap_field",
            Self::ScalarFetchAddSub => "Atomic.fetch_add_field/fetch_sub_field",
            Self::ScalarCompareExchange => "Atomic.compare_exchange_field/compare_and_set_field",
            Self::SnapshotLoad => "AtomicRef.load",
            Self::SnapshotStore => "AtomicRef.store/publish",
            Self::SnapshotSwap => "AtomicRef.swap",
            Self::SnapshotCompareExchange => "AtomicRef.compare_exchange/compare_and_set",
            Self::SnapshotTryModify => "AtomicRef.try_modify/try_update",
            Self::SnapshotModifyRetry => "AtomicRef.modify_retry/update_retry",
        }
    }

    #[must_use]
    pub const fn is_snapshot(self) -> bool {
        matches!(
            self,
            Self::SnapshotLoad
                | Self::SnapshotStore
                | Self::SnapshotSwap
                | Self::SnapshotCompareExchange
                | Self::SnapshotTryModify
                | Self::SnapshotModifyRetry
        )
    }
}

/// Physical value representation for an atomic operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicRepr {
    Bool,
    Int8,
    Int16,
    Int32,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    SnapshotPointer,
}

impl AtomicRepr {
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Int8 => "Int8",
            Self::Int16 => "Int16",
            Self::Int32 => "Int",
            Self::Int64 => "Int64",
            Self::UInt8 => "UInt8",
            Self::UInt16 => "UInt16",
            Self::UInt32 => "UInt32",
            Self::UInt64 => "UInt64",
            Self::SnapshotPointer => "Snapshot a",
        }
    }

    #[must_use]
    pub const fn width_bits(self) -> u16 {
        match self {
            Self::Bool | Self::Int8 | Self::UInt8 => 8,
            Self::Int16 | Self::UInt16 => 16,
            Self::Int32 | Self::UInt32 => 32,
            Self::Int64 | Self::UInt64 | Self::SnapshotPointer => 64,
        }
    }

    #[must_use]
    pub const fn alignment_bytes(self) -> u16 {
        match self {
            Self::Bool => 1,
            // Go packs 8/16-bit atomic integers inside 32-bit aligned `atomic.Int32`/`Uint32`.
            Self::Int8 | Self::Int16 | Self::Int32 | Self::UInt8 | Self::UInt16 | Self::UInt32 => 4,
            Self::Int64 | Self::UInt64 | Self::SnapshotPointer => 8,
        }
    }
}

/// Progress classification of an operation on a specific profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressGuarantee {
    /// Hardware lock-free progress across preemptive OS threads without locks.
    LockFree,
    /// Semantically atomic on a cooperative single-threaded scheduler (not preemptive lock-free).
    CooperativeAtomic,
    /// Semantically atomic via a blocking/mutex fallback.
    BlockingFallback,
    /// Progress depends on explicit external assumptions (allocator, GC safepoints, or caller callback).
    Conditional(&'static str),
    /// Operation is unsupported on this profile.
    Unsupported,
}

impl ProgressGuarantee {
    #[must_use]
    pub const fn kind_name(self) -> &'static str {
        match self {
            Self::LockFree => "lock-free",
            Self::CooperativeAtomic => "cooperative-atomic",
            Self::BlockingFallback => "blocking-fallback",
            Self::Conditional(_) => "conditional",
            Self::Unsupported => "unsupported",
        }
    }
}

/// Caller/build preflight requirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgressRequirement {
    /// Require semantic atomicity (any supported non-unsupported strategy).
    SemanticAtomic,
    /// Require unconditional hardware lock-free progress; fail preflight before execution otherwise.
    LockFreeStrict,
    /// Prefer lock-free progress, permitting a fallback only with an explicit caller-visible notice.
    LockFreeOrFallback,
}

/// Full machine-readable claim for one `(profile, operation, representation)` entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgressClaim {
    pub profile: AtomicProfile,
    pub operation: AtomicOperation,
    pub representation: AtomicRepr,
    pub width_bits: u16,
    pub alignment_bytes: u16,
    pub lowered_order: &'static str,
    pub semantic_atomicity: bool,
    pub progress: ProgressGuarantee,
    pub cost_factors: &'static [&'static str],
    pub assumptions: &'static [&'static str],
    pub evidence: &'static str,
}

/// Outcome of preflight progress verification before execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreflightOutcome {
    Satisfied(ProgressClaim),
    SatisfiedWithFallback {
        claim: ProgressClaim,
        notice: String,
    },
    Rejected {
        claim: ProgressClaim,
        reason: String,
    },
}

/// Computes the truthful progress claim for `(profile, operation, repr)`.
#[must_use]
pub fn claim_for(
    profile: AtomicProfile,
    operation: AtomicOperation,
    repr: AtomicRepr,
) -> ProgressClaim {
    let base = |semantic_atomicity, progress, cost_factors, assumptions, evidence| ProgressClaim {
        profile,
        operation,
        representation: repr,
        width_bits: repr.width_bits(),
        alignment_bytes: repr.alignment_bytes(),
        lowered_order: if semantic_atomicity { "SeqCst" } else { "none" },
        semantic_atomicity,
        progress,
        cost_factors,
        assumptions,
        evidence,
    };

    match profile {
        AtomicProfile::WasmCore => base(
            false,
            ProgressGuarantee::Unsupported,
            &[],
            &["profile omits storage.atomic and storage.publication capabilities"],
            "backends/wasm/src/component.rs",
        ),
        AtomicProfile::JsCooperative => base(
            true,
            ProgressGuarantee::CooperativeAtomic,
            if operation.is_snapshot() {
                &["js-heap-snapshot-allocation", "v8-gc-rooting"]
            } else {
                &["single-threaded-event-loop-step"]
            },
            &["cooperative single-threaded execution; no hardware multi-core lock-free claim"],
            "runtime/src/core/atomic.ts, runtime/src/core/atomic_ref.ts",
        ),
        AtomicProfile::VmCooperative => base(
            true,
            ProgressGuarantee::CooperativeAtomic,
            if operation.is_snapshot() {
                &["perceus-rc-dup-drop", "ref-modify-step"]
            } else {
                &["ref-cell-step"]
            },
            &[
                "cooperative single-threaded VM execution; protected-acquire RC + vm/kernel::reclaim",
            ],
            "flick-core/src/opt/perceus/source/std_atomic.rs, vm/kernel/src/reclaim.rs",
        ),
        AtomicProfile::GoNative => go_native_claim(operation, repr),
    }
}

fn go_native_claim(operation: AtomicOperation, repr: AtomicRepr) -> ProgressClaim {
    let mk = |progress, cost_factors, assumptions, evidence| ProgressClaim {
        profile: AtomicProfile::GoNative,
        operation,
        representation: repr,
        width_bits: repr.width_bits(),
        alignment_bytes: repr.alignment_bytes(),
        lowered_order: "SeqCst",
        semantic_atomicity: true,
        progress,
        cost_factors,
        assumptions,
        evidence,
    };
    match operation {
        AtomicOperation::ScalarLoad
        | AtomicOperation::ScalarStore
        | AtomicOperation::ScalarSwap
        | AtomicOperation::ScalarFetchAddSub
        | AtomicOperation::ScalarCompareExchange => {
            let narrow = matches!(
                repr,
                AtomicRepr::Int8 | AtomicRepr::Int16 | AtomicRepr::UInt8 | AtomicRepr::UInt16
            );
            let assumptions: &'static [&'static str] = if narrow {
                &[
                    "hardware sync/atomic 32-bit word CAS loop on 4-byte aligned AtomicSlot",
                    "no heap allocation on hot path",
                ]
            } else {
                &[
                    "hardware sync/atomic instruction on naturally aligned AtomicSlot",
                    "no heap allocation or mutex on hot path",
                ]
            };
            mk(
                ProgressGuarantee::LockFree,
                &["hardware-atomic-instruction", "seqcst-barrier"],
                assumptions,
                "runtime-go/flickrt/atomic.go, runtime-go/flickrt/atomic_test.go",
            )
        }
        AtomicOperation::SnapshotLoad => mk(
            ProgressGuarantee::LockFree,
            &["atomic-pointer-load"],
            &[
                "wait-free atomic.Pointer.Load with zero heap allocation",
                "Go GC roots returned *AtomicRefSnapshot across goroutine preemption",
            ],
            "runtime-go/flickrt/atomic_ref.go, runtime-go/flickrt/atomic_ref_test.go",
        ),
        AtomicOperation::SnapshotStore
        | AtomicOperation::SnapshotSwap
        | AtomicOperation::SnapshotCompareExchange => mk(
            ProgressGuarantee::Conditional(
                "pointer swap/CAS is hardware lock-free, but node allocation and Go GC safepoints can block",
            ),
            &[
                "atomic-pointer-op",
                "snapshot-node-heap-allocation",
                "go-gc-reclamation",
            ],
            &[
                "pointer update uses sync/atomic.Pointer without mutexes",
                "allocator and GC safepoints are outside unconditional lock-free bounds",
            ],
            "runtime-go/flickrt/atomic_ref.go, runtime-go/flickrt/atomic_ref_test.go",
        ),
        AtomicOperation::SnapshotTryModify => mk(
            ProgressGuarantee::Conditional(
                "bounded by caller callback evaluation, snapshot allocation, and Go GC safepoints",
            ),
            &[
                "caller-pure-callback",
                "snapshot-node-heap-allocation",
                "atomic-pointer-cas",
            ],
            &[
                "at-most-one CAS attempt; callback and allocator do not inherit unconditional lock-free",
            ],
            "packages/std/src/AtomicRef.fl, flick/tests/atomic_ref_modify.rs",
        ),
        AtomicOperation::SnapshotModifyRetry => mk(
            ProgressGuarantee::Conditional(
                "arbitrary pure retry callback, snapshot allocation, and contention-bound retries do not inherit unconditional lock-free",
            ),
            &[
                "repeated-caller-callback",
                "per-attempt-snapshot-allocation",
                "contention-cas-retries",
                "go-gc-reclamation",
            ],
            &[
                "lock-free progress holds only if caller callback is wait-free/non-allocating and allocator is non-blocking",
            ],
            "packages/std/src/AtomicRef.fl, flick/tests/atomic_ref_modify.rs",
        ),
    }
}
