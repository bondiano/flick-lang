//! Single authoritative metadata table for Engine register bytecode instructions.
//!
//! Every [`Instr`] variant has a 1-to-1 [`InstrKind`] and a `const` [`InstrMeta`]
//! entry in [`INSTR_META`]. Adding a new `Instr` variant without registering it
//! here is a compile error in [`Instr::kind`].

use super::opcode::Instr;

/// Syntactic purity classification for native pure-region lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purity {
    /// Always syntactically pure for native regions.
    Pure,
    /// Pure only for a payload-checked subset of intrinsics (`Primitive`, `HostIntrinsic`).
    ConditionalIntrinsic,
    /// Never syntactically pure for native regions.
    Impure,
}

/// HTTP worker VM certification policy (default-deny for unaudited instructions).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkerSafety {
    /// Confined to the worker's private heap, frames, and fiber.
    Local,
    /// Safe when every referenced code/global/pool target is also worker-safe.
    WalkTargets,
    /// Safe only for payload-checked exceptions in `http_certify`.
    Conditional,
    /// Never permitted on HTTP worker VMs; carries the exact rejection reason.
    Denied(&'static str),
}

/// Native lowering eligibility (pure regions and/or integer loops).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeEligibility {
    /// Unconditionally supported by native region lowering.
    Always,
    /// Supported only for specific payloads or loop-cell patterns.
    Conditional,
    /// Interpreted on the Engine VM only.
    Never,
}

/// Fuel consumption behavior of a single bytecode step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FuelClass {
    /// Consumes only the fixed step cost charged by the dispatch loop.
    Fixed(u32),
    /// May charge additional variable fuel during step execution.
    Dynamic,
}

/// Intra-function and inter-function control-flow shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ControlFlow {
    /// Executes and falls through to `pc + 1`.
    Fallthrough,
    /// Transfers control unconditionally or conditionally to intra-function PC target(s).
    Branch,
    /// Exits the current frame, loop, or fiber without falling through.
    Terminator,
    /// Guarded fast-path instruction that may jump forward to a target PC or fall through.
    GuardJump,
    /// Invokes a callee, handler, frame, or runtime transition, then resumes or tail-calls.
    Call,
}

impl ControlFlow {
    /// Returns `true` when the instruction never falls through to `pc + 1` in the same block.
    pub const fn ends_block(self) -> bool {
        matches!(self, Self::Branch | Self::Terminator)
    }
}

/// Static metadata entry describing one [`Instr`] opcode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstrMeta {
    /// Canonical disassembly mnemonic.
    pub name: &'static str,
    /// Lean `Flick.Bytecode.BInstr` constructor name, or `None` for host-only instructions
    /// excluded from the Lean bytecode model (`NativeFfi`, `Plugin`).
    pub lean_ctor: Option<&'static str>,
    /// Purity classification for native pure-region selection.
    pub purity: Purity,
    /// HTTP worker VM safety classification.
    pub worker: WorkerSafety,
    /// Native lowering eligibility.
    pub native: NativeEligibility,
    /// Fuel consumption class.
    pub fuel: FuelClass,
    /// Control-flow classification.
    pub control: ControlFlow,
}

macro_rules! define_opcode_table {
    (
        $(
            $(#[$meta:meta])*
            $variant:ident => (
                $name:expr,
                $lean_ctor:expr,
                $purity:expr,
                $worker:expr,
                $native:expr,
                $fuel:expr,
                $control:expr $(,)?
            )
        ),+ $(,)?
    ) => {
        /// Discriminant enum 1-to-1 with [`Instr`] variants.
        #[repr(u8)]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum InstrKind {
            $(
                $(#[$meta])*
                $variant,
            )+
        }

        /// Exhaustive list of every compiled [`InstrKind`], in discriminant order.
        pub const ALL_KINDS: &[InstrKind] = &[
            $(
                $(#[$meta])*
                InstrKind::$variant,
            )+
        ];

        /// Authoritative metadata table indexed by `InstrKind as usize`.
        pub const INSTR_META: &[InstrMeta] = &[
            $(
                $(#[$meta])*
                InstrMeta {
                    name: $name,
                    lean_ctor: $lean_ctor,
                    purity: $purity,
                    worker: $worker,
                    native: $native,
                    fuel: $fuel,
                    control: $control,
                },
            )+
        ];
    };
}

use ControlFlow::{Branch, Call, Fallthrough, GuardJump, Terminator};
use FuelClass::{Dynamic, Fixed};
use NativeEligibility::{Always, Conditional as NativeCond, Never};
use Purity::{ConditionalIntrinsic, Impure, Pure};
use WorkerSafety::{Conditional as WorkerCond, Denied, Local, WalkTargets};

define_opcode_table! {
    Literal => ("lit", Some("literal"), Pure, Local, Always, Fixed(1), Fallthrough),
    String => ("str", Some("literal"), Pure, Local, Always, Fixed(1), Fallthrough),
    BigInt => ("bigint", Some("literal"), Impure, Local, Never, Fixed(1), Fallthrough),
    Label => ("label", Some("label"), Impure, Local, Never, Fixed(1), Fallthrough),
    ServiceTag => ("service_tag", Some("serviceTag"), Impure, Local, Never, Fixed(1), Fallthrough),
    ReadOwnerEvidence => ("read_owner_evidence", Some("readOwnerEvidence"), Impure, Local, Never, Fixed(1), Fallthrough),
    Dup => ("dup", Some("dup"), Pure, Local, Always, Fixed(1), Fallthrough),
    Drop => ("drop", Some("drop"), Pure, Local, Always, Fixed(1), Fallthrough),
    Binary => ("bin", Some("binary"), Pure, Local, Always, Dynamic, Fallthrough),
    Compute => ("compute", Some("compute"), Pure, Local, Always, Dynamic, Fallthrough),
    Not => ("not", Some("not_"), Pure, Local, Always, Fixed(1), Fallthrough),
    Neg => ("neg", Some("neg"), Pure, Local, Always, Dynamic, Fallthrough),
    IntBit => ("bitop", Some("intrinsic"), Pure, Local, Always, Dynamic, Fallthrough),
    Primitive => ("prim", Some("intrinsic"), ConditionalIntrinsic, WorkerCond, NativeCond, Dynamic, Fallthrough),
    StringPredicate => ("str_pred", Some("intrinsic"), Pure, Local, Always, Fixed(1), Fallthrough),
    HostIntrinsic => ("host_prim", Some("intrinsic"), ConditionalIntrinsic, WorkerCond, NativeCond, Dynamic, Fallthrough),
    HostService => ("host_service", Some("intrinsic"), Impure, WorkerCond, Never, Dynamic, Fallthrough),
    Cli => ("cli", Some("intrinsic"), Impure, Denied("a command-line operation"), Never, Dynamic, Fallthrough),
    ListSortBy => ("list_sort_by", Some("intrinsic"), Impure, Local, Never, Dynamic, Call),
    ListCb => ("list_cb", Some("intrinsic"), Impure, Local, Never, Dynamic, Call),
    #[cfg(not(target_arch = "wasm32"))]
    NativeFfi => ("native_ffi", None, Impure, Denied("a native C FFI call"), Never, Dynamic, Call),
    #[cfg(feature = "vm-plugins")]
    Plugin => ("plugin", None, Impure, Denied("an operation not audited for workers"), NativeCond, Dynamic, Call),
    Construct => ("construct", Some("construct"), Pure, Local, Always, Fixed(1), Fallthrough),
    DropReuse => ("drop_reuse", Some("dropReuse"), Pure, Local, Always, Fixed(1), Fallthrough),
    Reuse => ("reuse", Some("reuse"), Pure, Local, Always, Fixed(1), Fallthrough),
    ReuseRecord => ("reuse_record", Some("reuseRecord"), Pure, Local, Always, Fixed(1), Fallthrough),
    BoxAggregate => ("box", Some("boxAggregate"), Pure, Local, Always, Fixed(1), Fallthrough),
    UnboxBorrow => ("unbox_borrow", Some("unboxBorrow"), Pure, Local, Always, Fixed(1), Fallthrough),
    UnboxConsume => ("unbox_consume", Some("unboxConsume"), Pure, Local, Always, Fixed(1), Fallthrough),
    Project => ("project", Some("project"), Pure, Local, Always, Fixed(1), Fallthrough),
    ProjectOwned => ("project_owned", Some("projectOwned"), Pure, Local, Always, Fixed(1), Fallthrough),
    Record => ("record", Some("record"), Pure, Local, Always, Fixed(1), Fallthrough),
    Field => ("field", Some("field"), Pure, Local, Always, Fixed(1), Fallthrough),
    FieldSlot => ("field_slot", Some("fieldSlot"), Pure, Local, Always, Fixed(1), Fallthrough),
    Update => ("update", Some("update"), Pure, Local, Always, Dynamic, Fallthrough),
    Match => ("match", Some("match_"), Pure, Local, Always, Dynamic, Fallthrough),
    MatchFlag => ("match_flag", Some("matchFlag"), Pure, Local, Always, Dynamic, Fallthrough),
    MatchBranch => ("match_branch", Some("matchBranch"), Pure, Local, Always, Dynamic, Branch),
    Closure => ("closure", Some("closure"), Pure, WalkTargets, Always, Fixed(1), Fallthrough),
    ClosureSpec => ("closure_spec", Some("closureSpec"), Pure, WalkTargets, Always, Dynamic, GuardJump),
    Apply => ("apply", Some("apply"), Pure, Local, Always, Dynamic, Call),
    TailApply => ("tail_apply", Some("tailApply"), Pure, Local, Always, Dynamic, Call),
    Call => ("call", Some("call"), Pure, WalkTargets, Always, Dynamic, Call),
    TailCall => ("tail_call", Some("tailCall"), Pure, WalkTargets, Always, Dynamic, Call),
    Global => ("global", Some("global"), Pure, WalkTargets, Always, Dynamic, Call),
    Dictionary => ("dict", Some("dictionary"), Pure, Local, Always, Dynamic, Fallthrough),
    Method => ("method", Some("method"), Pure, Local, Always, Dynamic, Call),
    Structure => ("structure", Some("structure_"), Impure, Local, Never, Fixed(1), Fallthrough),
    LoadPool => ("load_pool", Some("loadPool"), Pure, WalkTargets, Always, Dynamic, GuardJump),
    VarMake => ("var_make", Some("varMake"), Pure, Local, Always, Fixed(1), Fallthrough),
    VarGet => ("var_get", Some("varGet"), Pure, Local, Always, Fixed(1), Fallthrough),
    VarSet => ("var_set", Some("varSet"), Pure, Local, Always, Fixed(1), Fallthrough),
    ReadCell => ("read_cell", Some("readCell"), Pure, Local, Always, Fixed(1), Fallthrough),
    WriteCell => ("write_cell", Some("writeCell"), Pure, Local, Always, Fixed(1), Fallthrough),
    UpdateCell => ("update_cell", Some("updateCell"), Pure, Local, Always, Dynamic, Fallthrough),
    Loop => ("loop", Some("loop_"), Pure, WalkTargets, Always, Dynamic, Call),
    LoopExit => ("loop_exit", Some("loopExit"), Pure, Local, Always, Fixed(1), Terminator),
    FunctionBoundary => ("fn_boundary", Some("functionBoundary"), Impure, WalkTargets, Never, Fixed(1), Call),
    UnwrapOption => ("unwrap_option", Some("unwrapOption"), Impure, Local, Never, Fixed(1), Fallthrough),
    Try => ("try", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    Handle => ("handle", Some("handle"), Impure, Local, Never, Fixed(1), Call),
    Perform => ("perform", Some("perform"), Impure, WorkerCond, Never, Dynamic, Call),
    ScopeRun => ("scope_run", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    ScopeCurrent => ("scope_current", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    ScopeAddFinalizer => ("scope_add_finalizer", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    ScopeAddFinalizerExit => ("scope_add_finalizer_exit", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    ScopeAddClose => ("scope_add_close", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    AcquireRelease => ("acquire_release", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    Bracket => ("bracket", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    Uninterruptible => ("uninterruptible", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    Task => ("task", Some("task"), Impure, WalkTargets, Never, Fixed(1), Fallthrough),
    Await => ("await", Some("await_"), Impure, Local, Never, Fixed(1), Call),
    Within => ("within", Some("within"), Impure, WalkTargets, Never, Fixed(1), Call),
    WithOwnerEvidence => ("with_owner_evidence", Some("withOwnerEvidence"), Impure, WalkTargets, Never, Fixed(1), Call),
    GenerateStrict => ("gen_strict", Some("generateStrict"), Impure, WalkTargets, Never, Fixed(1), Call),
    GenerateLazy => ("gen_lazy", Some("generateLazy"), Impure, WalkTargets, Never, Fixed(1), Fallthrough),
    Yield => ("yield", Some("yield_"), Impure, Local, Never, Fixed(1), Call),
    SeqOpen => ("seq_open", Some("seqOpen"), Pure, Local, Always, Fixed(1), Fallthrough),
    SeqNext => ("seq_next", Some("seqNext"), Pure, Local, Always, Fixed(1), Call),
    SeqOfList => ("seq_of_list", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    SeqToList => ("seq_to_list", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    RefMake => ("ref_make", Some("intrinsic"), Impure, Denied("a `Ref`"), Never, Fixed(1), Fallthrough),
    RefGet => ("ref_get", Some("intrinsic"), Impure, Denied("a `Ref`"), NativeCond, Fixed(1), Fallthrough),
    RefSet => ("ref_set", Some("intrinsic"), Impure, Denied("a `Ref`"), NativeCond, Fixed(1), Fallthrough),
    RefModify => ("ref_modify", Some("intrinsic"), Impure, Denied("a `Ref`"), Never, Fixed(1), Call),
    RefSame => ("ref_same", Some("intrinsic"), Pure, Denied("a `Ref`"), Always, Fixed(1), Fallthrough),
    ArenaMake => ("arena_make", Some("intrinsic"), Impure, Denied("an arena"), Never, Fixed(1), Fallthrough),
    ArenaAlloc => ("arena_alloc", Some("intrinsic"), Impure, Denied("an arena"), Never, Fixed(1), Fallthrough),
    ArenaGet => ("arena_get", Some("intrinsic"), Impure, Denied("an arena"), Never, Fixed(1), Fallthrough),
    LazyMake => ("lazy_make", Some("intrinsic"), Impure, Denied("a lazy value"), Never, Fixed(1), Fallthrough),
    LazyForce => ("lazy_force", Some("intrinsic"), Impure, Denied("a lazy value"), Never, Fixed(1), Call),
    EffectExit => ("effect_exit", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    EffectCatchDefect => ("effect_catch_defect", Some("intrinsic"), Impure, Local, Never, Fixed(1), Call),
    LayerSucceed => ("layer_succeed", Some("intrinsic"), Impure, Local, Never, Dynamic, Fallthrough),
    LayerMerge => ("layer_merge", Some("intrinsic"), Impure, Local, Never, Dynamic, Fallthrough),
    LayerRun => ("layer_run", Some("intrinsic"), Impure, Local, Never, Dynamic, Call),
    AsyncOp => ("async_op", Some("intrinsic"), Impure, WorkerCond, Never, Dynamic, Call),
    LocalArray => ("local_array", Some("intrinsic"), Impure, Denied("a local array"), Never, Dynamic, Fallthrough),
    Arena => ("arena", Some("intrinsic"), Impure, Denied("a budgeted arena"), Never, Dynamic, Fallthrough),
    LayerOp => ("layer_op", Some("intrinsic"), Impure, Denied("a dynamic context or scope operation"), Never, Dynamic, Call),
    Recovery => ("recovery", Some("recovery"), Impure, Local, Never, Dynamic, Fallthrough),
    FromResult => ("from_result", Some("intrinsic"), Impure, Local, Never, Fixed(1), Fallthrough),
    Raise => ("raise", Some("raise"), Impure, Local, Never, Dynamic, Terminator),
    Die => ("die", Some("die"), Impure, Local, Never, Dynamic, Terminator),
    FailureRethrow => ("rethrow", Some("failureRethrow"), Impure, Local, Never, Fixed(1), Terminator),
    MatchFail => ("match_fail", Some("matchFail"), Pure, Local, Always, Fixed(1), Terminator),
    Return => ("return", Some("ret"), Pure, Local, Always, Fixed(1), Terminator),
    ReturnUnit => ("return_unit", Some("retUnit"), Pure, Local, Always, Fixed(1), Terminator),
    Branch => ("branch", Some("branch"), Pure, Local, Always, Fixed(1), Branch),
    CompareBranch => ("cmp_branch", Some("compareBranch"), Pure, Local, Always, Dynamic, Branch),
    Move => ("move", Some("move"), Pure, Local, Always, Fixed(1), Fallthrough),
    Jump => ("jump", Some("jump"), Pure, Local, Always, Fixed(1), Branch),
    GuardInlined => ("guard_inlined", Some("guardInlined"), Pure, WalkTargets, Always, Fixed(1), GuardJump),
    UnpackOwned => ("unpack_owned", Some("unpackOwned"), Pure, Local, Always, Fixed(1), GuardJump),
    PerformScalar => ("perform_scalar", Some("performScalar"), Impure, WorkerCond, Never, Dynamic, Call),
    TryCall => ("try_call", Some("tryCall"), Impure, WalkTargets, Never, Dynamic, GuardJump),
    PerformUnitMemo => ("perform_unit_memo", Some("performUnitMemo"), Impure, WorkerCond, Never, Dynamic, Call),
    CallDirect => ("call_direct", Some("callDirect"), Pure, WalkTargets, Always, Dynamic, GuardJump),
    TailCallDirect => ("tail_call_direct", Some("tailCallDirect"), Pure, WalkTargets, Always, Dynamic, GuardJump),
    ReturnMulti => ("return_multi", Some("returnMulti"), Impure, Local, Never, Fixed(1), Terminator),
    ListGetBranch => ("list_get_branch", Some("listGetBranch"), Pure, Local, Always, Fixed(1), Branch),
    StringCharCodeAtBranch => ("str_char_code_at_branch", Some("stringCharCodeAtBranch"), Pure, Local, Always, Fixed(1), Branch),
    CompareOrdBranch => ("cmp_ord_branch", Some("compareOrdBranch"), Pure, Local, Always, Dynamic, Branch),
    SeqNextBranch => ("seq_next_branch", Some("seqNextBranch"), Pure, Local, Always, Fixed(1), Branch),
    HamtGetBranch => ("hamt_get_branch", Some("hamtGetBranch"), Impure, Local, Always, Dynamic, Branch),
    SwitchTag => ("switch_tag", Some("switchTag"), Pure, Local, Always, Fixed(1), Branch),
}

const _: () = assert!(
    ALL_KINDS.len() == INSTR_META.len(),
    "ALL_KINDS and INSTR_META must stay 1-to-1"
);

impl InstrKind {
    /// Returns the static metadata entry for this instruction kind.
    pub const fn meta(self) -> &'static InstrMeta {
        &INSTR_META[self as usize]
    }
}

impl Instr {
    /// Returns the static metadata entry for this instruction.
    pub const fn meta(&self) -> &'static InstrMeta {
        self.kind().meta()
    }
}
