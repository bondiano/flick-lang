//! Bytecode instruction set and immediate/source operands for the Engine.

use std::mem;

use flick_core::ir::memory::{
    AsyncIntrinsic, CellLayout, CliIntrinsic, HostServiceIntrinsic, Intrinsic, LayerIntrinsic,
    ListCallbackIntrinsic, LocalArrayIntrinsic, ValueRep,
};
use flick_core::ir::{BinOp, Pat};
use flick_core::numeric::Num;
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use flick_vm_core::Value;
use flick_vm_core::flat::{FlatHeap, FlatVal};

pub use super::opcode_types::{
    BitOp, CompiledFunction, CompiledHandlerOp, FunctionDebug, PoolEntry, PoolNodeKind, PoolVal,
    PreparedOp, SpecCaptureSource, SpecRecipe,
};
pub use super::opcode_types::{PrepareError, PrepareOpts, Prepared, PreparedStats, StringReadKind};

/// Maximum argument count for in-place static tail-call frame reuse.
pub const MAX_TAIL_ARGS: usize = 8;

/// Copyable immediate scalar values stored directly in bytecode instructions.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum Immediate {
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
}

impl Immediate {
    pub const fn to_value(self) -> Value {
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
        }
    }

    #[inline]
    pub fn to_flat_val(self, heap: &mut FlatHeap) -> FlatVal {
        match self {
            Self::Unit => FlatVal::UNIT,
            Self::Bool(v) => FlatVal::from_bool(v),
            Self::Int(v) => FlatVal::from_int(v),
            Self::Int8(v) => FlatVal::from_int8(v),
            Self::Int16(v) => FlatVal::from_int16(v),
            Self::Int64(v) => heap.from_int64(v),
            Self::UInt8(v) => FlatVal::from_uint8(v),
            Self::UInt16(v) => FlatVal::from_uint16(v),
            Self::UInt32(v) => FlatVal::from_uint32(v),
            Self::UInt64(v) => heap.from_uint64(v),
            Self::Float(v) => heap.from_float(v),
            Self::Float32(v) => FlatVal::from_float32(v),
        }
    }
}

/// Source operand for fused arithmetic, comparison, and in-place cell updates.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum ValueSource {
    Slot(usize),
    Cell(usize),
    Immediate(Immediate),
}

/// Register-machine bytecode instruction for the Engine.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub enum Instr {
    Literal {
        dst: usize,
        value: Immediate,
    },
    String {
        dst: usize,
        value: String,
    },
    BigInt {
        dst: usize,
        value: String,
    },
    Label {
        dst: usize,
        value: String,
    },
    ServiceTag {
        dst: usize,
        key: String,
    },
    ReadOwnerEvidence {
        dst: usize,
    },
    Dup {
        src: usize,
        dst: usize,
    },
    Drop {
        src: usize,
    },
    Binary {
        dst: usize,
        op: BinOp,
        left: usize,
        right: usize,
    },
    Compute {
        dst: usize,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
    },
    Not {
        dst: usize,
        src: usize,
    },
    Neg {
        dst: usize,
        num: Num,
        src: usize,
    },
    IntBit {
        dst: usize,
        op: BitOp,
        left: ValueSource,
        right: Option<ValueSource>,
    },
    Primitive {
        dst: usize,
        kind: Intrinsic,
        args: Vec<usize>,
    },
    StringPredicate {
        dst: usize,
        kind: Intrinsic,
        needle: usize,
        subject: usize,
    },
    HostIntrinsic {
        dst: usize,
        kind: Intrinsic,
        src: usize,
    },
    HostService {
        dst: usize,
        op: HostServiceIntrinsic,
        args: Vec<usize>,
    },
    Cli {
        dst: usize,
        op: CliIntrinsic,
        args: Vec<usize>,
    },
    ListSortBy {
        dst: usize,
        cmp: usize,
        list: usize,
    },
    ListCb {
        dst: usize,
        op: ListCallbackIntrinsic,
        args: Vec<usize>,
    },
    #[cfg(not(target_arch = "wasm32"))]
    NativeFfi {
        dst: usize,
        call: usize,
        args: Vec<usize>,
    },
    /// A call of a VM plugin's function: its intrinsic `name` when
    /// `intrinsic`, else its host function.
    #[cfg(feature = "vm-plugins")]
    Plugin {
        dst: usize,
        plugin: String,
        name: String,
        intrinsic: bool,
        args: Vec<usize>,
    },
    Construct {
        dst: usize,
        tag: usize,
        fields: Vec<usize>,
        dicts: Vec<usize>,
        rep: ValueRep,
        layout: Option<Box<CellLayout>>,
    },
    DropReuse {
        dst: usize,
        object: usize,
    },
    Reuse {
        dst: usize,
        object: usize,
        tag: usize,
        fields: Vec<usize>,
        dicts: Vec<usize>,
        layout: Option<Box<CellLayout>>,
    },
    ReuseRecord {
        dst: usize,
        object: usize,
        fields: Vec<(String, usize)>,
    },
    BoxAggregate {
        dst: usize,
        value: usize,
        layout: Option<Box<CellLayout>>,
    },
    UnboxBorrow {
        dst: usize,
        object: usize,
    },
    UnboxConsume {
        dst: usize,
        object: usize,
    },
    Project {
        dst: usize,
        object: usize,
        field: usize,
    },
    ProjectOwned {
        dst: usize,
        object: usize,
        field: usize,
    },
    Record {
        dst: usize,
        fields: Vec<(String, usize)>,
        /// `ValueRep::CStruct` for the record of a plain-data `@c "struct"`.
        rep: ValueRep,
    },
    Field {
        site: usize,
        dst: usize,
        object: usize,
        field: String,
    },
    FieldSlot {
        dst: usize,
        object: usize,
        field: String,
        slot: usize,
    },
    Update {
        dst: usize,
        object: usize,
        labels: Vec<String>,
        values: Vec<usize>,
    },
    Match {
        dst: usize,
        object: usize,
        pattern: Box<Pat>,
    },
    MatchFlag {
        dst: usize,
        object: usize,
        pattern: Box<Pat>,
    },
    MatchBranch {
        object: usize,
        pattern: Box<Pat>,
        then_pc: usize,
        else_pc: usize,
    },
    Closure {
        dst: usize,
        code: usize,
        captures: Vec<usize>,
    },
    /// Guarded specialized closure construction (`#981` Commit 2): verifies
    /// `guard_globals` and resolves non-getter dictionary entries in `hoisted`,
    /// building `spec_code` over `kept_captures` + `hoisted`; falls back to
    /// `base_code` with `captures` on any guard miss or getter entry.
    ClosureSpec(Box<ClosureSpecOp>),
    Apply {
        dst: usize,
        function: usize,
        argument: usize,
    },
    TailApply {
        dst: usize,
        function: usize,
        argument: usize,
    },
    Call {
        dst: usize,
        code: usize,
        args: Vec<usize>,
    },
    TailCall {
        dst: usize,
        code: usize,
        args: Vec<usize>,
    },
    Global {
        dst: usize,
        global: usize,
    },
    Dictionary {
        dst: usize,
        entries: Vec<(usize, usize, bool)>,
    },
    Method {
        dst: usize,
        dictionary: usize,
        field: usize,
    },
    Structure {
        dst: usize,
        object: usize,
        expected: usize,
    },
    /// Guarded closed-dictionary pool load (`#981` Commit 1): loads `dict_pool[pool_id]`
    /// into `dst` and jumps to `hit_pc`; on guard miss, falls through to `pc + 1`.
    LoadPool {
        dst: usize,
        pool_id: usize,
        hit_pc: usize,
    },
    VarMake {
        dst: usize,
        src: usize,
    },
    VarGet {
        dst: usize,
        var: usize,
    },
    VarSet {
        dst: usize,
        var: usize,
        value: usize,
    },
    ReadCell {
        dst: usize,
        var: usize,
    },
    WriteCell {
        var: usize,
        value: usize,
    },
    UpdateCell {
        var: usize,
        op: BinOp,
        right: ValueSource,
    },
    Loop {
        dst: usize,
        id: usize,
        code: usize,
        args: Vec<usize>,
    },
    LoopExit {
        id: usize,
        value: Option<usize>,
    },
    FunctionBoundary {
        dst: usize,
        code: usize,
        args: Vec<usize>,
    },
    UnwrapOption {
        dst: usize,
        option: usize,
    },
    Try {
        dst: usize,
        body: usize,
        selector: usize,
    },
    Handle {
        dst: usize,
        body: usize,
        operations: Vec<CompiledHandlerOp>,
        ret: Option<usize>,
        errors: Option<usize>,
    },
    Perform {
        dst: usize,
        op_id: usize,
        dicts: Vec<usize>,
        args: Vec<usize>,
    },
    ScopeRun {
        dst: usize,
        body: usize,
    },
    ScopeCurrent {
        dst: usize,
        unit: usize,
    },
    ScopeAddFinalizer {
        dst: usize,
        task: usize,
    },
    ScopeAddFinalizerExit {
        dst: usize,
        func: usize,
    },
    ScopeAddClose {
        dst: usize,
        func: usize,
    },
    AcquireRelease {
        dst: usize,
        acquire: usize,
        release: usize,
    },
    Bracket {
        dst: usize,
        acquire: usize,
        use_fn: usize,
        release: usize,
    },
    Uninterruptible {
        dst: usize,
        task: usize,
    },
    Task {
        dst: usize,
        code: usize,
        captures: Vec<usize>,
    },
    Await {
        dst: usize,
        task: usize,
    },
    Within {
        dst: usize,
        owner: usize,
        code: usize,
        args: Vec<usize>,
    },
    WithOwnerEvidence {
        dst: usize,
        owner: usize,
        code: usize,
        args: Vec<usize>,
    },
    GenerateStrict {
        dst: usize,
        code: usize,
        args: Vec<usize>,
    },
    GenerateLazy {
        dst: usize,
        code: usize,
        captures: Vec<usize>,
        limit: Option<usize>,
    },
    Yield {
        dst: usize,
        value: usize,
    },
    SeqOpen {
        dst: usize,
        source: usize,
    },
    SeqNext {
        dst: usize,
        iterator: usize,
    },
    SeqOfList {
        dst: usize,
        list: usize,
    },
    SeqToList {
        dst: usize,
        seq: usize,
    },
    RefMake {
        dst: usize,
        src: usize,
    },
    RefGet {
        dst: usize,
        cell: usize,
    },
    RefSet {
        dst: usize,
        cell: usize,
        value: usize,
    },
    RefModify {
        dst: usize,
        cell: usize,
        func: usize,
    },
    RefSame {
        dst: usize,
        left: usize,
        right: usize,
    },
    ArenaMake {
        dst: usize,
        unit: usize,
    },
    ArenaAlloc {
        dst: usize,
        arena: usize,
        value: usize,
    },
    ArenaGet {
        dst: usize,
        view: usize,
    },
    LazyMake {
        dst: usize,
        task: usize,
        local: bool,
    },
    LazyForce {
        dst: usize,
        lazy: usize,
    },
    EffectExit {
        dst: usize,
        task: usize,
    },
    EffectCatchDefect {
        dst: usize,
        handler: usize,
        task: usize,
    },
    LayerSucceed {
        dst: usize,
        tag: usize,
        implementation: usize,
    },
    LayerMerge {
        dst: usize,
        left: usize,
        right: usize,
    },
    LayerRun {
        dst: usize,
        layer: usize,
        body: usize,
    },
    AsyncOp {
        dst: usize,
        op: AsyncIntrinsic,
        args: Vec<usize>,
    },
    LocalArray {
        dst: usize,
        op: LocalArrayIntrinsic,
        args: Vec<usize>,
    },
    LayerOp {
        dst: usize,
        op: LayerIntrinsic,
        args: Vec<usize>,
    },
    Recovery {
        dst: usize,
        selected: Option<usize>,
    },
    FromResult {
        dst: usize,
        src: usize,
    },
    Raise {
        src: usize,
    },
    Die {
        src: usize,
    },
    FailureRethrow {
        src: usize,
    },
    MatchFail,
    Return {
        value: usize,
    },
    ReturnUnit,
    Branch {
        condition: usize,
        then_pc: usize,
        else_pc: usize,
    },
    CompareBranch {
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
        then_pc: usize,
        else_pc: usize,
    },
    /// Moves a register value from `src` to `dst` without reference-count traffic (`#981` Commit 3).
    Move {
        dst: usize,
        src: usize,
    },
    /// Unconditional intra-function jump to `target` (`#981` Commit 3).
    Jump {
        target: usize,
    },
    /// Guards an inlined short pure call (`callee: None`) or closure application
    /// (`callee: Some((fn_slot, expected_code))`), jumping to `miss_pc` on
    /// guard failure (`#981` Commit 3).
    GuardInlined {
        callee: Option<(usize, usize)>,
        miss_pc: usize,
    },
    /// Guarded owned constructor unpacking and optional reuse-token detachment (`#981` Commit 4):
    /// moves `(field_idx, dst_slot)` entries directly out of a uniquely owned `Data::Tagged`
    /// (or `Value::Aggregate`) and jumps to `hit_pc`, falling through on shared objects.
    UnpackOwned {
        object: usize,
        reuse_dst: Option<usize>,
        dsts: Vec<(usize, usize)>,
        hit_pc: usize,
    },
    /// Guarded scalar-register `OpClass::Tail` integer effect dispatch (`#981` Commit 5):
    /// evaluates straight-line/acyclic scalar `Int` handler arms with installation-folded
    /// `Int` captures directly in stack registers, falling back to `Perform` on miss.
    PerformScalar {
        dst: usize,
        op_id: usize,
        arg: usize,
    },
    /// Guarded fused call under `try` (`#981` Commit 6): evaluates supported
    /// integer callees speculatively in stack registers on `Ok` paths, or invokes
    /// `callee_code` directly under `End::Try` without allocating `body` closure
    /// or pushing `body_code`, falling through to `Closure + Closure + Try` on
    /// guard miss.
    TryCall(Box<TryCallOp>),
    /// Guarded `Unit`-argument `OpClass::Tail` dispatch with per-installation
    /// scalar result memoization (`#981` Commit 6): reuses the scalar return
    /// value of a provably pure `Unit` tail arm across subsequent `Unit` calls
    /// in the same handler activation, falling back to `Perform` on miss.
    PerformUnitMemo {
        dst: usize,
        op_id: usize,
        unit: usize,
    },
    /// Guarded direct multi-arg (or 1-arg) call to a synthesized uncurried
    /// entry point (`#1819`). On guard miss, falls through to `pc + 1`.
    CallDirect(Box<DirectCallOp>),
    /// Guarded tail-position direct call reusing the current frame in place
    /// when eligible (`#1819`). On guard miss, falls through to `pc + 1`.
    TailCallDirect(Box<DirectCallOp>),
    /// Multi-register return for scalarized aggregate results (`#1819`),
    /// paired exclusively with `CallDirect`/`TailCallDirect` (`dsts.len() >= 2`).
    ReturnMulti {
        values: Vec<usize>,
    },
    /// Fused bounds-checked list element read and `Option` branch (`#1858`):
    /// consumes `index` (`Int`) and `list` (`List` / `ListSlice`). When
    /// `0 <= index < len`, duplicates the element into `dst` (if `Some`) and
    /// jumps to `some_pc`; otherwise jumps to `none_pc` without allocating.
    ListGetBranch {
        dst: Option<usize>,
        index: usize,
        list: usize,
        some_pc: usize,
        none_pc: usize,
    },
    /// Fused bounds-checked UTF-16 string-indexing read and `Option` branch
    /// (`#2111`, `#2118`): consumes `index` (`Int`) and `string` (`String`).
    /// When the resolved index is in range, optionally materializes the code
    /// unit, code point, or one-unit string into `dst` (skipping allocation on
    /// `dst: None`) and jumps to `some_pc`; otherwise jumps to `none_pc`.
    StringCharCodeAtBranch {
        kind: StringReadKind,
        dst: Option<usize>,
        index: usize,
        string: usize,
        some_pc: usize,
        none_pc: usize,
    },
    /// Fused 3-way primitive comparison and `Ordering` branch (`#1849`):
    /// consumes `left` and `right`, compares them identically to
    /// `Intrinsic::PrimitiveCompare`, and jumps directly to `lt_pc`, `eq_pc`,
    /// or `gt_pc` without constructing an `Ordering` value.
    CompareOrdBranch {
        left: usize,
        right: usize,
        lt_pc: usize,
        eq_pc: usize,
        gt_pc: usize,
    },
    /// Fused list-iterator advancement and pattern-binding branch (`#2112`):
    /// when `iterator` is a `ListIter` (or exhausted iterator), advances once
    /// in place, drops `iterator`, optionally writes the element to `dst`, and
    /// jumps to `some_pc` or `none_pc` without allocating an `Option` or match
    /// tuple. For generators or guard-fail, jumps untouched to `fallback_pc`.
    SeqNextBranch {
        dst: Option<usize>,
        iterator: usize,
        some_pc: usize,
        none_pc: usize,
        fallback_pc: usize,
    },
    /// Indexed multi-way tagged constructor switch (`#2250`): validates that
    /// `object` is an ordinary constructor and dispatches in O(1) over interned
    /// tag IDs to the matching arm's `target_pc` (checking `arity`/`dicts`), or
    /// jumps to `default_pc` when no arm tag matches.
    SwitchTag(Box<SwitchTagOp>),
}

/// One constructor arm in [`Instr::SwitchTag`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagArm {
    pub tag: usize,
    pub arity: usize,
    pub dicts: usize,
    pub target_pc: usize,
}

/// Boxed payload for [`Instr::SwitchTag`], keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct SwitchTagOp {
    pub object: usize,
    pub arms: Vec<SwitchTagArm>,
    pub default_pc: usize,
}

/// Boxed payload for [`Instr::DirectCall`] / [`Instr::TailCallDirect`],
/// keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct DirectCallOp {
    pub dsts: Vec<usize>,
    pub code: usize,
    pub args: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub hit_pc: usize,
}

/// Boxed payload for [`Instr::ClosureSpec`], keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct ClosureSpecOp {
    pub dst: usize,
    pub base_code: usize,
    pub spec_code: usize,
    pub captures: Vec<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub kept_captures: Vec<usize>,
    pub hoisted: Vec<(usize, usize)>,
    pub hit_pc: usize,
}

/// Boxed payload for [`Instr::TryCall`], keeping `size_of::<Instr>()` compact.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub struct TryCallOp {
    pub dst: usize,
    pub body_code: usize,
    pub callee_code: usize,
    pub callee_captures: Option<usize>,
    pub guard_globals: Vec<(usize, usize)>,
    pub args: Vec<usize>,
    pub sel_code: usize,
    pub sel_captures: Vec<usize>,
    pub hit_pc: usize,
}

const _: () = assert!(
    mem::size_of::<Instr>() <= 88,
    "Instr enum size regressed above 88 bytes"
);
