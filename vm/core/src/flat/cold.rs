//! Cold/variable-length object payloads referenced by index from flat header
//! words on [`super::FlatHeap`]. Every child edge is stored as an 8-byte
//! [`super::FlatVal`], never a Reference `Value`.

use std::collections::{BTreeMap, VecDeque};

use flick_core::ir::memory::{self, CodeId, MemorySpan};

use super::val::FlatVal;
use crate::arena_block::ArenaBlock;
use crate::causes::DefectSpec;
use crate::cli_data::CliMultiplicity;
use crate::dict_labels::DictLabelId;
use crate::heap::{AsciiState, Data, QueueStrategy, ReuseKind};
use crate::plugins_buffers::ByteBuf;

#[derive(Clone, Debug)]
pub enum FlatStoredReason {
    Fail(FlatVal),
    Die(FlatVal),
    Interrupt { fiber_id: Option<usize> },
}

#[derive(Clone, Debug)]
pub struct FlatCauseData {
    pub reasons: Vec<FlatStoredReason>,
    pub trace: Option<FlatVal>,
}

impl FlatCauseData {
    pub fn plain(reasons: Vec<FlatStoredReason>) -> Self {
        Self {
            reasons,
            trace: None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum FlatLazyState {
    Pending(FlatVal),
    Running { task: FlatVal, owner: usize },
    RunningLocal { task: Option<FlatVal> },
    DoneOk(FlatVal),
    DoneCause(FlatVal),
}

#[derive(Clone, Debug)]
pub enum FlatSeqData {
    FromList(FlatVal),
    Generator {
        execution: usize,
        code: CodeId,
        captures: Vec<FlatVal>,
        limit: Option<usize>,
    },
}

#[derive(Clone, Debug)]
pub enum FlatIteratorState {
    List {
        backing: FlatVal,
        next: usize,
        end: usize,
    },
    Generator {
        id: usize,
    },
    Exhausted,
}

#[derive(Clone, Copy, Debug)]
pub enum FlatExitData {
    Success(FlatVal),
    Failure(FlatVal),
}

#[derive(Clone, Debug)]
pub enum FlatLayerData {
    Succeed {
        tag: FlatVal,
        implementation: FlatVal,
    },
    Merge {
        left: FlatVal,
        right: FlatVal,
    },
    Empty,
    Context(FlatVal),
    Dynamic {
        memo: bool,
        build: FlatVal,
    },
    Fresh(FlatVal),
    MergeAll(Vec<FlatVal>),
    OrDie(FlatVal),
}

#[derive(Clone, Debug)]
pub enum FlatQueueStatus {
    Open,
    Ended,
    Failed(FlatVal),
}

#[derive(Clone, Debug)]
pub struct FlatQueueOfferWaiter {
    pub oid: i32,
    pub item: FlatVal,
    pub deferred: FlatVal,
}

#[derive(Clone, Debug)]
pub struct FlatQueueTakeWaiter {
    pub tid: i32,
    pub deferred: FlatVal,
}

#[derive(Clone, Debug)]
pub struct FlatQueueState {
    pub cap: Option<usize>,
    pub strategy: QueueStrategy,
    pub items: VecDeque<FlatVal>,
    pub status: FlatQueueStatus,
    pub offers: VecDeque<FlatQueueOfferWaiter>,
    pub takes: VecDeque<FlatQueueTakeWaiter>,
    pub done_d: FlatVal,
    pub next_wid: i32,
}

#[derive(Clone, Debug)]
pub struct FlatCliParam {
    pub flag: bool,
    pub label: String,
    pub aliases: Vec<String>,
    pub help: String,
    pub multi: CliMultiplicity,
    pub dictionary: FlatVal,
}

#[derive(Clone, Debug)]
pub struct FlatCliSpec {
    pub name: String,
    pub description: String,
    pub params: Vec<FlatCliParam>,
    pub subcommands: Vec<(Self, String)>,
    pub handler: Option<FlatVal>,
}

#[derive(Clone, Debug)]
pub struct FlatGraphNode {
    pub index: i32,
    pub data: FlatVal,
}

#[derive(Clone, Debug)]
pub struct FlatGraphEdge {
    pub index: i32,
    pub source: i32,
    pub target: i32,
    pub data: FlatVal,
}

#[derive(Clone, Debug)]
pub struct FlatGraphData {
    pub directed: bool,
    pub nodes: Vec<FlatGraphNode>,
    pub edges: Vec<FlatGraphEdge>,
    pub adj: BTreeMap<i32, Vec<i32>>,
    pub radj: BTreeMap<i32, Vec<i32>>,
    pub next_node: i32,
    pub next_edge: i32,
}

#[derive(Clone, Debug)]
pub struct FlatGraphWalkerData {
    pub indices: Vec<FlatVal>,
    pub values: Vec<FlatVal>,
}

#[derive(Clone, Debug)]
pub enum FlatDictVal {
    Value(FlatVal),
    Getter(FlatVal),
}

impl FlatDictVal {
    #[inline]
    #[must_use]
    pub const fn val(&self) -> &FlatVal {
        match self {
            Self::Value(v) | Self::Getter(v) => v,
        }
    }
}

#[derive(Debug)]
pub enum ColdObject {
    String {
        text: String,
        ascii: AsciiState,
        utf16_cache: Option<Box<[u16]>>,
    },
    Utf16(Vec<u16>),
    Bytes(ByteBuf),
    BigInt(String),
    LocalArray {
        execution: usize,
        fields: Vec<FlatVal>,
    },
    Cell {
        execution: usize,
        contents: Option<FlatVal>,
    },
    Arena {
        execution: usize,
        contents: Vec<FlatVal>,
        /// The reservation of a budgeted arena, released with its slots.
        block: Option<Box<ArenaBlock>>,
    },
    Lazy {
        execution: usize,
        local_owner: Option<usize>,
        state: Option<FlatLazyState>,
    },
    Iterator {
        execution: usize,
        state: FlatIteratorState,
    },
    Seq(FlatSeqData),
    Exit(FlatExitData),
    ExitTask(FlatExitData),
    Cause(FlatCauseData),
    CauseReason(FlatStoredReason),
    RecoveryResult {
        execution: usize,
        recovery_id: usize,
        selected: Option<FlatVal>,
    },
    ReuseToken {
        kind: ReuseKind,
        capacity: usize,
        layout: Option<memory::CellLayout>,
    },
    ServiceTag {
        key: String,
    },
    Context(crate::StringMap<FlatVal>),
    ContextRef {
        key: String,
        default_fn: FlatVal,
    },
    Layer(FlatLayerData),
    Task {
        execution: usize,
        code: CodeId,
        captures: Vec<FlatVal>,
    },
    MaskedTask {
        target_mask: usize,
        task: FlatVal,
    },
    CapturedEnv {
        services: Vec<FlatVal>,
        refs: crate::StringMap<FlatVal>,
    },
    Dictionary {
        entries: Vec<(DictLabelId, FlatDictVal)>,
    },
    BoxedAgg {
        layout: Option<memory::CellLayout>,
        value: FlatVal,
    },
    LargeAggregate {
        tag: super::TagId,
        ordinary_fields: usize,
        fields: Vec<FlatVal>,
    },
    LargeTagged {
        tag: super::TagId,
        ordinary_fields: usize,
        fields: Vec<FlatVal>,
    },
    LargeRecord {
        shape: super::ShapeId,
        fields: Vec<FlatVal>,
    },
    /// A plain-data `@c "struct"` tagged object or record in C layout.
    CStruct(Box<super::c_struct::CStructData>),
    LargeClosure {
        execution: usize,
        code: CodeId,
        captures: Vec<FlatVal>,
    },
    HamtLeaf {
        hash: u32,
        entries: Vec<(FlatVal, FlatVal)>,
    },
    HamtBranch {
        bitmap: u32,
        children: Vec<FlatVal>,
    },
    Queue(Box<FlatQueueState>),
    CliSpec(Box<FlatCliSpec>),
    Graph(Box<FlatGraphData>),
    GraphWalker(FlatGraphWalkerData),
    SpanDefect {
        spec: DefectSpec,
        span: Option<MemorySpan>,
    },
    Leaf(Box<Data>),
}

impl ColdObject {
    pub fn byte_size(&self) -> usize {
        match self {
            Self::String {
                text, utf16_cache, ..
            } => 24 + text.len() + utf16_cache.as_ref().map_or(0, |u| u.len() * 2),
            Self::Utf16(u) => 24 + u.len() * 2,
            Self::Bytes(b) => 24 + b.len(),
            Self::BigInt(s) => 24 + s.len(),
            Self::LocalArray { fields, .. }
            | Self::LargeTagged { fields, .. }
            | Self::LargeRecord { fields, .. }
            | Self::LargeAggregate { fields, .. } => 24 + fields.len() * 8,
            Self::CStruct(data) => 48 + data.bytes.len() * 8 + data.boxed.len() * 8,
            // A budgeted arena's slot table never grows past what was reserved.
            Self::Arena {
                contents,
                block: Some(block),
                ..
            } => 24 + contents.capacity() * 8 + block.reserved_bytes(),
            Self::Arena { contents, .. } => 24 + contents.len() * 8,
            Self::LargeClosure { captures, .. } | Self::Task { captures, .. } => {
                24 + captures.len() * 8
            }
            Self::Context(m) => 32 + m.keys().map(|k| k.len() + 24).sum::<usize>(),
            Self::HamtLeaf { entries, .. } => 32 + entries.len() * 16,
            Self::HamtBranch { children, .. } => 32 + children.len() * 8,
            Self::Queue(q) => {
                32 + q.items.len() * 8
                    + q.offers.len() * 24
                    + q.takes.len() * 16
                    + usize::from(matches!(q.status, FlatQueueStatus::Failed(_))) * 8
            }
            _ => 32,
        }
    }

    /// The entries of an object that may hold very many, released in parts.
    #[must_use]
    pub const fn entries(&self) -> Option<&Vec<FlatVal>> {
        match self {
            Self::LocalArray { fields, .. }
            | Self::LargeTagged { fields, .. }
            | Self::LargeRecord { fields, .. }
            | Self::LargeAggregate { fields, .. }
            | Self::Arena {
                contents: fields, ..
            } => Some(fields),
            _ => None,
        }
    }

    pub(crate) const fn entries_mut(&mut self) -> Option<&mut Vec<FlatVal>> {
        match self {
            Self::LocalArray { fields, .. }
            | Self::LargeTagged { fields, .. }
            | Self::LargeRecord { fields, .. }
            | Self::LargeAggregate { fields, .. }
            | Self::Arena {
                contents: fields, ..
            } => Some(fields),
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive ColdObject child slot traversal"
    )]
    pub fn each_child(&self, visit: &mut impl FnMut(FlatVal)) {
        match self {
            Self::LocalArray { fields, .. }
            | Self::LargeTagged { fields, .. }
            | Self::LargeRecord { fields, .. }
            | Self::LargeAggregate { fields, .. } => fields.iter().copied().for_each(visit),
            Self::CStruct(data) => data.boxed.iter().copied().for_each(visit),
            Self::Cell { contents, .. } => contents.iter().copied().for_each(visit),
            Self::Arena { contents, .. } => contents.iter().copied().for_each(visit),
            Self::Lazy {
                state: Some(st), ..
            } => match st {
                FlatLazyState::Pending(v)
                | FlatLazyState::DoneOk(v)
                | FlatLazyState::DoneCause(v) => visit(*v),
                FlatLazyState::Running { task, .. } => visit(*task),
                FlatLazyState::RunningLocal { task } => task.iter().copied().for_each(visit),
            },
            Self::Iterator { state, .. } => match state {
                FlatIteratorState::List { backing, .. } => visit(*backing),
                FlatIteratorState::Generator { .. } | FlatIteratorState::Exhausted => {}
            },
            Self::Seq(seq) => match seq {
                FlatSeqData::FromList(v) => visit(*v),
                FlatSeqData::Generator { captures, .. } => captures.iter().copied().for_each(visit),
            },
            Self::Exit(ex) | Self::ExitTask(ex) => match ex {
                FlatExitData::Success(v) | FlatExitData::Failure(v) => visit(*v),
            },
            Self::Cause(c) => {
                c.trace.into_iter().for_each(&mut *visit);
                for r in &c.reasons {
                    each_reason_child(r, visit);
                }
            }
            Self::CauseReason(r) => each_reason_child(r, visit),
            Self::RecoveryResult { selected, .. } => selected.iter().copied().for_each(visit),
            Self::Context(map) => map.values().copied().for_each(visit),
            Self::ContextRef { default_fn, .. } => visit(*default_fn),
            Self::Layer(l) => match l {
                FlatLayerData::Succeed {
                    tag,
                    implementation,
                } => {
                    visit(*tag);
                    visit(*implementation);
                }
                FlatLayerData::Merge { left, right } => {
                    visit(*left);
                    visit(*right);
                }
                FlatLayerData::Context(v)
                | FlatLayerData::Dynamic { build: v, .. }
                | FlatLayerData::Fresh(v)
                | FlatLayerData::OrDie(v) => visit(*v),
                FlatLayerData::MergeAll(items) => items.iter().copied().for_each(visit),
                FlatLayerData::Empty => {}
            },
            Self::Task { captures, .. } | Self::LargeClosure { captures, .. } => {
                captures.iter().copied().for_each(&mut *visit);
            }
            Self::MaskedTask { task, .. } => visit(*task),
            Self::CapturedEnv { services, refs } => {
                services.iter().copied().for_each(&mut *visit);
                refs.values().copied().for_each(&mut *visit);
            }
            Self::Dictionary { entries } => {
                for (_, val) in entries {
                    match val {
                        FlatDictVal::Value(v) | FlatDictVal::Getter(v) => visit(*v),
                    }
                }
            }
            Self::BoxedAgg { value, .. } => visit(*value),
            Self::HamtLeaf { entries, .. } => {
                for (k, v) in entries {
                    visit(*k);
                    visit(*v);
                }
            }
            Self::HamtBranch { children, .. } => children.iter().copied().for_each(visit),
            Self::Queue(q) => {
                q.items.iter().copied().for_each(&mut *visit);
                visit(q.done_d);
                if let FlatQueueStatus::Failed(v) = &q.status {
                    visit(*v);
                }
                for o in &q.offers {
                    visit(o.item);
                    visit(o.deferred);
                }
                for t in &q.takes {
                    visit(t.deferred);
                }
            }
            Self::CliSpec(spec) => each_cli_child(spec, visit),
            Self::Graph(g) => {
                for n in &g.nodes {
                    visit(n.data);
                }
                for e in &g.edges {
                    visit(e.data);
                }
            }
            Self::GraphWalker(w) => {
                w.indices.iter().copied().for_each(&mut *visit);
                w.values.iter().copied().for_each(&mut *visit);
            }
            _ => {}
        }
    }
}

fn each_reason_child(r: &FlatStoredReason, visit: &mut impl FnMut(FlatVal)) {
    match r {
        FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => visit(*v),
        FlatStoredReason::Interrupt { .. } => {}
    }
}

fn each_cli_child(spec: &FlatCliSpec, visit: &mut impl FnMut(FlatVal)) {
    for p in &spec.params {
        visit(p.dictionary);
    }
    if let Some(h) = spec.handler {
        visit(h);
    }
    for (sub, _) in &spec.subcommands {
        each_cli_child(sub, visit);
    }
}
