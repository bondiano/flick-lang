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

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive ColdObject child slot traversal"
    )]
    pub fn push_children(&self, out: &mut Vec<FlatVal>) {
        match self {
            Self::LocalArray { fields, .. }
            | Self::LargeTagged { fields, .. }
            | Self::LargeRecord { fields, .. }
            | Self::LargeAggregate { fields, .. } => out.extend(fields.iter().copied()),
            Self::CStruct(data) => out.extend(data.boxed.iter().copied().filter(|v| v.is_ptr())),
            Self::Cell { contents, .. } => out.extend(contents.iter().copied()),
            Self::Arena { contents, .. } => out.extend(contents.iter().copied()),
            Self::Lazy {
                state: Some(st), ..
            } => match st {
                FlatLazyState::Pending(v)
                | FlatLazyState::DoneOk(v)
                | FlatLazyState::DoneCause(v) => out.push(*v),
                FlatLazyState::Running { task, .. } => out.push(*task),
                FlatLazyState::RunningLocal { task } => out.extend(task.iter().copied()),
            },
            Self::Iterator { state, .. } => match state {
                FlatIteratorState::List { backing, .. } => out.push(*backing),
                FlatIteratorState::Generator { .. } | FlatIteratorState::Exhausted => {}
            },
            Self::Seq(seq) => match seq {
                FlatSeqData::FromList(v) => out.push(*v),
                FlatSeqData::Generator { captures, .. } => out.extend(captures.iter().copied()),
            },
            Self::Exit(ex) | Self::ExitTask(ex) => match ex {
                FlatExitData::Success(v) | FlatExitData::Failure(v) => out.push(*v),
            },
            Self::Cause(c) => {
                out.extend(c.trace);
                for r in &c.reasons {
                    push_reason_children(r, out);
                }
            }
            Self::CauseReason(r) => push_reason_children(r, out),
            Self::RecoveryResult { selected, .. } => out.extend(selected.iter().copied()),
            Self::Context(map) => out.extend(map.values().copied()),
            Self::ContextRef { default_fn, .. } => out.push(*default_fn),
            Self::Layer(l) => match l {
                FlatLayerData::Succeed {
                    tag,
                    implementation,
                } => {
                    out.push(*tag);
                    out.push(*implementation);
                }
                FlatLayerData::Merge { left, right } => {
                    out.push(*left);
                    out.push(*right);
                }
                FlatLayerData::Context(v)
                | FlatLayerData::Dynamic { build: v, .. }
                | FlatLayerData::Fresh(v)
                | FlatLayerData::OrDie(v) => out.push(*v),
                FlatLayerData::MergeAll(items) => out.extend(items.iter().copied()),
                FlatLayerData::Empty => {}
            },
            Self::Task { captures, .. } | Self::LargeClosure { captures, .. } => {
                out.extend(captures.iter().copied());
            }
            Self::MaskedTask { task, .. } => out.push(*task),
            Self::CapturedEnv { services, refs } => {
                out.extend(services.iter().copied());
                out.extend(refs.values().copied());
            }
            Self::Dictionary { entries } => {
                for (_, val) in entries {
                    match val {
                        FlatDictVal::Value(v) | FlatDictVal::Getter(v) => out.push(*v),
                    }
                }
            }
            Self::BoxedAgg { value, .. } => out.push(*value),
            Self::HamtLeaf { entries, .. } => {
                for (k, v) in entries {
                    out.push(*k);
                    out.push(*v);
                }
            }
            Self::HamtBranch { children, .. } => out.extend(children.iter().copied()),
            Self::Queue(q) => {
                out.extend(q.items.iter().copied());
                out.push(q.done_d);
                if let FlatQueueStatus::Failed(v) = &q.status {
                    out.push(*v);
                }
                for o in &q.offers {
                    out.push(o.item);
                    out.push(o.deferred);
                }
                for t in &q.takes {
                    out.push(t.deferred);
                }
            }
            Self::CliSpec(spec) => push_cli_children(spec, out),
            Self::Graph(g) => {
                for n in &g.nodes {
                    out.push(n.data);
                }
                for e in &g.edges {
                    out.push(e.data);
                }
            }
            Self::GraphWalker(w) => {
                out.extend(w.indices.iter().copied());
                out.extend(w.values.iter().copied());
            }
            _ => {}
        }
    }
}

fn push_reason_children(r: &FlatStoredReason, out: &mut Vec<FlatVal>) {
    match r {
        FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => out.push(*v),
        FlatStoredReason::Interrupt { .. } => {}
    }
}

fn push_cli_children(spec: &FlatCliSpec, out: &mut Vec<FlatVal>) {
    for p in &spec.params {
        out.push(p.dictionary);
    }
    if let Some(h) = spec.handler {
        out.push(h);
    }
    for (sub, _) in &spec.subcommands {
        push_cli_children(sub, out);
    }
}
