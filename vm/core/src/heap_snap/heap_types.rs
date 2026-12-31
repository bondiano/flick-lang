//! Wire types for heap graph snapshots stored in a `VmImage`.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CellLayout, CodeId};
use serde::{Deserialize, Serialize};

use super::HeapSnapError;
use crate::shared_bytes::SharedBytes;

/// Dense index into [`HeapSnapshot::objects`].
pub type SnapId = u32;

/// Serialized heap graph of objects reachable from a saved global table.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeapSnapshot {
    pub objects: Vec<SnapNode>,
}

/// One serialized heap object with optional module ownership tag.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapNode {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner_module: Option<String>,
    pub data: SnapObject,
}

/// Serialized representation of [`crate::heap::Value`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapValue {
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
    FloatBits(u64),
    Float32Bits(u32),
    Object(SnapId),
    Cell(SnapId),
    Lazy(SnapId),
    Aggregate {
        tag: String,
        ordinary_fields: usize,
        fields: Vec<SnapValue>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapDictValue {
    Value(SnapValue),
    Getter(SnapValue),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapLayerData {
    Succeed {
        tag: SnapValue,
        implementation: SnapValue,
    },
    Merge {
        left: SnapValue,
        right: SnapValue,
    },
    Empty,
    Context(SnapValue),
    Dynamic {
        memo: bool,
        build: SnapValue,
    },
    Fresh(SnapValue),
    MergeAll(Vec<SnapValue>),
    OrDie(SnapValue),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapLazyState {
    Pending(SnapValue),
    DoneOk(SnapValue),
    DoneCause(SnapId),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapSeqData {
    FromList(SnapValue),
    Generator {
        code: CodeId,
        captures: Vec<SnapValue>,
        limit: Option<usize>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapExitData {
    Success(SnapValue),
    Failure(SnapValue),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapDurationData {
    MillisBits(u64),
    Nanos(String),
    Infinite,
    NegativeInfinite,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapTimeZoneData {
    OffsetBits(u64),
    Named {
        id: String,
        fixed_seconds: Option<i32>,
        is_local: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapDateTimeData {
    pub ms_bits: u64,
    pub zone: Option<SnapTimeZoneData>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapCronData {
    pub tz: SnapTimeZoneData,
    pub fields: [Vec<i32>; 6],
    pub and: bool,
    pub first: [i32; 6],
    pub last: [i32; 6],
    pub next: [Vec<i32>; 6],
    pub prev: [Vec<i32>; 6],
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapGraphNode {
    pub index: i32,
    pub data: SnapValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapGraphEdge {
    pub index: i32,
    pub source: i32,
    pub target: i32,
    pub data: SnapValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapGraphData {
    pub directed: bool,
    pub nodes: Vec<SnapGraphNode>,
    pub edges: Vec<SnapGraphEdge>,
    pub adj: BTreeMap<i32, Vec<i32>>,
    pub radj: BTreeMap<i32, Vec<i32>>,
    pub next_node: i32,
    pub next_edge: i32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapStoredReason {
    Fail(SnapValue),
    Die(SnapValue),
    Interrupt { fiber_id: Option<usize> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapDefectCode {
    NoMatch,
    MissingHandler { effect: String, op: String },
    IntDivisionByZero { remainder: bool },
    BigIntNegativeExponent,
    BigIntNonIntegralNumber,
    BigIntInvalidString,
    BigIntUndefined,
    ArenaOwnerClosed,
    ArenaClosed,
    ResumeTwice,
    LazyCycle,
    Todo(String),
    Assert(String),
    RangeError(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapCliMultiplicity {
    Required,
    Optional,
    Many,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapCliParam {
    pub flag: bool,
    pub label: String,
    pub aliases: Vec<String>,
    pub help: String,
    pub multi: SnapCliMultiplicity,
    pub dictionary: SnapValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SnapCliSpec {
    pub name: String,
    pub description: String,
    pub params: Vec<SnapCliParam>,
    pub subcommands: Vec<(Self, String)>,
    pub handler: Option<SnapValue>,
}

/// Serialized representation of serializable [`crate::heap::Data`] heap objects.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SnapObject {
    String(String),
    Utf16(Vec<u16>),
    Bytes(SharedBytes),
    JsonNull,
    BigDecimal {
        value: String,
        scale: i64,
    },
    RegExp {
        pattern: String,
        flags: String,
        global: bool,
    },
    BigInt(String),
    Label(String),
    ServiceTag {
        key: String,
    },
    Tagged {
        tag: String,
        ordinary_fields: usize,
        fields: Vec<SnapValue>,
        layout: Option<CellLayout>,
    },
    ListSlice {
        backing: SnapValue,
        offset: usize,
        len: usize,
    },
    BoxedAggregate {
        layout: Option<CellLayout>,
        value: Box<SnapValue>,
    },
    Record(Vec<(String, SnapValue)>),
    Dictionary(Vec<(String, SnapDictValue)>),
    Closure {
        code: CodeId,
        captures: Vec<SnapValue>,
    },
    Task {
        code: CodeId,
        captures: Vec<SnapValue>,
    },
    Cell {
        contents: Option<SnapValue>,
    },
    Lazy {
        local_owner: Option<usize>,
        state: Option<SnapLazyState>,
    },
    Seq(SnapSeqData),
    Layer(SnapLayerData),
    Context(BTreeMap<String, SnapValue>),
    ContextRef {
        key: String,
        default_fn: SnapValue,
    },
    CapturedEnv {
        services: Vec<SnapValue>,
        refs: BTreeMap<String, SnapValue>,
    },
    Exit(SnapExitData),
    ExitTask(SnapExitData),
    MaskedTask {
        target_mask: usize,
        task: SnapValue,
    },
    Cause {
        reasons: Vec<SnapStoredReason>,
        trace: Option<SnapValue>,
    },
    CauseReason(SnapStoredReason),
    Defect(SnapDefectCode),
    Duration(SnapDurationData),
    DateTime(SnapDateTimeData),
    TimeZone(SnapTimeZoneData),
    Cron(Box<SnapCronData>),
    Graph(Box<SnapGraphData>),
    GraphWalker {
        indices: Vec<SnapValue>,
        values: Vec<SnapValue>,
    },
    CliSpec(Box<SnapCliSpec>),
    CliMulti(SnapCliMultiplicity),
    HamtLeaf {
        hash: u32,
        entries: Vec<(SnapValue, SnapValue)>,
    },
    HamtBranch {
        bitmap: u32,
        children: Vec<SnapValue>,
    },
}

/// Identifies VM-internal constructor tags that back live OS/host resources
/// and must never be serialized into or forged by a VM image.
pub fn host_resource_tag_kind(tag: &str) -> Option<&'static str> {
    match tag {
        "$vm_gpu_device" => Some("GPU device"),
        "$vm_gpu_queue" => Some("GPU queue"),
        "$vm_gpu_buffer" => Some("GPU buffer"),
        "$vm_gpu_texture" => Some("GPU texture"),
        "$vm_gpu_texture_view" => Some("GPU texture view"),
        "$vm_gpu_sampler" => Some("GPU sampler"),
        "$vm_gpu_readback" => Some("GPU readback"),
        "$vm_gpu_shader_module" => Some("GPU shader module"),
        "$vm_gpu_bind_group_layout" => Some("GPU bind group layout"),
        "$vm_gpu_pipeline_layout" => Some("GPU pipeline layout"),
        "$vm_gpu_bind_group" => Some("GPU bind group"),
        "$vm_gpu_render_pipeline" => Some("GPU render pipeline"),
        "$vm_gpu_submission" => Some("GPU submission"),
        "$vm_window" => Some("window"),
        "$vm_frame" => Some("frame"),
        "$vm_file" => Some("open file handle"),
        "$vm_fs_file" => Some("open filesystem file handle"),
        "$vm_process" => Some("live child process handle"),
        "$vm_socket" | "$vm_tcp" | "$vm_udp" => Some("open socket handle"),
        "$vm_timer" => Some("live timer handle"),
        "$vm_host_handle" | "HostHandle" => Some("host handle"),
        "$vm_cmd_single" | "$vm_cmd_pipe" => None,
        other if other.starts_with("$vm_") => Some("VM host resource"),
        _ => None,
    }
}

impl HeapSnapshot {
    /// Collects every `CodeId` referenced by serialized closures, tasks, or generators.
    pub fn referenced_codes(&self) -> BTreeSet<CodeId> {
        let mut codes = BTreeSet::new();
        for node in &self.objects {
            match &node.data {
                SnapObject::Closure { code, .. }
                | SnapObject::Task { code, .. }
                | SnapObject::Seq(SnapSeqData::Generator { code, .. }) => {
                    codes.insert(*code);
                }
                _ => {}
            }
        }
        codes
    }

    /// Remaps every `CodeId` inside closure/task/generator objects using `map`.
    pub fn remap_codes(&mut self, map: &BTreeMap<CodeId, CodeId>) -> Result<(), HeapSnapError> {
        for node in &mut self.objects {
            match &mut node.data {
                SnapObject::Closure { code, .. }
                | SnapObject::Task { code, .. }
                | SnapObject::Seq(SnapSeqData::Generator { code, .. }) => {
                    *code = *map.get(code).ok_or_else(|| {
                        HeapSnapError::Corrupt(format!("missing code mapping for CodeId {code}"))
                    })?;
                }
                _ => {}
            }
        }
        Ok(())
    }
}
