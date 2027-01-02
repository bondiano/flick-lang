//! Core data model for the Flick VM: values, counted heap, causes, record
//! shapes, heap graph snapshots, tier-neutral debugger state, and sandbox
//! capabilities/limits.
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean (zero OS or native
//! codegen crates).

#![forbid(unsafe_code)]
#![allow(
    clippy::many_single_char_names,
    reason = "VM core algorithms use concise mathematical names matching the formal specs"
)]

pub mod accounting;
pub mod arena_block;
pub mod bigint_norm;
pub mod causes;
pub mod cli_data;
pub mod debug;
pub mod dict_labels;
pub mod flat;
#[cfg(not(target_arch = "wasm32"))]
pub mod gpu_stats;
pub mod handler_signals;
pub mod heap;
pub mod heap_snap;
pub mod keyed_slab;
pub mod native_handle;
pub mod outcome;
pub mod plugins_abi;
pub mod plugins_buffers;
pub mod plugins_host;
pub mod record_shapes;
pub mod ref_collection;
pub mod region_invalidator;
pub mod sandbox;
pub mod shared_bytes;
pub mod storage_bytes;

pub use accounting::{
    Accounting, CountingHooks, Fuel, FuelCounter, Unmetered, charge, with_alloc_accounting,
};
pub use arena_block::{ArenaBlock, BufferDesc};
pub use causes::{
    CauseData, CauseToken, DefectClass, DefectCode, DefectSpec, LanguageExit, Reason, StepFailure,
    StoredReason,
};
pub use cli_data::{CliMultiplicity, CliParam, CliSpec};
pub use dict_labels::DictLabelId;
#[cfg(not(target_arch = "wasm32"))]
pub use gpu_stats::GpuRunStats;
pub use heap::{
    ArenaHandle, ArenaView, AsciiState, CellHandle, ClosureParts, CronData, Data, DateTimeData,
    DictionaryValue, DurationData, Error, ExitData, GraphData, GraphEdge, GraphNode,
    GraphWalkerData, Heap, IteratorHandle, IteratorState, LayerData, LazyHandle, LazyState, Object,
    ObjectId, ObjectToken, OwnerHandle, QueueState, QueueStatus, QueueStrategy, RecordFields,
    RecordShape, ReuseKind, SeqData, Stats, StringRef, StringUnits, TimeZoneData,
    TransientSessionData, TrieChild, TrieSessNode, VALUE_SLOT_BYTES, Value, VarHandle,
    charge_fuel_u64, patterns, tag_eq_con_parts, tagged_boundary, value_inline_bytes,
};
pub use keyed_slab::{IdMap, KeyedSlab, StringMap};
#[cfg(not(target_arch = "wasm32"))]
pub use native_handle::NativeFinalizer;
pub use native_handle::NativeHandle;
pub use outcome::{Executed, ExecutionReport, ProgramOutcome, TestCaseResult, next_execution_id};
pub use plugins_abi::{
    HostBound, PluginCallOutcome, PluginError, PluginInvoker, PluginPollOutcome, PluginValue,
    plugin_of,
};
pub use plugins_buffers::{Buffer, BufferHost, BufferView, ByteBuf};
pub use plugins_host::{PluginHostBridge, PluginInputEvent, PluginWindowBridge, PluginWindowSize};
pub use region_invalidator::RegionInvalidator;
pub use sandbox::{Capability, LimitKind};
pub use shared_bytes::SharedBytes;
pub use storage_bytes::{MachineBytes, StorageBytes};
