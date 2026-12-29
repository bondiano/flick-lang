//! Flat 64-bit NaN-boxed values, compact inline heap, and tag/field interners
//! used by the Flick bytecode Engine.

pub mod abi_bridge;
mod arena_views;
pub mod c_struct;
mod cells;
pub mod cold;
mod compare;
mod deferred_drop;
pub mod dictionaries;
mod flat_item_edits;
mod flat_items;
pub mod heap;
pub mod interners;
mod iterators;
pub mod layout;
pub mod list_append;
mod list_append_fresh;
pub mod marshal;
pub mod marshal_cold;
mod marshal_deep;
pub mod marshal_export;
pub mod marshal_export_cold;
#[cfg(feature = "native-heap")]
mod native;
#[cfg(feature = "native-heap")]
pub mod native_cells;
#[cfg(feature = "native-heap")]
pub mod native_objects;
#[cfg(feature = "native-heap")]
pub mod native_strings;
pub mod ops;
pub mod ops_arena_block;
pub mod ops_closure;
pub mod ops_engine;
mod ops_equal;
pub mod ops_hamt;
pub mod ops_kernel;
pub mod ops_kernel_context;
pub mod ops_kernel_layers;
pub mod ops_kernel_layers_static;
pub mod ops_kernel_lazy;
pub mod ops_queue;
pub mod ops_record;
pub mod ops_reuse;
pub mod ops_runtime;
pub mod ops_strings;
mod ops_unpack;
pub mod patterns;
mod patterns_checks;
mod patterns_test;
mod plugin_values;
mod ref_collection;
pub mod scratch_arena;
pub mod transient_session;
pub mod val;

#[cfg(test)]
mod abi_bridge_tests;
#[cfg(test)]
mod c_struct_tests;
#[cfg(test)]
mod flat_items_tests;
#[cfg(test)]
mod marshal_deep_tests;
#[cfg(test)]
mod tests;

pub use dictionaries::{DictEntries, DictShapeId};
pub use flat_item_edits::ListOut;
pub use heap::{FlatCause, FlatHeap, FlatId, FlatStats, HeapIdentity};
pub use interners::{
    FieldId, FlatRecordShape, ShapeId, TAG_ERR, TAG_LIST, TAG_MATCH, TAG_NONE, TAG_OK,
    TAG_ORDERING_EQ, TAG_ORDERING_GT, TAG_ORDERING_LT, TAG_SOME, TAG_TUPLE, TagId, field_table_len,
    intern_field, intern_shape, intern_tag, shape_fields, tag_table_len,
};
pub use layout::*;
pub use marshal::{
    MarshalInState, MarshalOutState, export_cause, export_value, import_cause, import_value,
};
pub use ops::tagged_header;
pub use ops_kernel_lazy::FlatListIterBranch;
pub use ops_runtime::FlatReason;
pub use scratch_arena::FlatScratchStats;
pub use val::FlatVal;
