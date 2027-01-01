//! Ownership insertion for the shared memory IR.
//!
//! This runs after source-to-memory ANF lowering, not as a release-only
//! rewrite of typed expressions. [`lower`] accepts either debug or optimized
//! compiler modules; existing JS/Go codegen still has its own typed-IR path.

mod source;
pub use crate::ir::memory::{code_mut, each_operation_mut};
pub use source::{
    AggregatePolicy, FallbackTarget, LowerError, lower, lower_roots_for_attach_client,
    lower_roots_for_vm, lower_roots_typed, lower_roots_with_aggregates,
    lower_roots_with_declarations, lower_roots_with_declarations_without_list_fuse,
    lower_roots_with_declarations_without_reuse, lower_roots_with_declarations_without_transients,
    lower_roots_with_foreign_bridge, lower_roots_with_stdlib_bridge, lower_with_aggregates,
    lower_with_declarations, lower_without_reuse,
};
#[cfg(not(target_arch = "wasm32"))]
pub use source::{
    apart, lower_roots_specialized, lower_roots_with_declarations_and_fusion_report,
    lower_specialized, specialize_for_vm,
};

use flick_backend_support::perceus as reuse;
#[cfg(test)]
use reuse::copies;
use reuse::insert_fbip_with_hints;
pub use reuse::{Error, insert, insert_fbip, insert_without_reuse, optimize_reuse};

include!("perceus/ownership_tests.rs");
include!("perceus/aggregate_tests.rs");
