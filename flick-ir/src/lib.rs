//! The typed IR of the Flick compiler: a checked module with everything a
//! backend must not guess made explicit. The compiler builds it; backends,
//! the reference model and tools read it.

pub mod bridge_plan;
pub mod cbor;
mod data;
mod dict;
mod exports;
mod expr;
mod expr_clone;
mod expr_eq;
mod expr_serialize;
mod float;
mod foreign;
mod handler;
mod inline;
mod instance;
mod lang;
pub mod memory;
mod num;
mod op;
mod order;
mod ownership;
mod program;
mod projection;
mod span;
mod spelling;
mod stage;
mod storage;
mod ty;
mod validate;
mod visit;
pub mod vm_profile;

pub use data::{
    Constructor, ConstructorDecl, EnumLit, ForeignTypeForm, JsClass, Rep, TypeDecl, TypeName,
};
pub use dict::Dict;
pub use exports::{Exported, Exports, HostExport, NoAlloc, Reexport};
pub use expr::{
    Arm, BinOp, Expr, ExprKind, Initialization, Item, ItemKind, Label, Lit, Module, Param, Pat,
    Prefix, RecordField, Stmt, operation_arity,
};
pub use foreign::{
    Adapter, AdapterArg, BackendAdapter, Binding, Copies, Foreign, ForeignMode, InlineCode,
    ResultAdapter, Retention, Shape,
};
pub use handler::{Handled, Handler, OpArm};
pub use inline::{InlineHint, OptimizeMode};
pub use instance::{GenericInfo, InstanceInfo, default_method};
pub use lang::{Lang, LangItem, Namespace, STRUCTURAL};
pub use num::{Arith, Num, NumKind};
pub use op::OpClass;
pub use order::{
    apply_order, cmp_utf16, sort_by_str, sort_by_utf16, sort_indices, sort_strings_utf16,
    utf16_sorted_indices,
};
pub use ownership::{
    OWNERSHIP_EVIDENCE_VERSION, OwnershipCapability, OwnershipEvidence, OwnershipFact,
    OwnershipSite, OwnershipSummary, ParamOwnership, ParamRetention, ResultOwnership,
    SubobjectPath, SubobjectStep,
};
pub use program::{
    Error, InFiles, LazyModule, ModuleFacts, ModuleRef, ModuleView, Program, ProgramView, VERSION,
};
#[cfg(feature = "cbor")]
pub use program::{from_cbor, from_cbor_slice, to_cbor};
pub use projection::{PROJECTION_DEPTH, PROJECTION_VERSION, Projection, projection_path};
pub use span::{FileId, FileMap, Span};
pub use spelling::{is_big_integer, is_name};
pub use stage::{Lift, Stage};
pub use storage::{
    ARENA_MODULE, ATOMIC_PROGRESS_COOPERATIVE, ATOMIC_PROGRESS_SCALAR_LOCK_FREE,
    ATOMIC_PROGRESS_SNAPSHOT_CONDITIONAL, AtomicAccess, BUFFER_POOL_MODULE, ByteOrder,
    DeviceDirection, HOST_STACK_CAPABILITY, MEMORY_EVIDENCE_VERSION, MemoryEvidence, MemoryPlace,
    MemoryProperty, MemoryRange, NO_ALLOC_CAPABILITY, PRIVATE_STORAGE_CAPABILITIES,
    STORAGE_CAPABILITY_VERSION, STORAGE_PUBLICATION_CAPABILITY, STORAGE_PUBLICATION_GC_STRATEGY,
    STORAGE_PUBLICATION_RC_STRATEGY, STORAGE_REUSE_CAPABILITY, StorageExpr, StorageFieldMode,
    StorageLayout, StorageOp, StorageOrder, StorageOwner, VM_FRAME_CAPABILITY,
};
pub use ty::{Constraint, IrType, Quantified, TypeInterner, TypeRef};
pub use validate::{ModuleChecker, validate, validate_view};

pub(crate) mod sort {
    use std::cmp::Ordering;

    pub(crate) fn sort_dyn<T>(slice: &mut [T], cmp: &mut dyn FnMut(&T, &T) -> Ordering) {
        slice.sort_by(cmp);
    }
}
