use std::collections::HashSet;

use flick_ir::{
    Adapter, Constructor, ForeignMode, InlineHint, NoAlloc, OptimizeMode, StorageOwner,
};
use serde::{Deserialize, Serialize};

use super::{ForeignOwnerPolicy, Owner, Typing};
use crate::diagnostics::Diagnostic;
#[cfg(not(target_arch = "wasm32"))]
use crate::iface::Entity;
use crate::source::Span;
use crate::syntax::fields::FieldMode;
#[cfg(feature = "ide")]
use crate::types::Elem;
use crate::types::classes::{self, Dict};
use crate::types::ffi::PendingForeign;
use crate::types::gadt::branch::as_field_given;
use crate::types::gadt::row_facts::Equation;
#[cfg(not(target_arch = "wasm32"))]
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::{Stage, Type};

/// A source range of the module being checked.
pub type Range = (u32, u32);

/// A pending constructor use before the module is solved: `(range, ctor_entity, kinded_type_args)`.
#[cfg(not(target_arch = "wasm32"))]
pub(in crate::types) type PendingConUse = (Range, Entity, Vec<(Kind, Type)>);

#[cfg(feature = "ide")]
/// One service obligation escaping a `result { … }` block before rows settle:
/// `(actual_row, excluded_labels, scope_region)`.
pub(crate) type PendingResultService = (Type, Vec<Elem>, Option<Type>);

pub fn range(span: Span) -> Range {
    (span.start, span.end)
}

/// What the attributes of top-level functions say about their code.
#[derive(Debug, Default)]
pub struct FunctionMarks {
    /// The `@inline` hint of each function that has one.
    pub inline: Vec<(String, InlineHint)>,
    /// The explicit optimization mode of each annotated function.
    pub optimize: Vec<(String, OptimizeMode)>,
    /// The `@no_alloc` demand of each function that has one.
    pub no_alloc: Vec<NoAlloc>,
}

/// Checked layout of a fresh shallow update (`{ ...r; f = v }`) on a mutable
/// or atomic storage record.
#[derive(Debug, Clone)]
pub struct StorageSpreadInfo {
    pub owner: StorageOwner,
    pub slots: Vec<(String, FieldMode)>,
}

#[cfg(feature = "ide")]
/// Lexical owner metadata for hover and refactoring on `defer` / `errdefer`.
#[derive(Debug, Clone)]
pub struct DeferInfo {
    /// Span of the selected explicit `scope` keyword.
    pub owner_span: Span,
    /// Full byte range of the selected explicit `scope` expression.
    pub owner_node: Range,
    /// Optional explicit owner name (`scope name { … }`).
    pub owner_name: Option<String>,
    /// Whether the statement is `errdefer` (`true`) or `defer` (`false`).
    pub is_errdefer: bool,
}

/// A conversion selected for known endpoints, with its solved dictionary.
#[derive(Debug, Clone)]
pub struct Coercion {
    pub method: String,
    pub dict: Dict,
}

/// What `===` compares for an `==` (see [`Typing::identity_eq`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Identity {
    Value,
    Tag,
}

/// Direct built-in lowering for `xs[i]` / `arr[i]` / `arr[i] = v` (`#2282`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexWorker {
    /// Pure `Instances.item_at index list` (`Stage::Pure`).
    ListGet,
    /// Local `Local.Array.get_option arr index` (`Stage::Sync`).
    LocalArrayGet,
    /// Checked `Local.Array.set` / `Local.Array.get` (`{mut s; IndexError}`).
    LocalArrayMut,
    /// Proven direct read (`List.get`, `Bytes.get`, `Chunk.get`, `Buffer.get`, `HashMap.get`).
    Proven(Lang),
}

/// Shape of a compiler-generated structural `Default` instance for tuples or
/// closed records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefaultShape {
    Tuple(usize),
    Record(Vec<String>),
}

/// How a `foreign` is called: its arrows, the dictionaries it takes and
/// what its metadata says.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ForeignInfo {
    /// Scope explicitly declared on each original source arrow.
    #[serde(default)]
    pub scoped_stages: Vec<bool>,
    #[serde(default)]
    pub owner_result: Option<Box<ForeignOwnerPolicy>>,
    pub stages: Vec<bool>,
    pub dicts: usize,
    /// `arity n`, when written.
    pub arity: Option<usize>,
    /// The `catch` mapping expression.
    pub catch: Option<Range>,
    pub adapter: Adapter,
    /// Whether each parameter `0..arity` has head type `List a` (after WHNF
    /// alias expansion). Used by in-process backend adapter validation on
    /// platforms where `Foreign.ty` is not populated.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub list_params: Vec<bool>,
    /// How the host is called: the mode as written, else as the signature tells.
    pub mode: ForeignMode,
}

impl ForeignInfo {
    /// The JS arguments: `arity n`, or the stages up to the first runtime one.
    pub fn js_arity(&self) -> usize {
        self.arity.unwrap_or_else(|| {
            self.stages
                .iter()
                .position(|&runtime| runtime)
                .map_or(self.stages.len(), |i| i + 1)
        })
    }
}

/// Constraints that are solved by the region checker, and the equalities a
/// GADT branch assumes, pass no dictionary.
pub fn passes_dictionary(constraint: &Type) -> bool {
    let class = |item| classes::args_of(constraint, item).is_some();
    !class(Lang::Outlives)
        && classes::overlay_args(constraint).is_none()
        && !class(Lang::Provided)
        && !class(Lang::Detached)
        && !class(Lang::NoControl)
        && !class(Lang::Dup)
        && !class(Lang::Discard)
        && !class(Lang::Send)
        && !class(Lang::Share)
        && !class(Lang::DeepImmutable)
        && !class(Lang::TypeEq)
        && Equation::from_given(constraint).is_none()
        && as_field_given(constraint).is_none()
}

impl Typing {
    /// Where a dictionary is passed, known once the module is solved and
    /// before `finish_typing` sorts the dictionaries into `dicts`.
    pub(in crate::types) fn dictionary_sites(&self) -> HashSet<Range> {
        self.pending_dicts.iter().map(|(at, _, _)| *at).collect()
    }

    /// The dictionaries passed within `range`, each with where it is.
    pub(in crate::types) fn dictionaries_in(
        &self,
        range: Range,
    ) -> impl Iterator<Item = (Range, &Dict)> {
        let (start, end) = range;
        (self.pending_dicts.iter())
            .filter(move |(at, _, _)| at.0 >= start && at.1 <= end)
            .map(|(at, _, dict)| (*at, dict))
    }

    pub(crate) fn pending_foreign_diagnostics(&self) -> Vec<Diagnostic> {
        self.pending_foreigns
            .iter()
            .map(PendingForeign::diagnostic)
            .collect()
    }

    pub fn uses_owner(&self, owner: Owner) -> bool {
        self.owners.values().any(|o| *o == owner)
    }
}

/// What a name refers to. Locals are known to the lowering by scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ref {
    Local,
    /// A public value field of the lexically opened `Module Sig` local.
    PackedField {
        binder: String,
        field: String,
    },
    /// A top-level `let` or `foreign` of `module`.
    Value {
        module: String,
        name: String,
    },
    /// A class method: a field of the dictionary of the first constraint.
    Method {
        module: String,
        name: String,
    },
    Constructor(Constructor),
    /// `S.op`: the service is looked up at the first runtime stage.
    Operation {
        service: String,
        name: String,
        stages: Vec<Stage>,
    },
    /// A service named as a value: `Layer.succeed Clock …`.
    ServiceTag(String),
}

/// The scopes around a call, as their regions and `scope` expressions,
/// innermost last.
pub(in crate::types) type OpenScopes = Vec<(u32, Range)>;

/// Call inside a pure/local stage that may need `StorageOp::AtOnce` unless
/// dispatched to `@pure_impl` or settled to pure.
pub(in crate::types) type AtOnceSite = (Option<Range>, Option<super::super::ty::Effects>);

/// Reference to a value with `@pure_impl` helpers and its chained steps.
#[derive(Debug, Clone)]
pub(in crate::types) struct PendingPureImpl {
    pub ref_range: Range,
    pub module: String,
    pub candidates: Vec<(String, super::super::ty::Type)>,
    pub instantiated_ty: super::super::ty::Type,
    pub tag_id: Option<u32>,
    pub steps: Vec<(Range, Range, bool)>,
    pub givens: Vec<super::super::ty::Type>,
}

/// Which `Buffer.Stack` constructor a verified call site invokes (`#2038`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StackBufferCallKind {
    Make,
    WithBuffer,
    WithBudget,
}

/// Statically verified host-stack buffer allocation metadata recorded by
/// `types::stack_buffers` and consumed by IR lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackBufferSite {
    pub kind: StackBufferCallKind,
    pub elem_width: u8,
    pub align: u32,
    pub count: u32,
    pub region: Option<String>,
}
