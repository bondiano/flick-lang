//! ESM for one module. Expressions become JS expressions; what needs
//! statements (`match`, blocks, branches with statements) is emitted into the
//! current statement list, earlier operands spilled into constants first so
//! that evaluation stays left to right.
//!
//! The code is a document of `flick-pretty` (see [`doc`]), printed once per
//! module: lists that do not fit on their line break one item per line, and
//! source cursors in the document give the source map its exact positions.

/// The cursor mapping the code that follows it to `span`; nothing without
/// source maps.
macro_rules! mark {
    ($gen:expr, $span:expr) => {{
        #[cfg(feature = "source-maps")]
        {
            Some(($gen).mark($span))
        }
        #[cfg(not(feature = "source-maps"))]
        {
            let _ = &$span;
            None
        }
    }};
}

mod adapter;
mod binary;
mod bridge;
mod call;
#[cfg(feature = "release-opt")]
mod call_builtin;
#[cfg(feature = "release-opt")]
mod call_compare;
#[cfg(feature = "release-opt")]
mod call_rt;
mod captures;
mod control;
mod decide;
mod decl;
mod decl_dict;
mod doc;
mod emit;
#[cfg(feature = "release-opt")]
mod eq;
#[cfg(feature = "release-opt")]
mod eq_emit;
mod exports;
mod expr;
mod expr_ops;
mod foreign;
#[cfg(feature = "release-opt")]
mod foreign_classify;
mod function;
mod generator;
mod group;
mod handle;
mod host_bytes;
mod imports;
#[cfg(feature = "release-opt")]
mod in_place;
#[cfg(feature = "release-opt")]
mod inline_loops;
#[cfg(feature = "release-opt")]
mod inline_loops_schema;
#[cfg(feature = "release-opt")]
mod inline_loops_search;
mod items;
mod items_instance;
mod kernel;
mod labels;
#[cfg(feature = "release-opt")]
mod layout;
mod lift;
#[cfg(feature = "release-opt")]
mod list_get_match;
mod literal;
mod local_array;
#[cfg(feature = "release-opt")]
mod local_uncurry;
mod paths;
mod pattern;
#[cfg(feature = "release-opt")]
mod release;
mod services;
mod storage;
#[cfg(feature = "release-opt")]
mod unbox_option;
#[cfg(feature = "release-opt")]
mod unbox_option_check;
#[cfg(feature = "release-opt")]
mod unbox_option_expr;
pub use paths::relative;
mod view;

pub use adapter::{StubItem, adapter_stubs, collect_adapter_stubs, stub_items};
pub(crate) use emit::runtime_exports;
#[cfg(feature = "release-opt")]
pub use foreign::{SyncCandidate, collect_sync_calls, sync_candidate, sync_candidates};
#[cfg(feature = "release-opt")]
pub use layout::{Maker, layouts_of, makers, program_layouts};
#[cfg(feature = "release-opt")]
pub use release::{direct_methods, exported_worker, exported_worker_for};

use crate::effects::bindings;
#[cfg(feature = "release-opt")]
use flick_backend_support::ownership::ModuleOwnershipPlan;
#[cfg(feature = "release-opt")]
use flick_ir::{IrType, TypeDecl};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_pretty::DocumentArena;

use super::tail::{Callee, Target};
use super::{Options, Output, names};
#[cfg(not(feature = "release-opt"))]
use crate::ir::Stmt as IrStmt;
use crate::ir::{Expr, Label, Module};
use doc::{Js, Stmt};
#[cfg(feature = "source-maps")]
use flick_ir::Span;

const RUNTIME: &str = bindings::ADAPTER_PREFIX;

#[cfg(feature = "component")]
/// Module emission format for JavaScript modules.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ModuleFormat {
    #[default]
    Esm,
    Cjs,
    Iife,
}

/// Compiles `module` to ESM (or TypeScript, see [`Options::typescript`]).
pub fn js(module: &Module, options: &Options) -> Output {
    #[cfg(feature = "component")]
    return js_with_format(module, options, ModuleFormat::Esm);
    #[cfg(not(feature = "component"))]
    js_at(module, options, &module.name, &|_, _| None)
}

#[cfg(feature = "component")]
/// Compiles `module` in the requested JavaScript module format (`esm`, `cjs`, or `iife`).
pub fn js_with_format(module: &Module, options: &Options, format: ModuleFormat) -> Output {
    js_at_with_format(module, options, &module.name, &|_, _| None, format)
}

#[cfg(not(feature = "component"))]
pub(crate) fn js_at(
    module: &Module,
    options: &Options,
    physical: &str,
    location: &dyn Fn(&str, &str) -> Option<String>,
) -> Output {
    emit::js_at_inner(module, options, physical, location)
}

#[cfg(feature = "component")]
pub(crate) fn js_at_with_format(
    module: &Module,
    options: &Options,
    physical: &str,
    location: &dyn Fn(&str, &str) -> Option<String>,
    format: ModuleFormat,
) -> Output {
    emit::js_at_inner(module, options, physical, location, format)
}

/// Where a tail call jumps: the function, or the members of its group (see
/// [`group`]), with their arity; the loop variables; the local each
/// parameter of the member being emitted binds, if it is a name.
struct Tail {
    members: Vec<(Target, usize)>,
    /// The member being emitted.
    current: usize,
    vars: Vec<String>,
    binds: Vec<Option<String>>,
    /// In a group, the variable naming the member that runs next.
    state: Option<String>,
    /// The offset variable of each position holding a walked list (see
    /// [`view`]).
    offsets: Vec<Option<String>>,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag is a separate fact about the code being emitted"
)]
struct Gen<'a, 'd> {
    /// Where the documents of the module's code live.
    a: &'d DocumentArena<'d>,
    module: &'a str,
    physical: &'a str,
    location: &'a dyn Fn(&str, &str) -> Option<String>,
    options: &'a Options<'a>,
    /// The current definition's goal, independent of the module's calling convention.
    optimize: Option<flick_ir::OptimizeMode>,
    #[cfg(feature = "component")]
    format: ModuleFormat,
    /// The module's labelled top-level values (see [`Gen::labelled`]).
    labels: &'a BTreeMap<String, Label>,
    #[cfg(feature = "source-maps")]
    /// The Flick name at a cursor, by its mark.
    names: HashMap<usize, String>,
    /// Modules whose exports are used.
    imports: BTreeSet<String>,
    /// Foreign imports: specifier, export, alias.
    foreign: Vec<(String, String, String)>,
    /// Inline foreign bindings: module-level constant alias and JS expression.
    inline_foreign: Vec<(String, String)>,
    runtime: bool,
    effect: bool,
    kernel: bool,
    temps: u32,
    /// Dictionaries in scope: as `Dict::Given` names them, and the parameter.
    givens: Vec<(String, String)>,
    #[cfg(feature = "source-maps")]
    /// The span of each source cursor, by its mark.
    spans: Vec<Span>,
    /// Statements of the block being emitted.
    buf: Vec<Stmt<'d>>,
    /// Inside the generator of a runtime stage, where `yield*` runs a call.
    generator: bool,
    /// Inside a Sync stage, where calls run at once.
    sync: bool,
    /// The list a strict `[for …]` pushes its elements to; `None` in a lazy
    /// one, which yields them.
    collector: Option<String>,
    /// The limit of the lazy `for` being emitted and its count of elements.
    limit: Option<(Js<'d>, String)>,
    /// The owner the next runtime call acquires into, from `Within`.
    owner: Option<String>,
    tail: Option<Tail>,
    /// The groups of mutually tail-recursive functions of the module.
    groups: Vec<group::Group>,
    /// The group and member of each grouped function, by its global name.
    grouped: HashMap<String, (usize, usize)>,
    /// The walked lists in scope, by their JS name: the offset variable and
    /// the loop position (see [`view`]).
    views: HashMap<String, (String, usize)>,
    vars: HashSet<String>,
    /// The `...rest` of a walked list, by its local: the loop position and
    /// the offset it starts at.
    rests: HashMap<String, (usize, String)>,
    /// Release: the top-level functions of the module with a worker taking
    /// all their dictionaries and arguments at once, by name, with `(dicts,
    /// arity, curried_needed)`.
    #[cfg(feature = "release-opt")]
    workers: HashMap<String, (usize, usize, bool)>,
    /// Release: the functions of the module whose workers take a typed array,
    /// and the type parameter it is for (see [`layout`]).
    #[cfg(feature = "release-opt")]
    layouts: HashMap<String, usize>,
    /// The type parameter whose typed array the worker being emitted takes.
    #[cfg(feature = "release-opt")]
    layout: Option<String>,
    /// Release: the methods of the module's canonical instances emitted as
    /// constants of their own, by instance and method.
    #[cfg(feature = "release-opt")]
    direct: HashMap<(String, String), String>,
    /// Release, JS: the plain pure foreigns of the module (see
    /// [`foreign::plain`]), by name, with their arity and import alias.
    #[cfg(feature = "release-opt")]
    direct_foreigns: HashMap<String, (usize, String)>,
    /// Release, JS: pure unbridged foreigns with multi-arg pure callbacks
    /// (#1070): name -> `(arity, alias, callback_arities)`.
    #[cfg(feature = "release-opt")]
    callback_foreigns: HashMap<String, (usize, String, Vec<Option<usize>>)>,
    /// The name each imported module goes by (see [`Gen::alias`]).
    aliases: HashMap<String, String>,
    /// The constructors of the module, which a module alias must not shadow.
    constructors: Vec<String>,
    /// TypeScript types of the exported values, by their JS name.
    #[cfg(any(feature = "component", not(target_arch = "wasm32")))]
    annotations: HashMap<String, String>,
    /// Exported functions whose last stage is Sync, by their JS name, with
    /// how many arguments reach it.
    sync_exports: HashMap<String, usize>,
    has_local_missing_adapter: bool,
    local_adapter_stubs: HashMap<(String, String), String>,
    /// Type declarations of the current module (fallback when `options.types` is `None`).
    #[cfg(feature = "release-opt")]
    module_types: HashMap<&'a str, &'a TypeDecl>,
    /// Per-module `$eq_<n>` helper names generated for closed types in release (#1068).
    #[cfg(feature = "release-opt")]
    eq_helpers: HashMap<IrType, String>,
    /// Statements defining those `$eq_<n>` helpers.
    #[cfg(feature = "release-opt")]
    eq_defs: Vec<Stmt<'d>>,
    /// Hoisted closed dictionary bindings (`key -> (name, is_lazy)`) in release (#1071).
    #[cfg(feature = "release-opt")]
    dict_helpers: HashMap<String, (String, bool)>,
    /// Hoisted closed direct-method bindings (`key -> (name, is_lazy)`) in release (#1071).
    #[cfg(feature = "release-opt")]
    method_helpers: HashMap<String, (String, bool)>,
    /// Module-level statements defining hoisted dictionaries and direct methods (#1071).
    #[cfg(feature = "release-opt")]
    dict_defs: Vec<Stmt<'d>>,
    /// Hoisted service operation bindings (`key -> (name, is_lazy)`) on rt (#1076).
    op_helpers: HashMap<String, (String, bool)>,
    /// Hoisted operation definitions waiting to be emitted before the item that uses them (#1076).
    pending_op_defs: Vec<Stmt<'d>>,
    /// Top-level JS item names already emitted in this module, for eager-safe op hoisting (#1076).
    emitted_items: HashSet<String>,
    /// Enclosing JS function nesting depth, for lifting nested generator stages (#1074).
    fn_depth: usize,
    /// Module-level lifted `function* $g_<n>` definitions (#1074).
    stage_defs: Vec<Stmt<'d>>,
    /// Non-escaping local `List (Option Prim)` bindings stored as `Prim | null`.
    #[cfg(feature = "release-opt")]
    unboxed_option_lists: HashSet<String>,
    /// Local `Option Prim` bindings (JS ident) currently stored as `Prim | null`.
    #[cfg(feature = "release-opt")]
    unboxed_options: HashSet<String>,
    /// Non-escaping local functions (`Stmt::Fun`) emitted uncurried in release, by name -> arity.
    #[cfg(feature = "release-opt")]
    local_uncurried: HashMap<String, usize>,
    /// Hoisted module constants `$c_* = Some <lit>`, mapped to their payload expression.
    #[cfg(feature = "release-opt")]
    hoisted_somes: HashMap<String, Expr>,
    /// Validated per-module ownership, loan, and exclusivity plan in release (`#1678`).
    #[cfg(feature = "release-opt")]
    ownership_plan: ModuleOwnershipPlan,
    /// Active single-level `ControlLoop` frames emitting direct JS `break`/`continue`.
    direct_loops: Vec<control::DirectLoopFrame>,
    /// Nesting depth of emitted JS `switch` statements (which intercept unlabeled `break`).
    switch_depth: usize,
}

impl Gen<'_, '_> {
    fn optimize_body(&self) -> bool {
        self.options.release && self.optimize != Some(flick_ir::OptimizeMode::None)
    }

    #[cfg(feature = "release-opt")]
    fn expand_loops(&self) -> bool {
        self.optimize_body() && self.optimize != Some(flick_ir::OptimizeMode::Size)
    }

    #[cfg_attr(
        not(feature = "release-opt"),
        expect(
            clippy::unused_self,
            reason = "matches release-opt signature for unboxed option queries"
        )
    )]
    fn is_unboxed_option(&self, name: &str) -> bool {
        #[cfg(feature = "release-opt")]
        {
            self.unboxed_options.contains(name)
        }
        #[cfg(not(feature = "release-opt"))]
        {
            let _ = name;
            false
        }
    }
}

#[cfg(not(feature = "release-opt"))]
pub(super) struct BlockScopes;

#[cfg(not(feature = "release-opt"))]
impl Gen<'_, '_> {
    pub(super) fn emit_block_stmts(&mut self, stmts: &[IrStmt], _result: &Expr) -> BlockScopes {
        for stmt in stmts {
            self.stmt(stmt);
        }
        BlockScopes
    }

    #[expect(
        clippy::unused_self,
        reason = "matches release-opt signature for block scope cleanup"
    )]
    pub(super) fn pop_block_scopes(&mut self, _scopes: &BlockScopes) {}
}
