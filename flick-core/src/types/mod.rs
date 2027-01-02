//! Kinds, the type core and classes:
//! kind checking, bidirectional type checking against the full signature of
//! every named function, higher-rank `forall` with predicative instantiation,
//! exact records with row polymorphism, exhaustive `match`, and generalization
//! of provably pure bindings only; effects, expected errors, services and
//! layers; classes, instances, row primitives and `deriving`; regions and
//! the captures of closures. Rules:
//! `docs/src/content/docs/reference/types.md`, `docs/src/content/docs/reference/effects.md`,
//! `docs/src/content/docs/reference/services.md`, `docs/src/content/docs/reference/classes.md`,
//! `docs/src/content/docs/reference/regions.md`.
//!
//! The checker reads the concrete tree after name resolution; other modules
//! are known only through their [`Interface`], which this phase fills with
//! the types and kinds of the exports.

use std::mem;

mod abi;
mod applicative_do;
mod assumed_pure;
mod awaitable;
mod binary;
mod bindings;
mod braced_branch;
mod builtin_sources;
mod builtins;
#[cfg(not(slim))]
mod c_forms;
#[cfg(test)]
mod cache_test_support;
mod call_args;
mod calls;
mod cells;
pub(crate) mod children;
mod class_members;
mod classes;
mod comprehension;
mod const_eval;
mod convert;
mod debug;
mod decls;
mod detached;
mod display;
mod do_notation;
mod effects;
mod elem;
mod enums;
mod env;
mod erased;
mod error_match;
mod exhaust;
mod exports;
mod facts;
mod ffi;
mod func_ref;
mod gadt;
mod generalize;
pub mod handle;
mod handlers;
mod holes;
mod host_exports;
#[cfg(test)]
mod host_exports_tests;
pub mod hot_swap;
mod indexing;
mod infer;
mod inline_hints;
mod instances;
mod interpolation;
#[cfg(not(slim))]
mod ir_type_decl_helpers;
#[cfg(not(slim))]
mod ir_type_decls;
#[cfg(not(slim))]
mod ir_types;
mod irrefutable;
mod kind_query;
mod kinds;
mod no_alloc;
mod own;
mod pure_impls;
pub use kind_query::{
    TypeQueryOptions, TypeQueryReport, TypeQueryStatus, evaluate_type_query, format_kind_scheme,
    infer_type_kind,
};
mod labels;
pub mod lang;
mod lazy;
mod let_lazy;
#[cfg(test)]
mod lint_tests;
mod lints;
mod local_storage;
mod module_contract;
mod module_signature;
mod mutation;
pub(crate) mod named;
mod open_blocks;
mod optional_paths;
mod options;
mod ownership;
mod passes;
#[cfg(test)]
mod use_tests;
pub(crate) use module_signature::normalize_module_interface;
mod stack_buffers;
mod static_modules;
mod static_reservations;
pub(crate) use module_contract::{
    Mismatch as ModuleMismatch, check as check_module_contract,
    local_dictionaries as module_local_dictionaries,
};
mod contracts;
mod expression_fact;
mod origin;
mod patterns;
mod pipes;
mod proof_bundles;
mod proof_data;
mod proof_decls;
mod proof_lemmas;
mod proofs;
mod qualified;
pub(crate) use qualified::unknown_module_named;
mod implicit;
mod question;
mod ranges;
#[cfg(feature = "ide")]
mod rec_edits;
mod record_spread;
mod records;
mod recursion;
mod redundant;
mod regions;
mod report;
mod route_template;
mod row_functions;
mod rows;
mod schemas;
mod sections;
mod server;
mod services;
mod settle;
mod shown;
mod siblings;
mod signature_lints;
mod stub;
mod sugar_lints;
mod suspended;
pub mod symbol_case;
mod tags;
mod toplevel;
mod ts_forms;
mod ty;
mod type_let;
mod typing;
mod unify;
mod variance;
mod watched;
pub mod wire;

#[cfg(not(slim))]
pub use crate::logic::{ProofSearchRequest, ProofSearchResult, ProofSearchStatus};
use crate::plugin::expansion::Expansion;
pub use crate::syntax::structure::{ProviderLists, RequireSignatures, ShortFunctions, Thresholds};
pub use applicative_do::{and_keys, group_key, pure_argument};
pub use bindings::{LetParts, let_parts, signature_name};
#[cfg(not(slim))]
pub(crate) use builtins::Before;
use builtins::builtin_env;
#[cfg(test)]
pub(crate) use builtins::check_sources;
#[cfg(not(slim))]
pub(crate) use builtins::problem_of;
#[cfg(not(slim))]
pub use builtins::{
    BuiltinRead, Checked, builtin_reads, check_after, check_builtins_at, install_builtins_read,
    take_builtins,
};
pub use builtins::{
    STD_PRELUDE, builtin_sources, builtins, builtins_of, check_each, check_one_for_lowering,
    implicit_go_bindings, implicit_package_abi, implicit_package_of, implicit_target_dependencies,
    install_builtins, install_builtins_of_both, official_modules_named, sees_module, std_prelude,
};
pub use class_members::class_defaults;
use classes::capability::unreviewed_claims;
pub(crate) use classes::capability::{is_storage_capability_name, kind_supports_capability};
#[cfg(not(slim))]
pub(crate) use classes::split as split_class_head;
pub(crate) use classes::super_slot;
pub use classes::{
    CoercedMethod, Dict, DictCoercion, Match, STRUCTURAL, ViaDirection, ViaInstance, ViaMethod,
    ViaTransport, match_type, which,
};
pub use comprehension::{comprehension, for_parts};
pub use contracts::ContractInfo;
pub use convert::is_type;
pub(crate) use display::show_signature_external_qualified;
pub use display::{
    TypeToken, show_kind_tokens, show_signature, show_signature_tokens, show_type, show_type_tokens,
};
pub use do_notation::{bind_key, guard_key};
pub use elem::{Atom, Elem};
pub use env::{
    Abi, CapabilityContract, EnumLit, Form, Fundep, Instance, JsClass, ModuleNominalKind,
    ModuleRequirement, ModuleSignature, Rep, TypeDef,
};
pub use ffi::*;
pub use gadt::branch::dict_local;
pub use gadt::scheme::{built, is_indexed, written_dicts};
pub use generalize::without_value_captures;
#[cfg(feature = "ide")]
pub(crate) use handlers::catch_to_try_text;
pub use holes::{app_hole, has_hole};
pub use implicit::{
    ImplicitPackage, absent_package_of, enter_packages, has_implicit_packages, is_built_in_package,
    is_untrusted_package, official_package_of, packages_outline, roles_mismatch,
    set_implicit_packages, with_uses, world_digest,
};
#[cfg(feature = "native-project")]
pub use implicit::{flick_version_mismatch, read_package};
pub use interpolation::{hole_key, holes};
pub use kinds::Kind;
#[cfg(feature = "ide")]
pub(crate) use lints::canonical::{
    has_excluded_construct, is_compound_expr, placeable as section_placeable,
    section_text as format_section_text,
};
#[cfg(not(slim))]
pub(crate) use local_storage::slot_parts;
#[cfg(feature = "ide")]
pub(crate) use local_storage::{field_payload, stored_record};
#[cfg(not(slim))]
pub(crate) use options::ModuleFileLookup;
pub use options::{Limits, Options, PluginAttribute};
pub use own::{
    apart, official_module, official_qualifier, own_id, own_path, owner_of, packaged, reference,
    written,
};
pub use ownership::Lends;
pub use patterns::is_pattern;
pub use pipes::{
    applied_order, composed_key, composition, param_key, result_key, right_application,
};
pub use proof_bundles::{named_subject, record};
pub use proof_decls::{
    Bundle, GoalSyntax, GoalType, Law, LawObligation, ProofEvidence, ProofInfo, ProofStatus,
    goal_syntax,
};
pub use question::Question;
pub use ranges::range_list;
pub use records::accessor_keys;
pub(crate) use recursion::groups::FunctionGroups;
pub use schemas::companion_name;
pub use sections::{section_arity, section_holes};
pub(crate) use services::impl_def;
pub use services::{OpClass, Operation};
#[cfg(feature = "ide")]
pub(crate) use ts_forms::describe_targets;
pub(crate) use ts_forms::is_reserved_core_attribute;
pub use ty::level::*;
pub use ty::{
    ArrowStage, Binder, ConName, Effects, Elided, MetaOccurrence, Ownership, ParamName, Row, Scope,
    ScopeId, Stage, Type, fun_stage, stage_of,
};
pub(crate) use type_let::termination::admits as admits_recursion;
pub use type_let::{BudgetKind, CallCost, CostPlace, CostReport, EvalBudget, EvalStats, MAX_CALLS};
pub use typing::{
    AdtCtorLift, Constructor, DataLift, DefaultShape, ForeignInfo, ForeignOwnerNode,
    ForeignOwnerPolicy, GenericInfo, Identity, IndexWorker, InstanceInfo, Lift, Owner,
    OwnerAbstract, OwnerProductivity, OwnerRawHead, OwnerTypeExpr, OwnerTypeKind,
    OwnerTypeTemplates, Range, Ref, StackBufferCallKind, StackBufferSite, StageKey,
    StorageSpreadInfo, Typing, default_method, passes_dictionary,
};
pub use variance::{
    Variance, decl_param_names, format_interface_summary, format_markdown,
    format_parameter_markdown, format_plain,
};
pub(crate) use variance::{param_kinds as variance_param_kinds, valid_exported_variance};
pub use watched::Watched;

use convert::TyVar;
use env::{Builtins, Env};
use kinds::KindStore;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use unify::Store;

use crate::diagnostics::{Code, Diagnostic, Severity, codes};
use crate::iface::{Interface, Namespace};
use crate::numeric::Num;
use crate::plugin::derive::{Derived, derived_classes};
use crate::resolve::Module;
use crate::source::{FileId, Span};
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;

/// Type-checks `module` and stores the types of its exports in `interface`.
/// `imported` gives the interfaces of its imports, `builtins` those of the
/// built-in modules (see [`builtins`]).
pub fn check(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
) -> Vec<Diagnostic> {
    check_typed_with_static_context(
        module,
        imported,
        builtins,
        options,
        interface,
        StaticContext {
            skip_ir_types: true,
            ..StaticContext::default()
        },
    )
    .0
}

/// [`check`], also returning the dictionary each class constraint resolved
/// to, by the span that required it.
pub fn check_with_evidence(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
) -> (Vec<Diagnostic>, Vec<(Span, Dict)>) {
    let (diagnostics, _, evidence) = run(module, imported, builtins, options, interface);
    (diagnostics, evidence)
}

#[cfg(test)]
pub(in crate::types) use cache_test_support::{SolverTelemetry, check_with_cache_mode};

/// [`check`], also returning what code generation needs to know.
pub fn check_typed(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
) -> (Vec<Diagnostic>, Typing) {
    let (diagnostics, typing, _) = run(module, imported, builtins, options, interface);
    (diagnostics, typing)
}

pub(crate) use options::StaticContext;

/// Checks a named result with its static arguments' dictionaries and
/// equality context. Body lookup still uses only the projected interfaces.
pub(crate) fn check_typed_with_static_context(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
    context: StaticContext<'_>,
) -> (Vec<Diagnostic>, Typing) {
    let (diagnostics, typing, _) =
        run_with_static_context(module, imported, builtins, options, interface, context);
    (diagnostics, typing)
}

/// Checks a built-in module for editor queries against the built-in modules
/// before it, allowing the compiler's `@lang` marks in its source.
pub fn check_builtin_typed(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    dependencies: &[Interface],
    options: Options,
    interface: &mut Interface,
) -> (Vec<Diagnostic>, Typing) {
    let known = Builtins::new(dependencies);
    let (diagnostics, typing, _) = run_in(
        module,
        imported,
        &known,
        options,
        interface,
        StaticContext::default(),
    );
    (diagnostics, typing)
}

fn run(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
) -> (Vec<Diagnostic>, Typing, Vec<(Span, Dict)>) {
    run_with_static_context(
        module,
        imported,
        builtins,
        options,
        interface,
        StaticContext::default(),
    )
}

fn run_with_static_context(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
    options: Options,
    interface: &mut Interface,
    context: StaticContext<'_>,
) -> (Vec<Diagnostic>, Typing, Vec<(Span, Dict)>) {
    let owned;
    let builtins = if let Some(by_class) = builtins::are_builtins(builtins) {
        builtin_env(by_class)
    } else {
        owned = Builtins::new(builtins);
        &owned
    };
    let (mut diagnostics, typing, evidence) =
        run_in(module, imported, builtins, options, interface, context);
    // only the built-in modules, which `run_in` checks directly, mark lang
    // items
    for attribute in lang::attributes(module.tree) {
        if lang::lang_of(attribute, module.text).is_none() {
            continue;
        }
        let (start, end) = attribute.range();
        diagnostics.push(Diagnostic::error(
            codes::R016,
            "`@lang` marks what the compiler relies on, in the built-in modules only",
            Span::new(module.file, start, end),
        ));
    }
    diagnostics.extend(unreviewed_claims(module.tree, module.text, module.file));
    (diagnostics, typing, evidence)
}

include!("run.rs");

include!("beside_syntax.rs");

/// A value in scope inside a declaration.
#[derive(Debug, Clone)]
struct Local {
    name: String,
    /// Where its name is written; none for a field a record pattern binds by
    /// its label.
    at: Option<u32>,
    /// Whether a plugin generated it: only generated names see it.
    generated: bool,
    ty: Type,
    /// A function of a recursive group used before its type is proved, by
    /// index into [`Checker::recs`].
    rec: Option<usize>,
    binding: mutation::Binding,
}

/// A recursive function whose signature has no explicit `forall`: its
/// recursive uses must have the type being checked, up to the names of the
/// variables of its group.
#[derive(Debug, Clone, Default)]
struct Rec {
    name: String,
    /// The signature, and its body with the skolems its body is checked
    /// against, by variable.
    scheme: Option<Type>,
    target: Option<Type>,
    skolems: Vec<(String, Type)>,
    /// Each use with whether it is in the member's own body.
    uses: Vec<(Type, Span, bool)>,
}

include!("item_cx.rs");

include!("checker_state.rs");

include!("checker_helpers.rs");

#[cfg(test)]
mod erased_tests;
#[cfg(test)]
mod witness_tests;
