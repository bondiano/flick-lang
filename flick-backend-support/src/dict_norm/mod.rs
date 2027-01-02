//! Bounded, capture-avoiding normalization and lexical analysis for
//! [`flick_ir::Dict`] evidence trees, including quantified `Dict::Lambda` and
//! `Dict::Apply` nodes.
//!
//! All transformations here are local, semantics-preserving reductions aligned
//! with the quantified dictionary coherence relation (`QRed`):
//! - Capture-avoiding beta reduction of `Dict::Apply(Dict::Lambda(..), args)`.
//! - Superclass projection of `Dict::Super(Dict::Instance(..), class)` when the
//!   instance definition is known, construction-pure, and its projected evidence
//!   only references reachable bindings.
//!
//! Explicit dynamic evidence (`Given`, `Field`, `Opened`, `Value`) is never
//! conflated or eliminated across dynamic dictionary identity boundaries.

use std::collections::BTreeSet;

use flick_ir::{Dict, Expr, ExprKind, InstanceInfo, Item, ItemKind, Module};

mod reduce;
mod subst;
#[cfg(test)]
mod tests;

pub use reduce::normalize_dict;
pub use subst::subst_dict_hygienic;

/// Whether [`Dict::Site`] metadata is treated as closed for a given consumer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SitePolicy {
    /// Treat `Dict::Site` as closed (e.g. module-level JS/Go constant hoisting).
    AllowSite,
    /// Treat `Dict::Site` as non-closed (e.g. specialization keys that must not
    /// merge distinct call sites).
    DisallowSite,
}

/// Hard work and size caps for [`normalize_dict`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NormLimits {
    /// Maximum number of beta/projection reduction steps.
    pub max_steps: usize,
    /// Maximum AST node count for any redex result that grows the subtree.
    pub max_nodes: usize,
    /// Maximum recursion depth for normalization.
    pub max_depth: usize,
}

impl Default for NormLimits {
    fn default() -> Self {
        Self {
            max_steps: 256,
            max_nodes: 512,
            max_depth: 64,
        }
    }
}

/// Result of running [`normalize_dict`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormResult {
    pub dict: Dict,
    pub steps: usize,
    pub changed: bool,
    pub exhausted: bool,
}

/// Minimal instance metadata needed for sound superclass projection and
/// totality analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstanceSummary {
    pub context: Vec<String>,
    pub supers: Vec<(String, Dict)>,
    pub construction_pure: bool,
}

/// Read-only view of known instance definitions and cross-module dictionary
/// value visibility.
pub trait InstanceLookup {
    /// Looks up the summary of `(module, name)` if known.
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary>;

    /// Whether `Dict::Value { module, name }` is visible from the current
    /// compilation unit. Defaults to `true` for whole-program pipelines.
    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        let _ = (module, name);
        true
    }
}

/// Empty [`InstanceLookup`] that performs only pure beta reduction without
/// instance superclass projection.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoInstanceLookup;

impl InstanceLookup for NoInstanceLookup {
    fn lookup_instance(&self, _module: &str, _name: &str) -> Option<InstanceSummary> {
        None
    }
}

/// [`InstanceLookup`] backed by a slice of IR [`Module`]s and an export
/// predicate for cross-module [`Dict::Value`] references.
pub struct ModuleSliceLookup<'a, F> {
    modules: &'a [Module],
    current_module: &'a str,
    is_value_exported: F,
}

impl<'a, F> ModuleSliceLookup<'a, F>
where
    F: Fn(&str, &str) -> bool,
{
    pub fn new(modules: &'a [Module], current_module: &'a str, is_value_exported: F) -> Self {
        Self {
            modules,
            current_module,
            is_value_exported,
        }
    }
}

impl<F> InstanceLookup for ModuleSliceLookup<'_, F>
where
    F: Fn(&str, &str) -> bool,
{
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        let target = self.modules.iter().find(|m| m.name == module)?;
        instance_summary(target, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current_module || (self.is_value_exported)(module, name)
    }
}

/// Whether constructing an instance dictionary has no observable effects or
/// divergence beyond evaluating its context arguments.
///
/// Superclass slots and default methods are lazy getters in JS/Go/VM, while
/// explicit method entries (and unexpanded derived instances with context) are
/// evaluated eagerly during dictionary construction.
pub fn is_instance_construction_pure(info: &InstanceInfo, methods: &[(String, Expr)]) -> bool {
    let derived_safe = info.context.is_empty() || info.derived.is_none() || !methods.is_empty();
    derived_safe && methods.iter().all(|(_, expr)| is_pure_method_value(expr))
}

fn is_pure_method_value(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Lambda { .. }
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Lit(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_) => true,
        ExprKind::Abstract(_, inner) => is_pure_method_value(inner),
        _ => false,
    }
}

/// Extracts an [`InstanceSummary`] for `instance_name` from `module`.
pub fn instance_summary(module: &Module, instance_name: &str) -> Option<InstanceSummary> {
    (module.items.iter())
        .find(|item| matches!(&item.kind, ItemKind::Instance { info, .. } if info.name == instance_name))
        .and_then(summary_of)
}

/// The [`InstanceSummary`] of `item`, if it is an instance.
pub fn summary_of(item: &Item) -> Option<InstanceSummary> {
    let ItemKind::Instance { info, methods } = &item.kind else {
        return None;
    };
    Some(InstanceSummary {
        context: info.context.clone(),
        supers: info.supers.clone(),
        construction_pure: is_instance_construction_pure(info, methods),
    })
}

/// Collects every free [`Dict::Given`] name in `dict`, respecting lexical
/// [`Dict::Lambda`] binders.
pub fn collect_free_givens<'a>(
    dict: &'a Dict,
    bound: &mut Vec<&'a str>,
    out: &mut BTreeSet<&'a str>,
) {
    match dict {
        Dict::Given(name) => {
            if !bound.contains(&name.as_str()) {
                out.insert(name.as_str());
            }
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            for arg in args {
                collect_free_givens(arg, bound, out);
            }
        }
        Dict::Super { dict, .. } => collect_free_givens(dict, bound, out),
        Dict::Lambda { params, body } => {
            let mark = bound.len();
            bound.extend(params.iter().map(String::as_str));
            collect_free_givens(body, bound, out);
            bound.truncate(mark);
        }
        Dict::Apply { func, args } => {
            collect_free_givens(func, bound, out);
            for arg in args {
                collect_free_givens(arg, bound, out);
            }
        }
        Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => {}
    }
}

/// Returns the set of free [`Dict::Given`] names in `dict`.
pub fn free_givens(dict: &Dict) -> BTreeSet<String> {
    let mut bound = Vec::new();
    let mut out = BTreeSet::new();
    collect_free_givens(dict, &mut bound, &mut out);
    out.into_iter().map(str::to_owned).collect()
}

/// Whether `name` occurs free in `dict` (not shadowed by a [`Dict::Lambda`]).
pub fn has_free_given(dict: &Dict, name: &str) -> bool {
    let mut bound = Vec::new();
    let mut out = BTreeSet::new();
    collect_free_givens(dict, &mut bound, &mut out);
    out.contains(name)
}

/// Whether `dict` is lexically closed and contains no runtime-dynamic evidence
/// (`Given` free of enclosing `Lambda`, `Field`, `Opened`, `Value`, or `Error`).
pub fn is_closed_dict(dict: &Dict, site_policy: SitePolicy) -> bool {
    let mut bound = Vec::new();
    is_closed_inner(dict, &mut bound, site_policy)
}

fn is_closed_inner<'a>(dict: &'a Dict, bound: &mut Vec<&'a str>, site_policy: SitePolicy) -> bool {
    match dict {
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().all(|a| is_closed_inner(a, bound, site_policy))
        }
        Dict::Given(name) => bound.contains(&name.as_str()),
        Dict::Super { dict, .. } => is_closed_inner(dict, bound, site_policy),
        Dict::Lambda { params, body } => {
            let mark = bound.len();
            bound.extend(params.iter().map(String::as_str));
            let closed = is_closed_inner(body, bound, site_policy);
            bound.truncate(mark);
            closed
        }
        Dict::Apply { func, args } => {
            is_closed_inner(func, bound, site_policy)
                && args.iter().all(|a| is_closed_inner(a, bound, site_policy))
        }
        Dict::Primitive { .. } => true,
        Dict::Site { .. } => matches!(site_policy, SitePolicy::AllowSite),
        Dict::Value { .. } | Dict::Opened { .. } | Dict::Field(_) | Dict::Error => false,
    }
}

/// Whether every [`Dict::Value`] in `dict` is reachable according to `lookup`.
pub fn all_values_reachable(dict: &Dict, lookup: &dyn InstanceLookup) -> bool {
    match dict {
        Dict::Value { module, name } => lookup.is_value_reachable(module, name),
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().all(|a| all_values_reachable(a, lookup))
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
            all_values_reachable(dict, lookup)
        }
        Dict::Apply { func, args } => {
            all_values_reachable(func, lookup)
                && args.iter().all(|a| all_values_reachable(a, lookup))
        }
        Dict::Given(_)
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => true,
    }
}

/// Whether `dict` contains any [`Dict::Error`] node.
pub fn contains_error(dict: &Dict) -> bool {
    match dict {
        Dict::Error => true,
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(contains_error)
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => contains_error(dict),
        Dict::Apply { func, args } => contains_error(func) || args.iter().any(contains_error),
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. } => false,
    }
}

/// Counts total AST nodes in `dict`.
pub fn dict_node_count(dict: &Dict) -> usize {
    match dict {
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            1 + args.iter().map(dict_node_count).sum::<usize>()
        }
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => 1 + dict_node_count(dict),
        Dict::Apply { func, args } => {
            1 + dict_node_count(func) + args.iter().map(dict_node_count).sum::<usize>()
        }
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => 1,
    }
}

/// Counts `(apply_count, lambda_count)` in `dict`.
pub fn count_quant_nodes(dict: &Dict) -> (usize, usize) {
    match dict {
        Dict::Lambda { body, .. } => {
            let (applies, lambdas) = count_quant_nodes(body);
            (applies, lambdas + 1)
        }
        Dict::Apply { func, args } => {
            let (mut applies, mut lambdas) = count_quant_nodes(func);
            applies += 1;
            for arg in args {
                let (a, l) = count_quant_nodes(arg);
                applies += a;
                lambdas += l;
            }
            (applies, lambdas)
        }
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            let mut applies = 0;
            let mut lambdas = 0;
            for arg in args {
                let (a, l) = count_quant_nodes(arg);
                applies += a;
                lambdas += l;
            }
            (applies, lambdas)
        }
        Dict::Super { dict, .. } => count_quant_nodes(dict),
        Dict::Given(_)
        | Dict::Value { .. }
        | Dict::Opened { .. }
        | Dict::Field(_)
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Error => (0, 0),
    }
}

/// Whether evaluating `dict` is guaranteed to terminate without observable
/// effects, allowing safe dropping, duplication (subject to node limits), or
/// delay under a [`Dict::Lambda`].
pub fn is_total_pure_dict(dict: &Dict, lookup: &dyn InstanceLookup, max_depth: usize) -> bool {
    if max_depth == 0 {
        return false;
    }
    match dict {
        Dict::Given(_)
        | Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Value { .. }
        | Dict::Primitive { .. }
        | Dict::Site { .. }
        | Dict::Lambda { .. } => true,
        Dict::Instance { module, name, args } => {
            if args.is_empty() {
                return true;
            }
            let Some(summary) = lookup.lookup_instance(module, name) else {
                return false;
            };
            summary.construction_pure
                && summary.context.len() == args.len()
                && args
                    .iter()
                    .all(|a| is_total_pure_dict(a, lookup, max_depth - 1))
        }
        Dict::Structural { fields, .. } => fields
            .iter()
            .all(|f| is_total_pure_dict(f, lookup, max_depth - 1)),
        Dict::Super { .. } | Dict::Apply { .. } | Dict::Error => false,
    }
}
