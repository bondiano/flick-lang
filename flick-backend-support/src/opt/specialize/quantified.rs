//! Bounded normalization and specialization of quantified dictionary evidence
//! (`Dict::Lambda` and `Dict::Apply`) in the portable release optimizer.
//!
//! Backends without whole-program `#743` monomorphization (JS and VM) run
//! [`specialize_quantified`] to clone bounded callees that consume quantified
//! dictionary applications when at least one static, total-pure dictionary
//! argument eliminates quantified evidence inside the callee body.
//!
//! Dynamic evidence (`Given`, `Field`, `Opened`, `Value`) is never pinned as a
//! static specialization argument, preserving independent dynamic dictionary
//! identities and runtime dispatch.

use std::collections::{HashMap, HashSet};

use flick_ir::{Constraint, Dict, Expr, ExprKind, InlineHint, Item, ItemKind, Module, Span};

use super::normalize::count_expr_quant_nodes;
use super::operators::instantiate_with_instances;
use super::{Generic, mark_no_alloc};
use crate::Known;
use crate::dict_norm::{
    InstanceLookup, NormLimits, SitePolicy, is_closed_dict, is_total_pure_dict, normalize_dict,
};
use crate::opt::bodies;
use crate::opt::walk::{respan, size};

/// Maximum expression AST nodes allowed in a callee candidate for quantified
/// dictionary specialization.
const MAX_QUANT_CALLEE_NODES: usize = 256;
/// Maximum specialized copies generated from any single callee definition.
const MAX_QUANT_COPIES_PER_CALLEE: usize = 8;
/// Maximum total quantified specialized copies generated in one module.
const MAX_QUANT_MODULE_COPIES: usize = 32;
/// Maximum cumulative IR expression node growth added to one module.
const MAX_QUANT_MODULE_GROWTH_NODES: usize = 4_096;
/// Maximum recursion depth for totality checks on specialization arguments.
const MAX_ARG_PURITY_DEPTH: usize = 32;

struct QuantPending {
    copy: String,
    type_params: Vec<String>,
    dicts: Vec<String>,
    dict_constraints: Vec<Constraint>,
    inline: Option<InlineHint>,
    optimize: Option<flick_ir::OptimizeMode>,
    no_alloc: Option<Span>,
    body: Expr,
}

struct QuantState<'a> {
    this_module: String,
    lang: &'a Known<'a>,
    instances: &'a dyn InstanceLookup,
    preserve_types: bool,
    made: HashMap<String, String>,
    used_names: HashSet<String>,
    per_callee_copies: HashMap<(String, String), usize>,
    total_copies: usize,
    total_growth_nodes: usize,
    pending: Vec<QuantPending>,
}

struct PartitionedArgs {
    static_slots: Vec<Option<Dict>>,
    remaining_dicts: Vec<String>,
    remaining_call_dicts: Vec<Dict>,
    dynamic_indices: Vec<usize>,
    any_static: bool,
}

/// Specializes calls to constrained functions whose bodies contain quantified
/// dictionary operations (`Dict::Apply`/`Dict::Lambda`) when static,
/// total-pure arguments strictly reduce quantified nodes inside the callee.
pub(in crate::opt) fn specialize_quantified(
    module: &mut Module,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    lang: &Known<'_>,
    instances: &dyn InstanceLookup,
    preserve_types: bool,
) {
    let used_names: HashSet<String> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();

    let mut state = QuantState {
        this_module: module.name.clone(),
        lang,
        instances,
        preserve_types,
        made: HashMap::new(),
        used_names,
        per_callee_copies: HashMap::new(),
        total_copies: 0,
        total_growth_nodes: 0,
        pending: Vec::new(),
    };

    for item in &mut module.items {
        for body in bodies(item) {
            rewrite_calls(body, find, &mut state);
        }
    }

    while let Some(mut next) = state.pending.pop() {
        rewrite_calls(&mut next.body, find, &mut state);
        let span = next.body.span;
        let ty = preserve_types.then(|| next.body.ty.clone()).flatten();
        mark_no_alloc(module, &next.copy, next.no_alloc);
        module.items.push(Item {
            kind: ItemKind::Value {
                name: next.copy,
                type_params: next.type_params,
                dicts: next.dicts,
                dict_constraints: next.dict_constraints,
                ty,
                inline: next.inline,
                optimize: next.optimize,
                body: next.body,
            },
            span,
        });
    }
}

fn rewrite_calls(
    e: &mut Expr,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    state: &mut QuantState<'_>,
) {
    if !e.any_node(&mut |n| matches!(n.kind, ExprKind::Dicts(..))) {
        return;
    }
    e.walk_postorder_mut(&mut |node| rewrite_calls_here(node, find, state));
}

fn rewrite_calls_here(
    e: &mut Expr,
    find: &mut dyn FnMut(&str, &str) -> Option<Generic>,
    state: &mut QuantState<'_>,
) {
    let ExprKind::Dicts(inner, call_dicts) = &e.kind else {
        return;
    };
    let ExprKind::Global {
        module: callee_mod,
        name: callee_name,
        type_args,
    } = &inner.kind
    else {
        return;
    };
    if call_dicts.is_empty() {
        return;
    }

    let Some(generic) = find(callee_mod, callee_name) else {
        return;
    };
    if generic.dicts.len() != call_dicts.len() {
        return;
    }
    let callee_nodes = size(&generic.body);
    let before_quant = count_expr_quant_nodes(&generic.body);
    if callee_nodes > MAX_QUANT_CALLEE_NODES || before_quant == 0 {
        return;
    }

    let part = partition_call_args(&generic.dicts, call_dicts, state.instances);
    if !part.any_static {
        return;
    }

    let full_key = build_spec_key(callee_mod, callee_name, &part.static_slots);
    let Some(copy_name) = get_or_build_copy(
        state,
        callee_mod,
        callee_name,
        inner.span,
        &generic,
        callee_nodes,
        before_quant,
        &part.static_slots,
        part.remaining_dicts,
        &part.dynamic_indices,
        full_key,
    ) else {
        return;
    };

    let span = e.span;
    let outer_ty = state.preserve_types.then(|| e.ty.clone()).flatten();
    let inner_span = inner.span;
    let inner_ty = state.preserve_types.then(|| inner.ty.clone()).flatten();
    let new_type_args = if state.preserve_types {
        type_args.clone()
    } else {
        Vec::new()
    };
    let global_kind = ExprKind::Global {
        module: state.this_module.clone(),
        name: copy_name,
        type_args: new_type_args,
    };
    if part.remaining_call_dicts.is_empty() {
        *e = Expr::with_ty(global_kind, span, outer_ty);
    } else {
        let global_expr = Expr::with_ty(global_kind, inner_span, inner_ty);
        *e = Expr::with_ty(
            ExprKind::Dicts(Box::new(global_expr), part.remaining_call_dicts),
            span,
            outer_ty,
        );
    }
}

fn partition_call_args(
    param_names: &[String],
    call_dicts: &[Dict],
    instances: &dyn InstanceLookup,
) -> PartitionedArgs {
    let mut static_slots = Vec::with_capacity(call_dicts.len());
    let mut remaining_dicts = Vec::new();
    let mut remaining_call_dicts = Vec::new();
    let mut dynamic_indices = Vec::new();
    let mut any_static = false;

    for (idx, raw) in call_dicts.iter().enumerate() {
        let norm = normalize_dict(raw, instances, NormLimits::default()).dict;
        if is_static_quant_arg(&norm, instances) {
            any_static = true;
            static_slots.push(Some(norm));
        } else {
            static_slots.push(None);
            remaining_dicts.push(param_names[idx].clone());
            remaining_call_dicts.push(norm);
            dynamic_indices.push(idx);
        }
    }

    PartitionedArgs {
        static_slots,
        remaining_dicts,
        remaining_call_dicts,
        dynamic_indices,
        any_static,
    }
}

#[allow(clippy::too_many_arguments, reason = "internal specialization builder")]
fn get_or_build_copy(
    state: &mut QuantState<'_>,
    callee_mod: &str,
    callee_name: &str,
    call_span: flick_ir::Span,
    generic: &Generic,
    callee_nodes: usize,
    before_quant: usize,
    static_slots: &[Option<Dict>],
    remaining_dicts: Vec<String>,
    dynamic_indices: &[usize],
    full_key: String,
) -> Option<String> {
    if let Some(existing) = state.made.get(&full_key) {
        return Some(existing.clone());
    }

    let callee_key = (callee_mod.to_owned(), callee_name.to_owned());
    let callee_count = state
        .per_callee_copies
        .get(&callee_key)
        .copied()
        .unwrap_or(0);
    if callee_count >= MAX_QUANT_COPIES_PER_CALLEE
        || state.total_copies >= MAX_QUANT_MODULE_COPIES
        || state.total_growth_nodes + callee_nodes > MAX_QUANT_MODULE_GROWTH_NODES
    {
        return None;
    }

    let mut trial_body = generic.body.clone();
    let mut no_alloc = generic.no_alloc;
    if callee_mod != state.this_module {
        respan(&mut trial_body, call_span);
        no_alloc = no_alloc.and(Some(call_span));
    }
    let given: Vec<(&str, &Dict)> = generic
        .dicts
        .iter()
        .enumerate()
        .filter_map(|(idx, param)| {
            static_slots[idx]
                .as_ref()
                .map(|dict| (param.as_str(), dict))
        })
        .collect();
    instantiate_with_instances(
        &mut trial_body,
        &given,
        state.lang,
        state.instances,
        state.preserve_types,
    );
    let after_quant = count_expr_quant_nodes(&trial_body);
    if after_quant >= before_quant {
        return None;
    }
    let trial_nodes = size(&trial_body);
    if state.total_growth_nodes + trial_nodes > MAX_QUANT_MODULE_GROWTH_NODES {
        return None;
    }

    let copy = allocate_copy_name(
        &state.this_module,
        callee_mod,
        callee_name,
        &full_key,
        &mut state.used_names,
    );
    state.made.insert(full_key, copy.clone());
    *state.per_callee_copies.entry(callee_key).or_insert(0) += 1;
    state.total_copies += 1;
    state.total_growth_nodes += trial_nodes;

    let type_params = if state.preserve_types {
        generic.type_params.clone()
    } else {
        Vec::new()
    };
    let dict_constraints =
        if state.preserve_types && generic.dict_constraints.len() == generic.dicts.len() {
            dynamic_indices
                .iter()
                .map(|&i| generic.dict_constraints[i].clone())
                .collect()
        } else {
            Vec::new()
        };
    state.pending.push(QuantPending {
        copy: copy.clone(),
        type_params,
        dicts: remaining_dicts,
        dict_constraints,
        inline: generic.inline,
        optimize: generic.optimize,
        no_alloc,
        body: trial_body,
    });
    Some(copy)
}

/// Whether `dict` is safe to pin as a static specialization argument:
/// lexically closed (no free `Given`, `Field`, `Opened`, `Value`, `Site`, or
/// `Error`), not a top-level unreduced `Apply`, and provably total-pure.
fn is_static_quant_arg(dict: &Dict, instances: &dyn InstanceLookup) -> bool {
    !matches!(dict, Dict::Apply { .. })
        && is_closed_dict(dict, SitePolicy::DisallowSite)
        && is_total_pure_dict(dict, instances, MAX_ARG_PURITY_DEPTH)
}

fn build_spec_key(callee_mod: &str, callee_name: &str, slots: &[Option<Dict>]) -> String {
    let mut out = format!("{callee_mod}.{callee_name}|");
    for (idx, slot) in slots.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        match slot {
            Some(dict) => {
                let mut bound = Vec::new();
                write_canonical_dict(dict, &mut bound, &mut out);
            }
            None => out.push('_'),
        }
    }
    out
}

fn write_canonical_args<'a>(args: &'a [Dict], bound: &mut Vec<&'a str>, out: &mut String) {
    out.push('[');
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_canonical_dict(arg, bound, out);
    }
    out.push(']');
}

fn write_canonical_dict<'a>(dict: &'a Dict, bound: &mut Vec<&'a str>, out: &mut String) {
    match dict {
        Dict::Instance { module, name, args } => {
            out.push_str("I(");
            out.push_str(module);
            out.push('.');
            out.push_str(name);
            if !args.is_empty() {
                write_canonical_args(args, bound, out);
            }
            out.push(')');
        }
        Dict::Super { dict, class } => {
            out.push_str("Sup(");
            write_canonical_dict(dict, bound, out);
            out.push(',');
            out.push_str(class);
            out.push(')');
        }
        Dict::Lambda { params, body } => {
            out.push_str("Lam(");
            out.push_str(&params.len().to_string());
            out.push(';');
            let mark = bound.len();
            bound.extend(params.iter().map(String::as_str));
            write_canonical_dict(body, bound, out);
            bound.truncate(mark);
            out.push(')');
        }
        Dict::Apply { func, args } => {
            out.push_str("App(");
            write_canonical_dict(func, bound, out);
            write_canonical_args(args, bound, out);
            out.push(')');
        }
        Dict::Given(name) => {
            if let Some(idx) = bound.iter().rev().position(|b| *b == name.as_str()) {
                out.push_str("B(");
                out.push_str(&idx.to_string());
                out.push(')');
            } else {
                out.push_str("G(");
                out.push_str(name);
                out.push(')');
            }
        }
        Dict::Structural { class, fields } => {
            out.push_str("Str(");
            out.push_str(class);
            write_canonical_args(fields, bound, out);
            out.push(')');
        }
        Dict::Primitive { constraint, labels } => {
            out.push_str("Prim(");
            out.push_str(constraint);
            out.push('[');
            out.push_str(&labels.join(","));
            out.push_str("])");
        }
        Dict::Site { place, definition } => {
            out.push_str("Site(");
            out.push_str(place);
            out.push(',');
            out.push_str(definition);
            out.push(')');
        }
        Dict::Value { module, name } => {
            out.push_str("V(");
            out.push_str(module);
            out.push('.');
            out.push_str(name);
            out.push(')');
        }
        Dict::Opened { binder, field } => {
            out.push_str("O(");
            out.push_str(binder);
            out.push('.');
            out.push_str(field);
            out.push(')');
        }
        Dict::Field(local) => {
            out.push_str("F(");
            out.push_str(local);
            out.push(')');
        }
        Dict::Error => out.push_str("Err"),
    }
}

fn allocate_copy_name(
    this_module: &str,
    callee_mod: &str,
    callee_name: &str,
    full_key: &str,
    used_names: &mut HashSet<String>,
) -> String {
    let owner = if callee_mod == this_module {
        String::new()
    } else {
        format!("{}$", callee_mod.replace('.', "$"))
    };
    let hash = fnv1a_64(full_key.as_bytes());
    let base = format!("{owner}{callee_name}$q_{hash:016x}");
    if used_names.insert(base.clone()) {
        return base;
    }
    let mut disambig = 1usize;
    loop {
        let candidate = format!("{base}_{disambig}");
        if used_names.insert(candidate.clone()) {
            return candidate;
        }
        disambig += 1;
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut hash = OFFSET;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(PRIME);
    }
    hash
}
