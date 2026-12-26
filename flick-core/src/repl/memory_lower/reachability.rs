//! Builtin dependency reachability traversal for demand-driven REPL lowering.

use std::collections::{HashMap, HashSet};
use std::ptr;

use flick_ir::Dict;

use crate::build::{self, LoweredBuiltin};
use crate::iface::{Interface, support};
use crate::ir::{Expr, ExprKind, IrType, Item, ItemKind, Module, Pat};
use crate::project::Compiled;
use crate::types;

use super::edges::push_template_edges;

/// The modules every phrase reaches: those the lowering itself names and
/// those they reach. The browser build has no `String.Normalize`.
pub(super) const CORE_SEED_BUILTINS: &[&str] = &[
    "Prelude",
    "Instances",
    "Flick.Defect",
    "Option",
    "Result",
    "List.Core",
    "List.Search",
    "List.Slice",
    "List.Transform",
    "NonEmpty",
    "NonEmpty.Support",
    "Numeric",
    "Proven",
    "Std.Base",
    "String",
    "String.Case",
    "String.CaseData",
    "String.Normalize",
    "String.NormalizeData",
    "String.Text",
    "Record",
    "Int",
    "Float",
    "Ref",
    "Fail",
];

pub(super) fn reachable_builtins(
    explicit: &[Module],
    compiled: &[Compiled],
    extra_declarations: &[Interface],
    extra_seeds: &[&str],
) -> Vec<&'static LoweredBuiltin> {
    let sources = types::builtin_sources();
    let by_name: HashMap<&str, usize> = sources
        .iter()
        .enumerate()
        .map(|(idx, (name, _))| (*name, idx))
        .collect();
    let mut pending: Vec<String> = CORE_SEED_BUILTINS
        .iter()
        .map(|&name| name.to_owned())
        .collect();
    pending.extend(extra_seeds.iter().map(|&name| name.to_owned()));
    for module in explicit {
        collect_module_refs(module, &mut pending);
    }
    for module in compiled {
        collect_interface_refs(&module.declarations, &mut pending);
    }
    for iface in extra_declarations {
        pending.push(iface.module.clone());
        collect_interface_refs(iface, &mut pending);
    }
    let mut needed = vec![false; sources.len()];
    while let Some(name) = pending.pop() {
        let Some(&idx) = by_name.get(name.as_str()) else {
            continue;
        };
        if needed[idx] {
            continue;
        }
        needed[idx] = true;
        if let Some(builtin) = build::builtin_module_at(idx, false) {
            collect_module_refs(&builtin.module, &mut pending);
            for alt in &builtin.alternatives {
                for item in alt.clauses.iter().flatten().chain(&alt.fallback) {
                    collect_item_refs(item, &mut pending);
                }
            }
            collect_interface_refs(&builtin.declarations, &mut pending);
        }
        push_template_edges(&name, &mut pending);
    }
    needed
        .into_iter()
        .enumerate()
        .filter_map(|(idx, used)| used.then(|| build::builtin_module_at(idx, false)).flatten())
        .collect()
}

fn collect_interface_refs(iface: &Interface, out: &mut Vec<String>) {
    for export in &iface.exports {
        out.push(export.entity.module.clone());
    }
    for support_ty in &iface.support_types {
        out.push(support_ty.entity.module.clone());
    }
    for entity in support::dependencies(iface) {
        if !entity.module.is_empty() {
            out.push(entity.module);
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    for local in &iface.local_schemes {
        for entity in support::scheme_dependencies(&local.scheme) {
            if !entity.module.is_empty() {
                out.push(entity.module);
            }
        }
    }
    for child in iface.modules.keys() {
        out.push(child.clone());
    }
}

fn collect_ir_type_refs(ty: &IrType, out: &mut Vec<String>, seen: &mut HashSet<*const IrType>) {
    if !seen.insert(ptr::from_ref(ty)) {
        return;
    }
    if let IrType::Named { module, .. } = ty
        && !module.is_empty()
    {
        out.push(module.clone());
    }
    ty.each_child(&mut |child| collect_ir_type_refs(child, out, seen));
}

fn push_dict_refs(dict: &Dict, out: &mut Vec<String>) {
    dict.each_global(&mut |_, m, _| out.push(m.to_owned()));
}

fn collect_pat_refs(pat: &Pat, out: &mut Vec<String>) {
    match pat {
        Pat::Con(ctor, args) => {
            out.push(ctor.module.clone());
            for arg in args {
                collect_pat_refs(arg, out);
            }
        }
        Pat::Tuple(items) | Pat::Or(items) => {
            for item in items {
                collect_pat_refs(item, out);
            }
        }
        Pat::List(items, rest) => {
            for item in items {
                collect_pat_refs(item, out);
            }
            if let Some(rest) = rest {
                collect_pat_refs(rest, out);
            }
        }
        Pat::Record(fields) => {
            for (_, item) in fields {
                collect_pat_refs(item, out);
            }
        }
        Pat::As(inner, _) => collect_pat_refs(inner, out),
        Pat::Bind(_) | Pat::Wild | Pat::Lit(_) => {}
    }
}

fn collect_module_refs(module: &Module, out: &mut Vec<String>) {
    for reexport in &module.exports.reexports {
        out.push(reexport.module.clone());
    }
    let mut seen_types = HashSet::new();
    module.each_type_ref(&mut |ty_ref| collect_ir_type_refs(ty_ref, out, &mut seen_types));
    for item in &module.items {
        collect_item_refs(item, out);
    }
}

fn collect_item_refs(item: &Item, out: &mut Vec<String>) {
    item.each_body(&mut |expr| collect_expr_refs(expr, out));
    match &item.kind {
        ItemKind::Destructure { pattern, .. } => collect_pat_refs(pattern, out),
        ItemKind::Constructor(ctor) => out.push(ctor.module.clone()),
        ItemKind::Instance { info, .. } => {
            out.push(info.class.0.clone());
            for (_, dict) in &info.supers {
                push_dict_refs(dict, out);
            }
            for (_, _, dicts) in &info.defaults {
                for dict in dicts {
                    push_dict_refs(dict, out);
                }
            }
            if let Some((dicts, ctors)) = &info.derived {
                for dict in dicts {
                    push_dict_refs(dict, out);
                }
                for ctor in ctors.iter().flatten() {
                    out.push(ctor.module.clone());
                }
            }
            if let Some(generic) = &info.generic {
                for (ctor, _) in &generic.cases {
                    out.push(ctor.module.clone());
                }
                for ctor in [&generic.inl, &generic.inr, &generic.con, &generic.field] {
                    out.push(ctor.module.clone());
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_refs(expr: &Expr, out: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Global { module, .. } => out.push(module.clone()),
        ExprKind::Method { dict, .. } => push_dict_refs(dict, out),
        ExprKind::Dicts(_, dicts) => {
            for dict in dicts {
                push_dict_refs(dict, out);
            }
        }
        ExprKind::Con(ctor) => out.push(ctor.module.clone()),
        ExprKind::Perform { effect, .. } | ExprKind::ServiceTag(effect) => {
            if let Some((module, _)) = effect.rsplit_once('.') {
                out.push(module.to_owned());
            }
        }
        ExprKind::Handle(handler) => {
            for handled in &handler.effects {
                if let Some((module, _)) = handled.effect.rsplit_once('.') {
                    out.push(module.to_owned());
                }
            }
        }
        ExprKind::Match(_, arms) => {
            for arm in arms {
                collect_pat_refs(&arm.pat, out);
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_refs(child, out));
}
