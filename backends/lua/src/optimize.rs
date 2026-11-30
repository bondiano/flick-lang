//! Release-mode IR optimization for `flick/lua` that respects host-observable
//! FFI contracts: dynamic lookup, observable `__index`/`__eq` metamethods,
//! caller-sensitive `FrameScript` boundaries, error/taint barriers, combat
//! checks, and secret value flows.
//!
//! Eligible pure helpers are optimized and inlined via the shared portable
//! optimizer (`flick_backend_support::opt`), while sensitive boundaries are
//! explicitly declined so Debug and Release remain observationally identical
//! (except for explicitly annotated `lookup stable` captured aliases).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend::{BuildRequest, ModuleRole};
use flick_backend_support::Known;
use flick_backend_support::opt::{self, eval};
use flick_ir::{BinOp, Expr, ExprKind, IrType, ItemKind, Lang, Module, Pat, Program, Stmt};

use crate::observations::LuaObservations;

/// Optimizes `program` in place for `Profile::Release` while preserving all
/// host-observable Lua FFI boundaries.
pub(crate) fn optimize(program: &mut Program, request: &BuildRequest) {
    let known = Known::of(&program.lang);
    let sensitive_foreigns = collect_sensitive_foreigns(program);
    let opaque_types = collect_opaque_types(program);

    // Snapshot original modules for cross-module `generics` and `arity` lookups.
    let snapshot: Vec<Module> = program.modules.clone();
    let sensitive_values = collect_sensitive_values(&snapshot, &sensitive_foreigns);

    let builtin_mods: BTreeSet<&str> = request
        .modules
        .iter()
        .filter(|m| m.role == ModuleRole::Builtin)
        .map(|m| m.name.as_str())
        .collect();

    let builtin = |owner: &str| builtin_mods.contains(owner);

    let generics = |owner: &str, name: &str| {
        if sensitive_foreigns.contains(&(owner.to_owned(), name.to_owned()))
            || sensitive_values.contains(&(owner.to_owned(), name.to_owned()))
        {
            return None;
        }
        let module = snapshot.iter().find(|m| m.name == owner)?;
        opt::names_only(module, name, &|n| {
            module.exports.values.iter().any(|e| e.name == n)
        })
    };

    let arity = |owner: &str, name: &str| {
        let module = snapshot.iter().find(|m| m.name == owner)?;
        module
            .items
            .iter()
            .filter_map(opt::arity)
            .find_map(|(n, arity)| (n == name).then_some(arity))
    };

    let config = eval::EvalConfig::default();

    for module in &mut program.modules {
        // Keep built-in modules untouched if they have no own roots or optimize
        // own modules cleanly while preserving all cross-module exports.
        if builtin_mods.contains(module.name.as_str()) {
            continue;
        }
        optimize_module(
            module,
            request,
            &known,
            &builtin,
            &generics,
            &arity,
            &config,
            &sensitive_foreigns,
            &sensitive_values,
            &opaque_types,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn optimize_module(
    module: &mut Module,
    request: &BuildRequest,
    known: &Known<'_>,
    builtin: &dyn Fn(&str) -> bool,
    generics: opt::Generics<'_>,
    arity: opt::Arity<'_>,
    config: &eval::EvalConfig,
    sensitive_foreigns: &BTreeSet<(String, String)>,
    sensitive_values: &BTreeSet<(String, String)>,
    opaque_types: &BTreeSet<(String, String)>,
) {
    let mod_name = module.name.clone();
    // Preserve items containing potentially dropped opaque `__eq` comparisons
    // or sensitive `lazy` cells that `lazy::hoist` could move out of loops.
    let mut protected_bodies: BTreeMap<String, Expr> = BTreeMap::new();
    for item in &module.items {
        if let ItemKind::Value { name, body, .. } = &item.kind
            && (has_discarded_opaque_eq(body, opaque_types)
                || has_sensitive_lazy(body, sensitive_foreigns, sensitive_values, known))
        {
            protected_bodies.insert(name.clone(), body.clone());
        }
    }

    let exported_names: BTreeSet<String> = module
        .exports
        .values
        .iter()
        .map(|e| e.name.clone())
        .chain(module.exports.host.iter().map(|h| h.name.clone()))
        .chain(
            request
                .entries
                .iter()
                .filter(|e| e.symbol.module == mod_name)
                .map(|e| e.symbol.name.clone()),
        )
        .chain(
            request
                .test_roots
                .iter()
                .filter(|s| s.module == mod_name)
                .map(|s| s.name.clone()),
        )
        .chain(
            request
                .exports
                .iter()
                .filter(|e| e.symbol.module == mod_name)
                .map(|e| e.symbol.name.clone()),
        )
        .chain(
            module
                .initialization
                .prefixes
                .iter()
                .flat_map(|p| p.bindings.iter().cloned()),
        )
        .chain(
            sensitive_values
                .iter()
                .filter(|(m, _)| m == &mod_name)
                .map(|(_, n)| n.clone()),
        )
        .chain(protected_bodies.keys().cloned())
        .collect();

    let exported = |name: &str| exported_names.contains(name);

    let _ = opt::optimize_with_eval(
        module,
        &exported,
        generics,
        arity,
        known,
        builtin,
        config,
        &eval::NoPrimitives,
    );

    // Restore bodies that had protected opaque `__eq` or sensitive `lazy` cells
    // so neither dead-code elimination nor loop hoisting can alter host counters.
    if !protected_bodies.is_empty() {
        for item in &mut module.items {
            if let ItemKind::Value { name, body, .. } = &mut item.kind
                && let Some(original) = protected_bodies.remove(name)
            {
                *body = original;
            }
        }
    }
}

fn collect_sensitive_foreigns(program: &Program) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for module in &program.modules {
        for item in &module.items {
            if let ItemKind::Foreign(f) = &item.kind
                && LuaObservations::parse(f).blocks_optimization(f)
            {
                out.insert((module.name.clone(), f.name.clone()));
            }
        }
    }
    out
}

fn collect_opaque_types(program: &Program) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for module in &program.modules {
        for decl in &module.types {
            if decl.constructors.is_empty() && decl.alias.is_none() && !decl.error {
                out.insert((module.name.clone(), decl.name.clone()));
            }
        }
    }
    out
}

/// Fixed-point set of `ItemKind::Value` items whose bodies reference any
/// sensitive foreign binding or contain an error/taint barrier (`Handle`).
fn collect_sensitive_values(
    modules: &[Module],
    sensitive_foreigns: &BTreeSet<(String, String)>,
) -> BTreeSet<(String, String)> {
    let mut sensitive = BTreeSet::new();
    loop {
        let before = sensitive.len();
        for module in modules {
            for item in &module.items {
                if let ItemKind::Value { name, body, .. } = &item.kind {
                    let key = (module.name.clone(), name.clone());
                    if !sensitive.contains(&key)
                        && expr_touches_sensitive(body, sensitive_foreigns, &sensitive)
                    {
                        sensitive.insert(key);
                    }
                }
            }
        }
        if sensitive.len() == before {
            break;
        }
    }
    sensitive
}

fn expr_touches_sensitive(
    e: &Expr,
    sensitive_foreigns: &BTreeSet<(String, String)>,
    sensitive_values: &BTreeSet<(String, String)>,
) -> bool {
    match &e.kind {
        ExprKind::Handle(_) => return true,
        ExprKind::Global { module, name, .. } => {
            let key = (module.clone(), name.clone());
            if sensitive_foreigns.contains(&key) || sensitive_values.contains(&key) {
                return true;
            }
        }
        _ => {}
    }
    let mut found = false;
    e.each_child(&mut |c| {
        found |= expr_touches_sensitive(c, sensitive_foreigns, sensitive_values);
    });
    found
}

fn type_contains_opaque(ty: &IrType, opaque: &BTreeSet<(String, String)>, depth: usize) -> bool {
    if depth >= 32 {
        return false;
    }
    match ty {
        IrType::Named { module, name, args } => {
            opaque.contains(&(module.clone(), name.clone()))
                || args
                    .iter()
                    .any(|a| type_contains_opaque(a, opaque, depth + 1))
        }
        IrType::App { head, args } => {
            type_contains_opaque(head, opaque, depth + 1)
                || args
                    .iter()
                    .any(|a| type_contains_opaque(a, opaque, depth + 1))
        }
        IrType::Tuple(items) => items
            .iter()
            .any(|i| type_contains_opaque(i, opaque, depth + 1)),
        IrType::Record { fields, .. } => fields
            .iter()
            .any(|(_, v)| type_contains_opaque(v, opaque, depth + 1)),
        IrType::Forall { body, .. } | IrType::Exists { body, .. } => {
            type_contains_opaque(body, opaque, depth + 1)
        }
        IrType::Var(_) => true,
        IrType::Fun { .. } => false,
    }
}

fn is_opaque_eq_expr(e: &Expr, opaque: &BTreeSet<(String, String)>) -> bool {
    match &e.kind {
        ExprKind::Binary(BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame, l, r) => {
            l.ty.as_deref()
                .is_none_or(|t| type_contains_opaque(t, opaque, 0))
                || r.ty
                    .as_deref()
                    .is_none_or(|t| type_contains_opaque(t, opaque, 0))
        }
        _ => false,
    }
}

/// True if `e` contains a discarded statement (`let _ = ...` or `Expr(...)`)
/// whose value is or contains an opaque-type equality comparison (which could
/// invoke a host `__eq` metamethod and must not be dropped by `dead`).
fn has_discarded_opaque_eq(e: &Expr, opaque: &BTreeSet<(String, String)>) -> bool {
    if opaque.is_empty() {
        return false;
    }
    if let ExprKind::Block(stmts, result) = &e.kind {
        for stmt in stmts {
            match stmt {
                Stmt::Let {
                    pat: Pat::Wild,
                    value,
                    ..
                }
                | Stmt::Expr(value)
                    if contains_opaque_eq(value, opaque) =>
                {
                    return true;
                }
                Stmt::Let { value, .. }
                | Stmt::Var { value, .. }
                | Stmt::Assign(_, value)
                | Stmt::Expr(value)
                | Stmt::Fun { value, .. } => {
                    if has_discarded_opaque_eq(value, opaque) {
                        return true;
                    }
                }
            }
        }
        return has_discarded_opaque_eq(result, opaque);
    }
    if let ExprKind::Ignore(inner) = &e.kind
        && contains_opaque_eq(inner, opaque)
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_discarded_opaque_eq(c, opaque));
    found
}

fn contains_opaque_eq(e: &Expr, opaque: &BTreeSet<(String, String)>) -> bool {
    if is_opaque_eq_expr(e, opaque) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= contains_opaque_eq(c, opaque));
    found
}

/// True if `e` constructs a `lazy_make` cell whose body touches a sensitive
/// foreign binding (preventing `lazy::hoist` from moving it out of a loop).
fn has_sensitive_lazy(
    e: &Expr,
    sensitive_foreigns: &BTreeSet<(String, String)>,
    sensitive_values: &BTreeSet<(String, String)>,
    known: &Known<'_>,
) -> bool {
    if let ExprKind::App { func, arg, .. } = &e.kind
        && let ExprKind::Global { module, name, .. } = &func.kind
        && known.is(Lang::LazyMake, module, name)
        && expr_touches_sensitive(arg, sensitive_foreigns, sensitive_values)
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| {
        found |= has_sensitive_lazy(c, sensitive_foreigns, sensitive_values, known);
    });
    found
}
