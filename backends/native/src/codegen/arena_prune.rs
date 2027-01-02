//! Unboxed-site pruning for inferred bounded arenas (`#2564`).
//!
//! Removes allocation candidates that [`UnboxedCatalog`] lowers as register
//! `%flick_agg_*` structs or scalar `i32` enums, recomputes scope cost
//! thresholds so pure-scalar/unboxed functions link zero arena code, and
//! conservatively enables finalizers on surviving sites if a pointer-bearing
//! inline aggregate was pruned.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::ptr;

use flick_backend_support::specialize::arena_infer::{
    ArenaConfig, ArenaPlan, ArenaReport, ArenaScope, ArenaScopeKind, ArenaSkipReason, infer_arenas,
};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram};
use flick_ir::Program;

use super::cps_analyze::CpsPlan;
use super::pattern::TypeRegistry;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// Runs `#2564` arena inference, prunes unboxed sites, and strips CPS-suspended functions.
pub(super) fn build_arena_plan(
    enabled: bool,
    program: &Program,
    specialized: &SpecializedProgram,
    registry: &TypeRegistry,
    cps_plan: &CpsPlan,
    catalog: &mut UnboxedCatalog,
) -> (ArenaPlan, ArenaReport) {
    if !enabled {
        return (ArenaPlan::default(), ArenaReport::default());
    }
    let cfg = ArenaConfig::default().with_lang(&program.lang);
    let (mut plan, mut report) = infer_arenas(specialized, &cfg);
    prune_unboxed_arena_plan(
        program,
        specialized,
        registry,
        catalog,
        &mut plan,
        &mut report,
        &cfg,
    );
    for sym in specialized.definitions.keys() {
        if cps_plan.fn_may_suspend(sym) {
            plan.functions.remove(sym);
        }
    }
    report.admitted_functions = plan.functions.len();
    (plan, report)
}

/// Prunes already-unboxed sites from `plan` and reconciles `report` counts.
#[expect(
    clippy::too_many_lines,
    reason = "prunes unboxed aggregate sites and recomputes per-scope cost thresholds and report totals"
)]
pub(super) fn prune_unboxed_arena_plan(
    program: &Program,
    specialized: &SpecializedProgram,
    registry: &TypeRegistry,
    catalog: &mut UnboxedCatalog,
    plan: &mut ArenaPlan,
    report: &mut ArenaReport,
    config: &ArenaConfig,
) {
    let mut dropped_nodes: BTreeSet<usize> = BTreeSet::new();
    let mut pruned_fns = Vec::new();

    for (sym, fn_plan) in &mut plan.functions {
        let Some(def) = specialized.definitions.get(sym) else {
            continue;
        };
        let mut exprs = Vec::new();
        index_exprs(&def.body, &mut exprs);

        let mut unboxed_had_ptr = false;
        let mut unboxed_nodes: BTreeSet<usize> = BTreeSet::new();
        // The catalog numbers a type when it first meets it: in the order of the
        // body, as the ids of nodes are addresses.
        for expr in exprs {
            let nid = ptr::from_ref(expr) as usize;
            if fn_plan.site_to_scope.contains_key(&nid)
                && let Some(has_ptr) = unboxed_site_status(program, registry, catalog, expr)
            {
                unboxed_nodes.insert(nid);
                unboxed_had_ptr |= has_ptr;
            }
        }
        if unboxed_nodes.is_empty() {
            continue;
        }

        for nid in &unboxed_nodes {
            fn_plan.site_to_scope.remove(nid);
            dropped_nodes.insert(*nid);
        }
        for scope in &mut fn_plan.scopes {
            scope.alloc_nodes.retain(|id| !unboxed_nodes.contains(id));
            scope
                .finalizable_nodes
                .retain(|id| !unboxed_nodes.contains(id));
        }

        let mut surviving_scopes: Vec<ArenaScope> = Vec::new();
        let mut scope_remap: BTreeMap<usize, usize> = BTreeMap::new();
        for mut scope in mem::take(&mut fn_plan.scopes) {
            let min_needed = match scope.kind {
                ArenaScopeKind::Function => config.min_function_allocs,
                ArenaScopeKind::LoopIteration { .. } => config.min_loop_allocs,
            };
            if scope.alloc_nodes.len() >= min_needed {
                let new_id = surviving_scopes.len();
                scope_remap.insert(scope.id, new_id);
                scope.id = new_id;
                surviving_scopes.push(scope);
            } else {
                unboxed_had_ptr = true;
                for nid in &scope.alloc_nodes {
                    fn_plan.site_to_scope.remove(nid);
                    dropped_nodes.insert(*nid);
                }
            }
        }

        fn_plan.scopes = surviving_scopes;
        fn_plan.function_scope = fn_plan
            .function_scope
            .and_then(|old| scope_remap.get(&old).copied());
        fn_plan.loop_scopes = fn_plan
            .loop_scopes
            .iter()
            .filter_map(|(&lnid, &old)| Some((lnid, *scope_remap.get(&old)?)))
            .collect();

        let mut new_site_map = BTreeMap::new();
        for (nid, (old_sid, mut fin)) in mem::take(&mut fn_plan.site_to_scope) {
            if let Some(&new_sid) = scope_remap.get(&old_sid) {
                if unboxed_had_ptr {
                    fin = true;
                    fn_plan.scopes[new_sid].finalizable_nodes.insert(nid);
                }
                new_site_map.insert(nid, (new_sid, fin));
            }
        }
        fn_plan.site_to_scope = new_site_map;
        if fn_plan.is_empty() {
            pruned_fns.push(sym.clone());
        }
    }

    for sym in pruned_fns {
        plan.functions.remove(&sym);
    }

    if !dropped_nodes.is_empty() {
        for site in &mut report.sites {
            if site.admitted && dropped_nodes.contains(&site.node_id) {
                site.admitted = false;
                site.scope_id = None;
                site.needs_finalizer = false;
                site.omitted_rc_ops = 0;
                site.skip_reason = Some(ArenaSkipReason::BelowCostThreshold);
                *report
                    .skipped
                    .entry(ArenaSkipReason::BelowCostThreshold)
                    .or_insert(0) += 1;
            }
        }
        report.admitted_functions = plan.functions.len();
        report.admitted_scopes = plan.functions.values().map(|f| f.scopes.len()).sum();
        report.admitted_allocs = report.sites.iter().filter(|s| s.admitted).count();
        report.mixed_finalizable_allocs = report
            .sites
            .iter()
            .filter(|s| s.admitted && s.needs_finalizer)
            .count();
        report.omitted_rc_ops = report.sites.iter().map(|s| s.omitted_rc_ops).sum();
    }
}

/// Returns `Some(has_ptr)` when `expr` is lowered without heap allocation
/// (unboxed `%flick_agg_*` or scalar `i32` enum), or `None` if heap-allocated.
fn unboxed_site_status(
    program: &Program,
    registry: &TypeRegistry,
    catalog: &mut UnboxedCatalog,
    expr: &SpecExpr,
) -> Option<bool> {
    match &expr.kind {
        SpecExprKind::Tuple(_) | SpecExprKind::Record { .. } => {
            let ty = expr.ty.as_ref()?;
            match catalog.resolve_type(program, ty) {
                LlvmType::Agg(id) => Some(catalog.get(id).has_ptr),
                LlvmType::Ptr => None,
                _ => Some(false),
            }
        }
        SpecExprKind::App { .. } => {
            let mut head = expr;
            while let SpecExprKind::App { func, .. } = &head.kind {
                head = func.as_ref();
            }
            if let SpecExprKind::Construct { ctor, .. } = &head.kind {
                if registry
                    .lookup(&ctor.module, &ctor.name)
                    .is_some_and(|i| i.is_enum)
                {
                    return Some(false);
                }
                match catalog.resolve_ctor_type(program, ctor, expr.ty.as_ref()) {
                    LlvmType::Agg(id) => Some(catalog.get(id).has_ptr),
                    LlvmType::Ptr => None,
                    _ => Some(false),
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn index_exprs<'a>(expr: &'a SpecExpr, out: &mut Vec<&'a SpecExpr>) {
    out.push(expr);
    match &expr.kind {
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Lambda { body: e, .. } => index_exprs(e, out),
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::Loop {
            condition: l,
            body: r,
        } => {
            index_exprs(l, out);
            index_exprs(r, out);
        }
        SpecExprKind::If(c, t, e) => {
            index_exprs(c, out);
            index_exprs(t, out);
            index_exprs(e, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => index_exprs(value, out),
                }
            }
            index_exprs(tail, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            index_exprs(scrut, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    index_exprs(g, out);
                }
                index_exprs(&a.body, out);
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            for e in es {
                index_exprs(e, out);
            }
        }
        SpecExprKind::Record { fields, .. } => {
            for (_, e) in fields {
                index_exprs(e, out);
            }
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                index_exprs(c, out);
            }
            index_exprs(body, out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => index_exprs(v, out),
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                index_exprs(s, out);
            }
            index_exprs(source, out);
            index_exprs(body, out);
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use flick_backend_support::specialize::arena_infer::FnArenaPlan;
    use flick_backend_support::specialize::{DefMode, SpecializedDef, SymbolId, ValueRep};
    use flick_ir::{FileId, IrType, Lit, Span, TypeRef};

    use super::super::prepare::specialize_for_target;
    use super::super::target::TargetProfile;
    use super::super::tests_fixtures::{int_ty, make_program, str_ty};
    use super::*;

    fn site(items: Vec<TypeRef>) -> SpecExpr {
        let ty = TypeRef::new(IrType::Tuple(items));
        plain(SpecExprKind::Tuple(Vec::new()), ty)
    }

    fn plain(kind: SpecExprKind, ty: TypeRef) -> SpecExpr {
        SpecExpr::unboxed(kind, Span::new(FileId::new(0), 0, 0), Some(ty))
    }

    /// The numbered types after the pruning of `if … then (Int, String) else
    /// (String, Int)`, whose first tuple lies `low` or high in memory.
    fn numbered(low: bool) -> String {
        let mut places = [(); 2].map(|()| Box::new(site(Vec::new())));
        places.sort_by_key(|place| ptr::from_ref::<SpecExpr>(place) as usize);
        if !low {
            places.reverse();
        }
        let [mut then, mut other] = places;
        *then = site(vec![int_ty(), str_ty()]);
        *other = site(vec![str_ty(), int_ty()]);
        let sites = [&then, &other].map(|place| ptr::from_ref::<SpecExpr>(place) as usize);
        let scope = ArenaScope {
            id: 0,
            kind: ArenaScopeKind::Function,
            initial_slab_bytes: 0,
            max_retained_bytes: 0,
            alloc_nodes: sites.into(),
            arena_locals: BTreeSet::new(),
            finalizable_nodes: BTreeSet::new(),
        };
        let condition = plain(SpecExprKind::Lit(Lit::Bool(true)), int_ty());
        let body = plain(SpecExprKind::If(Box::new(condition), then, other), int_ty());

        let program = make_program(Vec::new());
        let profile = TargetProfile::linux_x86_64();
        let mut specialized =
            specialize_for_target(&program, &[], profile, None, None, None, false)
                .expect("an empty program");
        let name = SymbolId("f".to_owned());
        let definition = SpecializedDef {
            symbol: name.clone(),
            source: ("Main".to_owned(), "f".to_owned()),
            mode: DefMode::Specialized,
            direct_method: None,
            type_args: Vec::new(),
            runtime_dicts: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            rep: ValueRep::Boxed,
            ownership: None,
            span: body.span,
            body,
        };
        specialized.definitions.insert(name.clone(), definition);
        let mut plan = ArenaPlan::default();
        let of_function = FnArenaPlan {
            scopes: vec![scope],
            site_to_scope: sites.map(|site| (site, (0, false))).into(),
            loop_scopes: BTreeMap::new(),
            function_scope: Some(0),
        };
        plan.functions.insert(name, of_function);

        let mut catalog = UnboxedCatalog::build(&program, profile);
        let registry = TypeRegistry::build(&program, &mut catalog);
        prune_unboxed_arena_plan(
            &program,
            &specialized,
            &registry,
            &mut catalog,
            &mut plan,
            &mut ArenaReport::default(),
            &ArenaConfig::default(),
        );
        assert!(plan.functions.is_empty(), "both tuples live in registers");
        catalog.format_type_defs()
    }

    #[test]
    fn the_numbers_of_types_do_not_tell_where_expressions_lie_in_memory() {
        let types = numbered(true);
        assert_eq!(types.lines().count(), 2, "{types}");
        assert_eq!(types, numbered(false));
    }
}
