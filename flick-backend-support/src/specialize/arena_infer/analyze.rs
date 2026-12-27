//! Intra-procedural analyzer state and entry point for conservative
//! bounded-arena placement (`#2564`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_ir::Span;

use super::borrow::compute_param_borrows;
use super::walk::{
    QuickScan, classify_alloc, collect_pat_names, expr_id, is_scalar_type, quick_scan, strip_lifts,
    unwrap_body, visit_children,
};
use super::{
    ArenaAllocKind, ArenaConfig, ArenaPlan, ArenaReport, ArenaScopeKind, ArenaSkipReason,
    FnArenaPlan,
};
use crate::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram, SymbolId,
};

/// Top-level entry point called by [`super::infer_arenas`].
pub(super) fn run_infer(
    program: &SpecializedProgram,
    config: &ArenaConfig,
) -> (ArenaPlan, ArenaReport) {
    let mut plan = ArenaPlan::default();
    let mut report = ArenaReport::default();

    plan.param_borrows = compute_param_borrows(program, config);
    let call_graph = build_call_graph(program);

    for (sym, def) in &program.definitions {
        if def.mode != DefMode::Specialized || !def.runtime_dicts.is_empty() {
            report.fast_skipped_functions += 1;
            continue;
        }
        let mut scan = QuickScan::default();
        quick_scan(&def.body, &mut scan);
        if !scan.has_alloc {
            report.fast_skipped_functions += 1;
            continue;
        }
        report.analyzed_functions += 1;
        if scan.has_effect_or_suspend {
            record_all_skipped(
                sym,
                &def.body,
                ArenaSkipReason::SuspendingOrEffectful,
                &mut report,
            );
            continue;
        }
        if let Some(fn_plan) = analyze_function(
            sym,
            def,
            &plan.param_borrows,
            &call_graph,
            config,
            &mut report,
        ) && !fn_plan.is_empty()
        {
            report.admitted_functions += 1;
            report.admitted_scopes += fn_plan.scopes.len();
            plan.functions.insert(sym.clone(), fn_plan);
        }
    }

    (plan, report)
}

fn build_call_graph(program: &SpecializedProgram) -> BTreeMap<SymbolId, BTreeSet<SymbolId>> {
    let mut graph = BTreeMap::new();
    for (sym, def) in &program.definitions {
        let mut callees = BTreeSet::new();
        collect_direct_callees(&def.body, &mut callees);
        graph.insert(sym.clone(), callees);
    }
    graph
}

fn collect_direct_callees(expr: &SpecExpr, out: &mut BTreeSet<SymbolId>) {
    if let SpecExprKind::CallDirect { target, .. } = &expr.kind {
        out.insert(target.clone());
    }
    visit_children(expr, &mut |child| collect_direct_callees(child, out));
}

fn record_all_skipped(
    sym: &SymbolId,
    expr: &SpecExpr,
    reason: ArenaSkipReason,
    report: &mut ArenaReport,
) {
    if let Some((kind, _)) = classify_alloc(expr) {
        report.record_skip(sym, expr_id(expr), None, kind, expr.span, reason);
    }
    visit_children(expr, &mut |child| {
        record_all_skipped(sym, child, reason, report);
    });
}

#[derive(Debug, Clone)]
pub(super) struct CandidateRec {
    pub(super) node_id: usize,
    pub(super) binding: Option<String>,
    pub(super) bound_local: Option<usize>,
    pub(super) kind: ArenaAllocKind,
    pub(super) boxed_unknown: bool,
    pub(super) span: Span,
    pub(super) scope_id: usize,
    pub(super) escape_reason: Option<ArenaSkipReason>,
    pub(super) field_escape: Option<ArenaSkipReason>,
    pub(super) child_sources: Vec<ChildSource>,
}

#[derive(Debug, Clone)]
pub(super) enum ChildSource {
    ScalarOrStatic,
    AllocNode(usize),
    Local(usize),
    ExternalRc,
}

#[derive(Debug, Clone, Default)]
pub(super) struct LocalInfo {
    pub(super) name: String,
    pub(super) scope_id: usize,
    pub(super) alloc_node: Option<usize>,
    /// `(source_local_id, is_field_projection)` edges for aliases/projections.
    pub(super) alias_locals: Vec<(usize, bool)>,
    /// `(source_alloc_node_id, is_field_projection)` edges for composite/destructured RHS.
    pub(super) alias_allocs: Vec<(usize, bool)>,
    pub(super) tail_slice_of: Option<usize>,
    pub(super) may_be_external: bool,
    pub(super) self_escape: Option<ArenaSkipReason>,
    pub(super) field_escape: Option<ArenaSkipReason>,
    pub(super) uses: usize,
}

pub(super) struct FnAnalyzer<'a> {
    pub(super) sym: &'a SymbolId,
    pub(super) borrows: &'a BTreeMap<SymbolId, Vec<bool>>,
    pub(super) call_graph: &'a BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    pub(super) config: &'a ArenaConfig,
    pub(super) scopes: Vec<(ArenaScopeKind, Option<usize>)>,
    pub(super) candidates: Vec<CandidateRec>,
    pub(super) cand_index: BTreeMap<usize, usize>,
    pub(super) locals: Vec<LocalInfo>,
    pub(super) env: BTreeMap<String, usize>,
    pub(super) container_children: Vec<(usize, usize)>,
    pub(super) local_stored_in: Vec<(usize, usize)>,
    pub(super) slice_promotions: usize,
}

impl<'a> FnAnalyzer<'a> {
    fn new(
        sym: &'a SymbolId,
        borrows: &'a BTreeMap<SymbolId, Vec<bool>>,
        call_graph: &'a BTreeMap<SymbolId, BTreeSet<SymbolId>>,
        config: &'a ArenaConfig,
    ) -> Self {
        Self {
            sym,
            borrows,
            call_graph,
            config,
            scopes: vec![(ArenaScopeKind::Function, None)],
            candidates: Vec::new(),
            cand_index: BTreeMap::new(),
            locals: Vec::new(),
            env: BTreeMap::new(),
            container_children: Vec::new(),
            local_stored_in: Vec::new(),
            slice_promotions: 0,
        }
    }

    pub(super) fn target_reaches_self(&self, target: &SymbolId) -> bool {
        if target == self.sym {
            return true;
        }
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        visited.insert(target);
        queue.push_back(target);
        while let Some(cur) = queue.pop_front() {
            if let Some(nexts) = self.call_graph.get(cur) {
                for nxt in nexts {
                    if nxt == self.sym {
                        return true;
                    }
                    if visited.insert(nxt) {
                        queue.push_back(nxt);
                    }
                }
            }
        }
        false
    }

    pub(super) fn scope_outlives(&self, outer: usize, inner: usize) -> bool {
        let mut cur = Some(inner);
        while let Some(s) = cur {
            if s == outer {
                return true;
            }
            cur = self.scopes[s].1;
        }
        false
    }

    pub(super) fn push_loop_scope(&mut self, parent: usize, loop_node_id: usize) -> usize {
        let id = self.scopes.len();
        self.scopes
            .push((ArenaScopeKind::LoopIteration { loop_node_id }, Some(parent)));
        id
    }

    pub(super) fn define_local(&mut self, info: LocalInfo) -> usize {
        let id = self.locals.len();
        let name = info.name.clone();
        self.locals.push(info);
        self.env.insert(name, id);
        id
    }

    pub(super) fn lookup_local(&self, name: &str) -> Option<usize> {
        self.env.get(name).copied()
    }

    pub(super) fn mark_local_self_escape(&mut self, name: &str, reason: ArenaSkipReason) {
        if let Some(lid) = self.lookup_local(name)
            && self.locals[lid].self_escape.is_none()
        {
            self.locals[lid].self_escape = Some(reason);
        }
    }

    pub(super) fn collect_value_sources(
        &self,
        expr: &SpecExpr,
        out_locals: &mut Vec<(usize, bool)>,
        out_allocs: &mut Vec<(usize, bool)>,
        out_external: &mut bool,
    ) {
        let inner = strip_lifts(expr);
        match &inner.kind {
            SpecExprKind::Lit(_) => {}
            SpecExprKind::Local(n) => {
                if !is_scalar_type(inner.ty.as_ref(), self.config) {
                    if let Some(lid) = self.lookup_local(n) {
                        out_locals.push((lid, false));
                    } else {
                        *out_external = true;
                    }
                }
            }
            SpecExprKind::Box { expr: e, .. } | SpecExprKind::Unbox { expr: e, .. } => {
                self.collect_value_sources(e, out_locals, out_allocs, out_external);
            }
            SpecExprKind::FieldOffset { record, .. }
            | SpecExprKind::FieldByLabel { record, .. } => {
                let rec = strip_lifts(record);
                if let SpecExprKind::Local(n) = &rec.kind
                    && let Some(lid) = self.lookup_local(n)
                {
                    out_locals.push((lid, true));
                } else if self.cand_index.contains_key(&expr_id(rec)) {
                    out_allocs.push((expr_id(rec), true));
                }
                if !is_scalar_type(inner.ty.as_ref(), self.config) {
                    *out_external = true;
                }
            }
            SpecExprKind::If(_, t, e) => {
                self.collect_value_sources(t, out_locals, out_allocs, out_external);
                self.collect_value_sources(e, out_locals, out_allocs, out_external);
            }
            SpecExprKind::Block(_, tail) => {
                self.collect_value_sources(tail, out_locals, out_allocs, out_external);
            }
            SpecExprKind::Match(_, arms) => {
                for arm in arms {
                    self.collect_value_sources(&arm.body, out_locals, out_allocs, out_external);
                }
            }
            _ => {
                if self.cand_index.contains_key(&expr_id(inner)) {
                    out_allocs.push((expr_id(inner), false));
                } else if !is_scalar_type(inner.ty.as_ref(), self.config) {
                    *out_external = true;
                }
            }
        }
    }

    pub(super) fn register_candidate(
        &mut self,
        expr: &SpecExpr,
        binding: Option<String>,
        scope_id: usize,
        escape_ctx: Option<ArenaSkipReason>,
        child_exprs: &[&SpecExpr],
    ) {
        let Some((kind, boxed_unknown)) = classify_alloc(expr) else {
            return;
        };
        let nid = expr_id(expr);
        let mut child_sources = Vec::new();
        let mut child_allocs = Vec::new();
        let mut child_locals = Vec::new();
        if !matches!(
            kind,
            ArenaAllocKind::StringConcat
                | ArenaAllocKind::StringSlice
                | ArenaAllocKind::StringFromInt
                | ArenaAllocKind::Bytes
        ) {
            for c in child_exprs {
                let mut ls = Vec::new();
                let mut als = Vec::new();
                let mut ext = false;
                self.collect_value_sources(c, &mut ls, &mut als, &mut ext);
                for (cid, _) in als {
                    child_sources.push(ChildSource::AllocNode(cid));
                    child_allocs.push(cid);
                }
                for (lid, is_field) in ls {
                    if is_field {
                        child_sources.push(ChildSource::ExternalRc);
                    } else {
                        child_sources.push(ChildSource::Local(lid));
                    }
                    child_locals.push(lid);
                }
                if ext {
                    child_sources.push(ChildSource::ExternalRc);
                } else if child_sources.is_empty() {
                    child_sources.push(ChildSource::ScalarOrStatic);
                }
            }
        }
        let idx = self.candidates.len();
        self.candidates.push(CandidateRec {
            node_id: nid,
            binding,
            bound_local: None,
            kind,
            boxed_unknown,
            span: expr.span,
            scope_id,
            escape_reason: escape_ctx,
            field_escape: None,
            child_sources,
        });
        self.cand_index.insert(nid, idx);
        for cid in child_allocs {
            self.container_children.push((cid, nid));
        }
        for lid in child_locals {
            self.local_stored_in.push((lid, nid));
        }
    }
}

fn analyze_function(
    sym: &SymbolId,
    def: &SpecializedDef,
    borrows: &BTreeMap<SymbolId, Vec<bool>>,
    call_graph: &BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    config: &ArenaConfig,
    report: &mut ArenaReport,
) -> Option<FnArenaPlan> {
    let (params, body) = unwrap_body(&def.body);
    let mut analyzer = FnAnalyzer::new(sym, borrows, call_graph, config);
    for p in params {
        let mut names = Vec::new();
        collect_pat_names(&p.pat, &mut names);
        for n in names {
            analyzer.define_local(LocalInfo {
                name: n,
                scope_id: 0,
                may_be_external: true,
                ..LocalInfo::default()
            });
        }
    }
    analyzer.walk_expr(body, 0, Some(ArenaSkipReason::EscapesReturn), None);
    let plan = analyzer.finalize(report);
    (!plan.is_empty()).then_some(plan)
}
