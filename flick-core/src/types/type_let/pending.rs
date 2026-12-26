//! Calls written or instantiated where they wait: once their unknowns are
//! solved, one may reject its input, which is reported where it was written.

use std::mem;

use super::eval::{self, BudgetKind, DiagTrace, EvalBudget, Fuel, Stop};
#[cfg(not(target_arch = "wasm32"))]
use super::eval::{CallCost, CostPlace};
use crate::diagnostics::{Diagnostic, codes};
#[cfg(not(target_arch = "wasm32"))]
use crate::source::FileId;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::Checker;
use crate::types::ty::Type;

impl Checker<'_> {
    #[cfg(not(target_arch = "wasm32"))]
    fn defining_file(&self, module: &str) -> Option<FileId> {
        if module == self.env.module {
            Some(self.file)
        } else {
            self.module_file.and_then(|lookup| lookup(module))
        }
    }

    #[cfg(target_arch = "wasm32")]
    #[allow(clippy::unused_self)]
    pub(in crate::types) fn with_reduction_provenance(
        &self,
        diag: Diagnostic,
        _trace: Option<&DiagTrace>,
        _written_text: Option<&str>,
    ) -> Diagnostic {
        diag
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(in crate::types) fn with_reduction_provenance(
        &self,
        mut diag: Diagnostic,
        trace: Option<&DiagTrace>,
        written_text: Option<&str>,
    ) -> Diagnostic {
        let Some(trace) = trace else {
            return diag;
        };
        let site = diag.span;
        if let Some((module, name, at, call_app)) = &trace.call {
            let shown_call = self.show_written(call_app);
            let suffix = if written_text != Some(shown_call.as_str())
                && !diag.message.contains(&format!("`{shown_call}`"))
            {
                format!(" (while reducing `{shown_call}`)")
            } else {
                String::new()
            };
            if let (Some(file), Some([s, e])) = (self.defining_file(module), at) {
                let span = Span::new(file, *s, *e);
                if site != Some(span) {
                    diag = diag.with_related(span, format!("defined in `{name}`{suffix}"));
                }
            } else if let Some(site) = site
                && !module.is_empty()
            {
                diag = diag.with_related(site, format!("defined in `{module}.{name}`{suffix}"));
            }
        }
        if let (Some(site), Some(app)) = (site, &trace.application) {
            let shown_app = self.show_written(app);
            let same_as_call = trace
                .call
                .as_ref()
                .is_some_and(|(_, _, _, c)| self.show_written(c) == shown_app);
            if !same_as_call
                && written_text != Some(shown_app.as_str())
                && !diag.message.contains(&format!("`{shown_app}`"))
            {
                diag = diag.with_related(site, format!("while reducing `{shown_app}`"));
            }
        }
        for b in &trace.branches {
            if let Some(file) = self.defining_file(&b.module) {
                diag = diag.with_related(Span::new(file, b.span[0], b.span[1]), b.label);
            }
        }
        if let Some((kind, limit, calls)) = &trace.spent {
            for (span, note) in calls
                .iter()
                .filter_map(|cost| self.cost_note(*kind, *limit, cost))
            {
                diag = diag.with_related(span, note);
            }
        }
        diag
    }

    /// Where a call that spent at least a tenth of `limit` is written, and
    /// how much it spent.
    #[cfg(not(target_arch = "wasm32"))]
    fn cost_note(&self, kind: BudgetKind, limit: u64, cost: &CallCost) -> Option<(Span, String)> {
        let (span, call, calls) = match &cost.place {
            CostPlace::Expression => return None,
            CostPlace::Call { at, .. } => {
                let call = "this call".to_owned();
                (Span::new(self.file, at[0], at[1]), call, false)
            }
            CostPlace::Body { module, name, at } => {
                let [start, end] = (*at)?;
                let span = Span::new(self.defining_file(module)?, start, end);
                (span, format!("the calls in `{name}`"), true)
            }
        };
        let spent = cost.stats.spent(kind);
        if spent * 10 < limit {
            return None;
        }
        let (take, make, nest) = if calls {
            ("take", "make", "nest")
        } else {
            ("takes", "makes", "nests")
        };
        let did = match kind {
            BudgetKind::Steps => format!("{take} {spent} of the {limit} steps"),
            BudgetKind::Depth => format!("{nest} {spent} deep"),
            BudgetKind::Nodes => format!("{make} {spent} of the {limit} type nodes"),
            BudgetKind::SymbolBytes => {
                format!("{make} {spent} of the {limit} UTF-8 symbol bytes")
            }
            BudgetKind::IntBits => return None,
        };
        Some((span, format!("{call} {did}")))
    }

    /// Prefer the underlying reduction error when comparing computed types:
    /// a domain error is `T096`, a limit or the budget `T100`; a call that
    /// waits is no error of its own.
    pub(in crate::types) fn index_mismatch(
        &self,
        left: &Type,
        right: &Type,
        span: Span,
    ) -> Option<Diagnostic> {
        [left, right]
            .into_iter()
            .filter(|ty| self.is_type_computation(ty))
            .find_map(|ty| {
                let head = self
                    .borrowed_head_observing(ty, false, &mut |_, _| true)
                    .into_owned();
                let mut fuel = Fuel::traced(EvalBudget::COMPILE);
                let stop = self.normalize_index(&head, &mut fuel).err()?;
                let (code, message) = match &stop {
                    Stop::Domain(why) => (codes::T096, why.clone()),
                    Stop::Limit(why) => (codes::T100, why.clone()),
                    Stop::Budget(kind) => (
                        codes::T100,
                        self.reduction_over_budget(ty, None, *kind, fuel.budget()),
                    ),
                    Stop::Stuck | Stop::Cancelled => return None,
                };
                Some(self.with_reduction_provenance(
                    Diagnostic::error(code, message, span),
                    fuel.trace_of(&stop),
                    None,
                ))
            })
    }

    /// The message of a reduction of `ty` past its budget.
    pub(in crate::types) fn reduction_over_budget(
        &self,
        ty: &Type,
        written: Option<&str>,
        kind: BudgetKind,
        budget: EvalBudget,
    ) -> String {
        let shown = written.map_or_else(|| self.show_written(ty), ToOwned::to_owned);
        match kind {
            BudgetKind::Steps => format!(
                "reducing `{shown}` takes more than {} steps: compute less",
                budget.steps
            ),
            BudgetKind::Depth => format!(
                "reducing `{shown}` nests deeper than {} frames: compute less, or in a tail call",
                budget.depth
            ),
            BudgetKind::Nodes => format!(
                "reducing `{shown}` materialized more than {} type nodes",
                budget.max_nodes
            ),
            BudgetKind::SymbolBytes => format!(
                "reducing `{shown}` exceeded the limit of {} UTF-8 symbol bytes",
                budget.max_symbol_bytes
            ),
            BudgetKind::IntBits => format!(
                "reducing `{shown}` leaves the range of a {}-bit type-level number",
                budget.max_int_bits
            ),
        }
    }

    /// Reduces once more each call that waited where it was written or
    /// instantiated: one that rejects its input now is reported there.
    pub(in crate::types) fn check_pending_indices(&mut self) {
        for (ty, span, written) in mem::take(&mut self.indices.pending) {
            let zonked = self.zonk(&ty);
            let mut fuel = Fuel::traced(EvalBudget::COMPILE);
            let Err(stop) = self.normalize_index(&zonked, &mut fuel) else {
                continue;
            };
            let (code, message) = match &stop {
                Stop::Domain(why) => (codes::T096, why.clone()),
                Stop::Limit(why) => (codes::T100, why.clone()),
                Stop::Budget(kind) => (
                    codes::T100,
                    self.reduction_over_budget(&zonked, written.as_deref(), *kind, fuel.budget()),
                ),
                _ => continue,
            };
            if !self
                .diagnostics
                .iter()
                .any(|d| d.code == code && d.span == Some(span) && d.message == message)
            {
                let diag = self.with_reduction_provenance(
                    Diagnostic::error(code, message, span),
                    fuel.trace_of(&stop),
                    written.as_deref(),
                );
                self.diagnostic(diag);
            }
        }
    }

    /// The normal form of a type-level computation where a type is needed;
    /// a computation over its budget or outside a primitive's domain is
    /// reported.
    pub(in crate::types) fn reduce_type(&mut self, ty: &Type, node: &Node) -> Type {
        let mut fuel = Fuel::new(eval::STEPS);
        match self.normalize_index(ty, &mut fuel) {
            Ok(normal) => normal,
            Err(Stop::Stuck) => ty.clone(),
            #[cfg(target_arch = "wasm32")]
            Err(stop) => self.reduction_stopped_with(stop, None, node),
            #[cfg(not(target_arch = "wasm32"))]
            Err(_) => {
                let mut traced = Fuel::traced(EvalBudget::COMPILE);
                let stop = self
                    .normalize_index(ty, &mut traced)
                    .err()
                    .unwrap_or(Stop::Budget(BudgetKind::Steps));
                let trace = traced.trace_of(&stop);
                self.reduction_stopped_with(stop, trace, node)
            }
        }
    }

    /// Reports why the computation written at `node` stops short of a value.
    pub(in crate::types) fn reduction_stopped(&mut self, stop: Stop, node: &Node) -> Type {
        self.reduction_stopped_with(stop, None, node)
    }

    fn reduction_stopped_with(
        &mut self,
        stop: Stop,
        trace: Option<&DiagTrace>,
        node: &Node,
    ) -> Type {
        let text = self.text_of(node);
        let span = self.span(node);
        let (code, message) = match stop {
            Stop::Domain(why) => (codes::T096, format!("`{text}` does not reduce: {why}")),
            Stop::Limit(why) => (codes::T100, format!("reducing `{text}` stops: {why}")),
            Stop::Budget(kind) => (
                codes::T100,
                self.reduction_over_budget(&Type::Error, Some(&text), kind, EvalBudget::COMPILE),
            ),
            _ => (
                codes::T100,
                format!(
                    "reducing `{text}` takes more than {} steps: compute less",
                    eval::STEPS
                ),
            ),
        };
        let diag = self.with_reduction_provenance(
            Diagnostic::error(code, message, span),
            trace,
            Some(&text),
        );
        self.diagnostic(diag);
        Type::Error
    }
}
