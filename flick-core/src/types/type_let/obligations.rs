//! Type-level equalities that wait. Unification never takes a call apart:
//! from `F a ~ F b` nothing follows of `a` and `b`, since a function may
//! give one answer for many arguments. When one side is a call that waits
//! for an unknown, the equality is kept and decided once the unknown is
//! solved: when classes are solved, and finally at the end of the item,
//! where one still undecided is an error (T101), and one over its budget
//! another (T100).

use std::mem;

use super::eval::{self, BudgetKind, DiagTrace, EvalBudget, Fuel, Stop, is_neutral};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::Checker;
use crate::types::ty::{Builtin, Fun, Index, Type};
use crate::types::unify::{Mismatch, Unified};

/// The equalities of one item that wait, and where the expression being
/// checked is: where one that fails is reported.
#[derive(Default)]
pub(in crate::types) struct Obligations {
    pub(in crate::types) at: Option<Span>,
    pub(in crate::types) pending: Vec<Waiting>,
}

/// An equality that waits, and what decides it.
pub(in crate::types) struct Waiting {
    a: Type,
    b: Type,
    at: Option<Span>,
    /// The equalities of the GADT branches it arose in.
    givens: Vec<Type>,
}

/// Whether the type is a call that waits, at its head.
pub(in crate::types) fn waits(ty: &Type) -> bool {
    matches!(ty, Type::Index(i) if matches!(**i, Index::Apply { .. })) && is_neutral(ty)
}

impl Checker<'_> {
    /// Keeps `a ~ b` to decide once what it waits for is known.
    pub(in crate::types) fn defer_index(&mut self, a: &Type, b: &Type) {
        let waiting = Waiting {
            a: a.clone(),
            b: b.clone(),
            at: self.cx.index.at,
            givens: self.facts_in_force(),
        };
        self.cx.index.pending.push(waiting);
    }

    /// Decides the equalities that wait as far as their unknowns allow;
    /// with `report`, one still open is an error.
    pub(in crate::types) fn settle_indices_now(&mut self, report: bool) {
        // each pass decides some or stops: unification may defer a part again
        for _ in 0..8 {
            let pending = mem::take(&mut self.cx.index.pending);
            if pending.is_empty() {
                return;
            }
            let before = pending.len();
            for w in pending {
                self.under(&w.givens, |this| this.retry(&w));
            }
            if self.cx.index.pending.len() >= before {
                break;
            }
        }
        if !report {
            return;
        }
        for w in mem::take(&mut self.cx.index.pending) {
            self.under(&w.givens, |this| this.report_waiting(&w));
        }
    }

    fn retry(&mut self, waiting: &Waiting) {
        let (a, b) = (self.zonk(&waiting.a), self.zonk(&waiting.b));
        // what defers again keeps where it was written
        let outer = mem::replace(&mut self.cx.index.at, waiting.at);
        let unified = self.unify(&a, &b);
        self.cx.index.at = outer;
        if let Err(mismatch) = unified {
            let span = waiting.at.unwrap_or_else(|| self.item_span());
            self.mismatch(&mismatch, &a, &b, span);
        }
    }

    fn report_waiting(&mut self, Waiting { a, b, at, .. }: &Waiting) {
        let span = at.unwrap_or_else(|| self.item_span());
        #[cfg_attr(target_arch = "wasm32", allow(unused_mut))]
        let mut trace: Option<Box<DiagTrace>> = None;
        let mut budget_hit: Option<BudgetKind> = None;
        let mut limit_msg: Option<String> = None;
        for t in [a, b] {
            let mut fuel = Fuel::traced(EvalBudget::COMPILE);
            let stop = self.normalize_index(t, &mut fuel).err();
            if let Some(stop) = &stop {
                fuel.trace_of(stop);
            }
            match stop {
                Some(Stop::Budget(kind)) => {
                    budget_hit.get_or_insert(kind);
                }
                Some(Stop::Limit(why)) => {
                    limit_msg.get_or_insert(why);
                }
                _ => {}
            }
            #[cfg(not(target_arch = "wasm32"))]
            if trace.is_none()
                && fuel
                    .diag
                    .as_deref()
                    .is_some_and(|d| d.call.is_some() || !d.branches.is_empty())
            {
                trace = fuel.diag;
            }
        }
        if let Err(Stop::Budget(kind)) = self.same_call(a, b) {
            budget_hit.get_or_insert(kind);
        }
        let (shown_a, shown_b) = (self.show(a), self.show(b));
        let (code, message) = if let Some(why) = limit_msg {
            (
                codes::T100,
                format!("comparing `{shown_a}` with `{shown_b}` stops: {why}"),
            )
        } else if let Some(kind) = budget_hit {
            let msg = match kind {
                BudgetKind::Steps => format!(
                    "comparing `{shown_a}` with `{shown_b}` reduces past the budget of {} steps",
                    eval::STEPS
                ),
                BudgetKind::Depth => format!(
                    "comparing `{shown_a}` with `{shown_b}` nests deeper than {} frames",
                    EvalBudget::COMPILE.depth
                ),
                BudgetKind::Nodes => format!(
                    "comparing `{shown_a}` with `{shown_b}` materialized more than {} type nodes",
                    EvalBudget::COMPILE.max_nodes
                ),
                BudgetKind::SymbolBytes => format!(
                    "comparing `{shown_a}` with `{shown_b}` exceeded the limit of {} UTF-8 symbol bytes",
                    EvalBudget::COMPILE.max_symbol_bytes
                ),
                BudgetKind::IntBits => format!(
                    "comparing `{shown_a}` with `{shown_b}` exceeded the {}-bit type-level number range",
                    EvalBudget::COMPILE.max_int_bits
                ),
            };
            (codes::T100, msg)
        } else {
            (
                codes::T101,
                format!(
                    "whether `{shown_a}` is `{shown_b}` waits for a type that stays unknown: a type-level call is equal to a type only once it reduces"
                ),
            )
        };
        let diag = self.with_reduction_provenance(
            Diagnostic::error(code, message, span),
            trace.as_deref(),
            None,
        );
        self.diagnostic(diag);
    }

    /// Unifies an index with another type: data by its constructors, and a
    /// call that waits by deferring the equality.
    pub(in crate::types) fn unify_index_with(&mut self, a: &Type, b: &Type) -> Unified {
        // an operation of the core library on records that waits is equal
        // only to itself, at once: what it returns says nothing of its inputs
        let same = |this: &Self| a == b || this.same_call(a, b) == Ok(true);
        if (row_call(a) || row_call(b)) && (waits(a) || waits(b)) {
            return if same(self) {
                Ok(())
            } else {
                Err(Mismatch::Types(a.clone(), b.clone()))
            };
        }
        if waits(a) || waits(b) {
            if !same(self) {
                self.defer_index(a, b);
            }
            return Ok(());
        }
        match (a, b) {
            (Type::Index(x), Type::Index(y)) => self.unify_indices(x, y, (a, b)),
            _ => Err(Mismatch::Types(a.clone(), b.clone())),
        }
    }
}

impl Checker<'_> {
    /// Where the top-level item being checked is declared.
    fn item_span(&self) -> Span {
        let decl = self.top.current_decl();
        decl.map_or(Span::new(self.file, 0, 0), |d| self.span(d))
    }
}

/// A call of an operation of the core library on records or symbols.
pub(in crate::types) fn row_call(ty: &Type) -> bool {
    matches!(ty, Type::Index(index) if matches!(
        &**index,
        Index::Apply { fun: Fun::Builtin(Builtin::Row(_)), .. }
    ))
}
