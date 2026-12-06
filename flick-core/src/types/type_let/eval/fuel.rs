//! Fuel, cancellation, blocked-scrutinee reporting, and diagnostic provenance
//! for type-level reduction.

use std::sync::atomic::{AtomicBool, Ordering};

use crate::logic::conversion::Step;
use crate::types::Checker;
#[cfg(not(target_arch = "wasm32"))]
use crate::types::env::Form;
use crate::types::ty::Type;
#[cfg(not(target_arch = "wasm32"))]
use crate::types::ty::{Fun, Index, Term};

/// The steps one reduction may take before it reports its budget.
// shortcut: fixed budgets; #1377 measures and makes them configurable
pub(in crate::types::type_let) const STEPS: u32 = 100_000;
/// How deeply evaluation may nest outside tail position.
const DEPTH: u32 = 500;

/// Step and non-tail recursion bounds for type-level reduction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EvalBudget {
    pub steps: u32,
    pub depth: u32,
}

impl EvalBudget {
    pub const COMPILE: Self = Self {
        steps: STEPS,
        depth: DEPTH,
    };
    pub const INTERACTIVE: Self = Self {
        steps: 10_000,
        depth: 250,
    };
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone)]
pub(in crate::types) struct SelectedBranch {
    pub(in crate::types) module: String,
    pub(in crate::types) span: [u32; 2],
    pub(in crate::types) label: &'static str,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, Default)]
pub(in crate::types) struct DiagTrace {
    active: Vec<(String, String, Option<[u32; 2]>, Type)>,
    pub(in crate::types) call: Option<(String, String, Option<[u32; 2]>, Type)>,
    pub(in crate::types) application: Option<Type>,
    pub(in crate::types) branches: Vec<SelectedBranch>,
}

#[cfg(target_arch = "wasm32")]
#[derive(Debug, Clone, Default)]
pub(in crate::types) struct DiagTrace;

/// Why a reduction gave no value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::types) enum Stop {
    /// It ran out of steps or depth.
    Budget,
    /// An interactive query cancelled the reduction.
    Cancelled,
    /// A value grew past what an index may hold, said how.
    Limit(String),
    /// A primitive was applied outside its domain.
    Domain(String),
    /// It needs a value that is not known yet; a call catches this and
    /// stands for itself.
    Stuck,
}

/// What reducing may still spend, and the steps it took when they are kept
/// as the conversion evidence of a proof.
pub(in crate::types) struct Fuel<'a> {
    steps: u32,
    pub(super) depth: u32,
    pub(super) max_depth: u32,
    pub(in crate::types) cancelled: Option<&'a AtomicBool>,
    pub(in crate::types) blocked: Option<Type>,
    pub(in crate::types) trace: Option<Vec<Step>>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) diag: Option<Box<DiagTrace>>,
}

impl<'a> Fuel<'a> {
    pub(in crate::types) fn new(steps: u32) -> Self {
        Self::with_budget(EvalBudget {
            steps,
            depth: DEPTH,
        })
    }

    pub(in crate::types) fn with_budget(budget: EvalBudget) -> Self {
        Fuel {
            steps: budget.steps,
            depth: 0,
            max_depth: budget.depth,
            cancelled: None,
            blocked: None,
            trace: None,
            #[cfg(not(target_arch = "wasm32"))]
            diag: None,
        }
    }

    pub(in crate::types) fn interactive(
        budget: EvalBudget,
        cancelled: Option<&'a AtomicBool>,
    ) -> Self {
        Fuel {
            cancelled,
            ..Self::with_budget(budget)
        }
    }

    pub(in crate::types) fn traced(budget: EvalBudget) -> Self {
        Fuel {
            #[cfg(not(target_arch = "wasm32"))]
            diag: Some(Box::default()),
            ..Self::with_budget(budget)
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) fn diag_ref(&self) -> Option<&DiagTrace> {
        self.diag.as_deref()
    }

    #[cfg(target_arch = "wasm32")]
    #[allow(clippy::unused_self)]
    pub(in crate::types) fn diag_ref(&self) -> Option<&DiagTrace> {
        None
    }

    #[cold]
    #[inline(never)]
    pub(super) fn stuck(&mut self, scrutinee: Type) -> Stop {
        if self.blocked.is_none() {
            self.blocked = Some(scrutinee);
        }
        Stop::Stuck
    }

    #[inline]
    pub(in crate::types) fn check_cancelled(&self) -> Result<(), Stop> {
        if self
            .cancelled
            .is_some_and(|flag| flag.load(Ordering::Relaxed))
        {
            return Err(Stop::Cancelled);
        }
        Ok(())
    }

    pub(super) fn push_step(&mut self, step: Step) {
        if let Some(trace) = &mut self.trace {
            trace.push(step);
        }
    }

    pub(super) fn step(&mut self) -> Result<(), Stop> {
        self.check_cancelled()?;
        self.steps = self.steps.checked_sub(1).ok_or(Stop::Budget)?;
        Ok(())
    }
}

impl Checker<'_> {
    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn push_diag_call(&self, fun: &Fun, args: &[Type], fuel: &mut Fuel<'_>) {
        if let Fun::Let { module, name } = fun
            && let Some(body) = self.let_body(module, name)
        {
            let shown_args: Vec<Type> = args
                .iter()
                .map(|a| self.index_normal(a).unwrap_or_else(|_| a.clone()))
                .collect();
            let app = super::index(Index::Apply {
                fun: fun.clone(),
                args: shown_args,
            });
            if let Some(diag) = fuel.diag.as_deref_mut() {
                diag.active
                    .push((module.clone(), name.clone(), body.at, app));
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn finish_diag_call(
        &self,
        fun: &Fun,
        args: &[Type],
        pushed: bool,
        failed: bool,
        fuel: &mut Fuel<'_>,
    ) {
        if failed {
            let shown_args: Vec<Type> = args
                .iter()
                .map(|a| self.index_normal(a).unwrap_or_else(|_| a.clone()))
                .collect();
            if let Some(diag) = fuel.diag.as_deref_mut() {
                if !matches!(fun, Fun::Thunk { .. }) && diag.application.is_none() {
                    diag.application = Some(super::index(Index::Apply {
                        fun: fun.clone(),
                        args: shown_args,
                    }));
                }
                if diag.call.is_none() {
                    diag.call = diag.active.last().cloned();
                }
            }
        }
        if pushed && let Some(diag) = fuel.diag.as_deref_mut() {
            diag.active.pop();
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[cold]
    #[inline(never)]
    pub(super) fn record_branch(
        &self,
        term: &Term,
        index: usize,
        label: &'static str,
        fuel: &mut Fuel<'_>,
    ) {
        let Some(diag) = &mut fuel.diag else {
            return;
        };
        if diag.branches.len() >= 4 {
            return;
        }
        let found = diag
            .active
            .iter()
            .rev()
            .find_map(|(m, n, _, _)| {
                let body = self.let_body(m, n)?;
                Some((m.clone(), body.branch_span(term, index)?))
            })
            .or_else(|| {
                self.env.own_types().find_map(|(_, def)| match &def.form {
                    Form::TypeLet {
                        body: Some(body), ..
                    } => Some((self.env.module.clone(), body.branch_span(term, index)?)),
                    _ => None,
                })
            });
        if let Some((module, span)) = found
            && !diag
                .branches
                .iter()
                .any(|b| b.module == module && b.span == span)
        {
            diag.branches.push(SelectedBranch {
                module,
                span,
                label,
            });
        }
    }
}
