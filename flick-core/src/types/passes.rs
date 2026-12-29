//! A value that passes its service rows through: each runtime step it takes
//! of its own is at a row its signature quantifies (a call of an argument, or
//! of another such value, at that row) or a raise. Instantiated with local
//! state alone, a call of it runs only local code, so a `mut` block of a pure
//! function may make it.

use std::{iter, mem};

use super::kinds::Kind;
use super::local_storage::state_region;
use super::ty::{Effects, Type};
use super::typing::Ref;
use super::{Checker, Elem};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::{Node, foreign_specializations};
use crate::syntax::kind::SyntaxKind as K;

#[derive(Default)]
pub(super) struct RowSteps {
    current: Option<Steps>,
    /// Values whose steps wait for the rows of their group to be solved.
    ended: Vec<(String, Steps)>,
    /// Calls a local stage made of values that may pass their rows through,
    /// checked once every value of the module is judged and its rows solved.
    uses: Vec<LocalPass>,
}

impl RowSteps {
    pub(in crate::types) fn open_services(&self) -> impl Iterator<Item = &Type> {
        self.uses.iter().map(|call| &call.services)
    }
}

/// A call in a local stage of `callee`, needing `services`, where `bound`
/// are the regions the stage owns.
struct LocalPass {
    callee: (String, String),
    services: Type,
    bound: Vec<Type>,
    span: Span,
}

#[derive(Default)]
pub(super) struct Steps {
    binders: Vec<String>,
    /// What the binders stand for in the body, from its first step on.
    skolems: Vec<Type>,
    /// The service rows of the steps that are not raises.
    rows: Vec<Type>,
    /// The call about to be performed is a raise.
    pass_next: bool,
}

impl Checker<'_> {
    /// Starts recording the steps of the value of `scheme`, saving the outer record.
    pub(super) fn begin_row_steps(&mut self, scheme: &Type) -> Option<Steps> {
        let binders = row_binders(scheme);
        let steps = (!binders.is_empty()).then(|| Steps {
            binders,
            ..Steps::default()
        });
        mem::replace(&mut self.row_steps.current, steps)
    }

    /// Ends the value `name`, judged once the rows of its group are solved.
    pub(super) fn end_row_steps(&mut self, name: &str, outer: Option<Steps>) {
        if let Some(steps) = mem::replace(&mut self.row_steps.current, outer) {
            self.row_steps.ended.push((name.to_owned(), steps));
        }
    }

    /// The rows of the group are solved: a value passes its rows through when
    /// each step it took needs one of them alone.
    pub(super) fn settle_row_steps(&mut self) {
        for (name, steps) in mem::take(&mut self.row_steps.ended) {
            let skolems: Vec<Type> = steps
                .skolems
                .iter()
                .map(|t| self.store.resolve(t))
                .collect();
            let passes = steps.rows.iter().all(|row| {
                let norm = self.store.normalize(row);
                norm.entries.iter().all(|(label, _)| *label == Elem::Live)
                    && matches!(norm.tails.as_slice(), [tail] if skolems.contains(&self.store.resolve(tail)))
            });
            if passes {
                self.typing.passes.push((name, steps.binders));
            }
        }
    }

    /// A runtime step needing `services` of the value being checked.
    pub(super) fn note_step(&mut self, services: &Type) {
        let Some(steps) = &self.row_steps.current else {
            return;
        };
        // the signature's binders are the first type variables of its body
        let skolems: Vec<Type> = if steps.skolems.is_empty() {
            (steps.binders.iter())
                .filter_map(|name| {
                    (self.cx.tyvars.iter())
                        .find(|v| v.name == *name && v.kind == Kind::ServiceRow)
                        .map(|v| v.ty.clone())
                })
                .collect()
        } else {
            Vec::new()
        };
        let Some(steps) = &mut self.row_steps.current else {
            return;
        };
        if steps.skolems.is_empty() {
            steps.skolems = skolems;
        }
        if !mem::take(&mut steps.pass_next) {
            steps.rows.push(services.clone());
        }
    }

    /// Marks the next step as a raise, which needs no service.
    pub(super) fn mark_pass(&mut self, pass: bool) {
        if let Some(steps) = &mut self.row_steps.current {
            steps.pass_next |= pass;
        }
    }

    pub(super) fn clear_pass(&mut self) {
        if let Some(steps) = &mut self.row_steps.current {
            steps.pass_next = false;
        }
    }

    /// A call in a local stage of the value `head` names, whose runtime
    /// arrows each need one row variable: taken as local code now, and
    /// checked when the module is done that the value passes that row
    /// through and the row holds local state of the stage's regions alone.
    pub(super) fn local_pass(&mut self, head: &Node, effects: &Effects, span: Span) -> bool {
        let Some(Ref::Value { module, name }) = self.typing.names.get(&head.range()).cloned()
        else {
            return false;
        };
        let entity = Entity {
            module: module.clone(),
            namespace: Namespace::Value,
            name: name.clone(),
        };
        let Some(scheme) = self.env.value(&entity) else {
            return false;
        };
        if !arrows_pass(scheme, &row_binders(scheme)) {
            return false;
        }
        self.cx.runtime = true;
        self.cx
            .performed
            .push((effects.services.clone(), effects.errors.clone()));
        if effects.widened_from_pure.is_some() {
            let err_norm = self.store.normalize(&effects.errors);
            if !err_norm.entries.is_empty() {
                self.local_errors(&effects.errors, span);
            } else if !err_norm.tails.is_empty() {
                let site = self.cx.stage.error_site.unwrap_or(self.cx.stage.site);
                let bound = self.cx.stage.errors.clone();
                self.sub_row(&effects.errors, &bound, site, span, true);
            }
            self.cx
                .stage
                .storage
                .pending_at_once
                .push((Some(super::typing::range(span)), Some(effects.clone())));
        } else {
            self.local_errors(&effects.errors, span);
            self.cx.stage.storage.at_once = true;
        }
        self.record_local_call(effects, span);
        let bound = self.cx.stage.storage.bound.clone();
        let services = effects.services.clone();
        let callee = (module, name);
        let call = LocalPass {
            callee,
            services,
            bound,
            span,
        };
        self.row_steps.uses.push(call);
        true
    }

    /// Every local call of a value that may pass its rows through does.
    pub(super) fn check_local_passes(&mut self) {
        for call in mem::take(&mut self.row_steps.uses) {
            let (module, name) = &call.callee;
            let passes = if *module == self.env.module {
                Some(&self.typing.passes)
            } else {
                self.env.interface(module).map(|i| &i.passes)
            };
            let passes = passes.is_some_and(|p| p.iter().any(|(n, _)| n == name));
            if !(passes && self.only_local_state(&call.services, &call.bound)) {
                let message = format!(
                    "this calls `{name}`, which runs more than local code here: a `mut` block of a pure function calls a function of a row variable only when it takes no runtime step of its own and the row holds local state of the block alone"
                );
                self.error(codes::E001, call.span, message);
            }
        }
    }

    /// Whether `services` hold local state of `bound` regions alone, beside
    /// what is live; a local call needs no more, so a row still open is closed.
    fn only_local_state(&mut self, services: &Type, bound: &[Type]) -> bool {
        let norm = self.store.normalize(services);
        let bound: Vec<Type> = bound.iter().map(|b| self.store.resolve(b)).collect();
        let regions: Option<Vec<Type>> = (norm.entries.iter())
            .filter(|(label, _)| *label != Elem::Live)
            .map(|(_, element)| state_region(element).map(|r| self.store.resolve(r)))
            .collect();
        let local = regions.is_some_and(|r| r.iter().all(|r| bound.contains(r)));
        if !local || !norm.tails.iter().all(|t| self.open_row(t)) {
            return false;
        }
        norm.tails
            .iter()
            .all(|tail| self.unify(tail, &Type::empty_row()).is_ok())
    }

    /// Whether `row` is a row still being inferred, or ends in one.
    pub(super) fn open_row(&self, row: &Type) -> bool {
        (self.store.normalize(row).tails.iter())
            .any(|t| matches!(self.store.resolve(t), Type::Meta(_)))
    }
}

impl Checker<'_> {
    /// `passes r` of the foreign function `name` declared by `decl`, which
    /// has no Flick body: trusted, as `foreign pure` is, once `r` names a row
    /// variable of its signature `scheme`. An interface without bodies needs it too.
    pub(super) fn foreign_passes(
        &mut self,
        name: &str,
        decl: &Node,
        group: Option<&Node>,
        scheme: &Type,
    ) {
        let binders = row_binders(scheme);
        let mut rows = Vec::new();
        let items = group
            .into_iter()
            .chain(iter::once(decl))
            .flat_map(|owner| owner.nodes().filter(|n| n.kind == K::ForeignMeta))
            .flat_map(Node::nodes);
        for item in items {
            let word = item.child_tokens().find(|t| t.kind == K::Ident);
            if word.is_none_or(|w| w.text(self.text) != "passes") {
                continue;
            }
            let row = item
                .nodes()
                .next()
                .map(|n| self.text_of(n).trim().to_owned());
            match row {
                Some(row) if binders.contains(&row) => rows.push(row),
                _ => self.report_meta_for_entry(
                    codes::F001,
                    self.span(item),
                    self.span(decl),
                    "`passes` names a row variable of the signature".to_owned(),
                ),
            }
        }
        if !rows.is_empty() {
            // An alternate symbol forwards only rows still open after
            // specializing. The metadata belongs to the original signature.
            for (attr, _, _) in foreign_specializations(decl, self.text) {
                let Some(helper) = self.typing.specializations.get(&attr.range()) else {
                    continue;
                };
                let entity = self.env.entity(Namespace::Value, helper);
                if let Some(scheme) = self.env.value(&entity) {
                    let binders = row_binders(scheme);
                    let forwarded: Vec<_> = rows
                        .iter()
                        .filter(|r| binders.contains(r))
                        .cloned()
                        .collect();
                    if !forwarded.is_empty() {
                        self.typing.passes.push((helper.clone(), forwarded));
                    }
                }
            }
            self.typing.passes.push((name.to_owned(), rows));
        }
    }
}

fn row_binders(scheme: &Type) -> Vec<String> {
    match scheme {
        Type::Forall { vars, .. } => (vars.iter())
            .filter(|b| b.kind == Kind::ServiceRow)
            .map(|b| b.name.clone())
            .collect(),
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => row_binders(ty),
        _ => Vec::new(),
    }
}

/// Whether each runtime arrow of the function `ty` needs one of `rows` alone.
fn arrows_pass(ty: &Type, rows: &[String]) -> bool {
    match ty {
        Type::Forall { body, .. } => arrows_pass(body, rows),
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => arrows_pass(ty, rows),
        Type::Fun {
            effects, result, ..
        } => {
            let stage = effects
                .as_ref()
                .is_none_or(|e| row_variable(&e.services).is_some_and(|r| rows.contains(r)));
            stage && arrows_pass(result, rows)
        }
        _ => true,
    }
}

/// The row variable `r` of `{r}` or of `{Live C | r}`: what is live is no service.
fn row_variable(services: &Type) -> Option<&String> {
    match services {
        Type::Var(r) => Some(r),
        Type::Row(row) if row.entries.iter().all(|(label, _)| *label == Elem::Live) => {
            row.tail.as_deref().and_then(row_variable)
        }
        _ => None,
    }
}
