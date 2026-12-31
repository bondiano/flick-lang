//! Effects: every expression is checked at a *stage*, the part of
//! the program that runs when one runtime arrow (or one `Eff`) is applied.
//! A runtime call adds its service and error rows to the stage it runs at;
//! a pure stage takes none, not even `->{}` (an empty row is not purity).
//! The rows a stage may need are an upper bound: a constraint `actual ⊆
//! declared` per call, solved per declaration (see [`solve`]).
//!
//! A pure function is accepted where a runtime one is expected: the IR lifts
//! it. The opposite never holds.

pub(in crate::types) mod sealed;
mod solve;
mod stage_place;
mod subsume;
mod widen;
mod widen_settle;
mod widened_live;

use super::local_storage::{Permissions, without_state};
use super::ty::{Effects, Type, Written};
use super::{Checker, Kind};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use widened_live::WaitingLive;

pub use solve::SubRow;
pub(super) use widen_settle::clear_written;

/// The stage being checked.
#[derive(Debug, Clone)]
pub struct Stage {
    /// Why runtime calls are not allowed here; `None` where they are.
    pub pure: Option<String>,
    /// Upper bounds of the rows its runtime calls need.
    pub services: Type,
    pub errors: Type,
    /// Index into [`Checker::sites`]: what the bounds come from.
    pub site: usize,
    /// Separate site for error-row bounds (e.g. `result { … }`), when
    /// errors are checked against a different bound than services.
    pub error_site: Option<usize>,
    /// True directly inside a `result { … }` block.
    pub in_result: bool,
    /// A runtime call ran at this stage.
    pub runtime: bool,
    /// A non-call runtime operation ran at this stage (cannot be eliminated by
    /// `@pure_impl` dispatch).
    pub direct_runtime: bool,
    /// Call ranges performed at this stage that may dispatch to a `@pure_impl`.
    pub runtime_call_ranges: Vec<super::typing::Range>,
    /// Why runtime calls are not allowed in this Sync stage, if they are not.
    pub only_sync: Option<&'static str>,
    /// The result type of the function whose body this is, which `o?`
    /// returns `None` of; `None` where the code runs in a JS function of
    /// its own (`task`, `scope`, a lazy `for` …).
    pub returns: Option<Type>,
    /// Runtime calls so far, to tell whether an argument ran one.
    pub calls: usize,
    /// How many `scope`s were open when the stage began: those opened
    /// after it provide `Scope` to its calls.
    pub scopes: usize,
    /// How many `provide`s were open when the stage began.
    pub provides: usize,
    /// In an arm of a `tail` operation, which runs on the caller's stack:
    /// the rows whose effects it may still suspend through.
    pub tail_arm: Option<Vec<Type>>,
    /// Local regions supplied to operations in this stage. A deferred computation
    /// starts with its own stage and cannot inherit an enclosing block's permission.
    pub storage: Permissions,
}

/// Where the upper bound of a stage comes from, for diagnostics.
#[derive(Debug, Clone)]
pub enum Site {
    /// The signature of the named function, and where its row is written.
    Signature(String, Written),
    /// The type a value or a `task` is checked against, and where the row
    /// of its arrow is written.
    Expected(Type, Written),
    /// The rows inferred for a function without an expected type.
    Inferred,
    /// The cleanup block of a `defer { … }` or `errdefer { … }` statement,
    /// which must leave no unhandled typed errors.
    DeferCleanup { is_errdefer: bool, span: Span },
    /// Module initialization (site 0).
    ModuleInit,
    /// A pure function, named when it is one: a `mut` block in it handles
    /// every error its local code fails with.
    Pure {
        name: Option<String>,
        reason: String,
        in_mut: bool,
        arrow: Option<Span>,
    },
}

impl Stage {
    pub fn pure(reason: impl Into<String>) -> Stage {
        Stage {
            pure: Some(reason.into()),
            services: Type::empty_row(),
            errors: Type::empty_row(),
            site: 0,
            error_site: None,
            in_result: false,
            runtime: false,
            direct_runtime: false,
            runtime_call_ranges: Vec::new(),
            only_sync: None,
            returns: None,
            calls: 0,
            scopes: 0,
            provides: 0,
            tail_arm: None,
            storage: Permissions::default(),
        }
    }
}

impl Default for Stage {
    fn default() -> Stage {
        Stage::pure("module initialization is pure: runtime calls start at the entry point")
    }
}

impl Checker<'_> {
    /// A stage that may need at most `services` and `errors`.
    pub fn bounded_stage(&mut self, services: Type, errors: Type, site: Site) -> Stage {
        self.sites.push(site);
        Stage {
            pure: None,
            services,
            errors,
            site: self.sites.len() - 1,
            error_site: None,
            in_result: false,
            runtime: false,
            direct_runtime: false,
            runtime_call_ranges: Vec::new(),
            only_sync: None,
            returns: None,
            calls: 0,
            scopes: self.cx.regions.open.len(),
            provides: self.cx.regions.provides.len(),
            tail_arm: None,
            storage: Permissions::default(),
        }
    }

    /// The stage of a pure function's body. A `mut` block in it may fail
    /// with what its own `try` handles, which the site names otherwise.
    /// If the signature wrote explicit empty braces (`->{}` or `->{none}`),
    /// record `Site::Signature` with its brace location so missing-effect
    /// fixes edit the braces directly and preserve `FLICK-E002`.
    fn pure_stage(&mut self, name: Option<String>, node: &Node) -> Stage {
        let mut arrow_span = None;
        if let Some(ref fn_name) = name
            && let Some(sig) = self.signature_for_let(node)
            && let Some(arrow_node) = self.binding_stage_arrow(sig, node)
        {
            if let Some(annot) = arrow_node.nodes().find(|n| n.kind == K::EffectAnnot) {
                let written = self.empty_annot_written(annot);
                let mut stage = Stage::pure(format!(
                    "`{fn_name}` is pure: its signature has `->`, not `->{{…}}`"
                ));
                self.sites.push(Site::Signature(fn_name.clone(), written));
                stage.site = self.sites.len() - 1;
                return stage;
            }
            arrow_span = arrow_node
                .child_tokens()
                .find(|t| t.kind == K::Arrow)
                .map(|t| self.token_span(t));
        }
        let reason = match &name {
            Some(name) => format!("`{name}` is pure: its signature has `->`, not `->{{…}}`"),
            None if matches!(node.kind, K::DoExpr | K::BindStmt | K::BindGroup) => {
                "the rest of a `do` block is the pure function of `flat_map`: bind the result of \
                 a runtime call with `let` before the `do`"
                    .to_owned()
            }
            None => {
                "this function must be pure: the expected type has `->`, not `->{…}`".to_owned()
            }
        };
        let mut stage = Stage::pure(reason.clone());
        self.sites.push(Site::Pure {
            name,
            reason,
            in_mut: false,
            arrow: arrow_span,
        });
        stage.site = self.sites.len() - 1;
        stage
    }

    /// The stage of a function's body whose last parameter has an arrow of
    /// `effects`: pure, or bounded by its rows.
    pub(super) fn body_stage(
        &mut self,
        effects: Option<&Effects>,
        node: &Node,
        expected: Option<&Type>,
    ) -> Stage {
        let name = (node.kind == K::LetDecl)
            .then(|| super::bindings::let_parts(node, self.text).name)
            .flatten();
        match effects {
            None => self.pure_stage(name, node),
            Some(effects) => {
                let at = self.span(node);
                let site = match (name, expected) {
                    (Some(name), _) => Site::Signature(name, self.row_place_at(effects, at)),
                    (None, Some(expected)) => {
                        Site::Expected(expected.clone(), self.row_place_at(effects, at))
                    }
                    (None, None) => Site::Inferred,
                };
                // with `mut s`, which a call may name once its row is known
                let mut services = effects.services.clone();
                if let Some(region) = effects.local_region() {
                    let atoms = self.live_atoms(region, &[]);
                    services = super::regions::add_live(&services, atoms);
                }
                let mut stage = self.bounded_stage(services, effects.errors.clone(), site);
                if effects.local_arrow().is_some() {
                    stage.pure = Some(
                        "this arrow permits only mutation in its declared region and its errors"
                            .to_owned(),
                    );
                }
                stage.storage.bound.extend(effects.local_region().cloned());
                stage
            }
        }
    }

    /// A stage whose rows are inferred: they grow with its calls.
    pub fn open_stage(&mut self) -> Stage {
        let (services, errors) = (
            self.store.fresh_of(&Kind::ServiceRow),
            self.store.fresh_error_row(),
        );
        self.bounded_stage(services, errors, Site::Inferred)
    }

    /// The rows an inferred stage ended up with, if it ran a runtime call.
    pub fn stage_effects(&self, stage: &Stage) -> Option<Box<Effects>> {
        if let Some(region) = &stage.storage.required {
            let local = Effects::local((**region).clone());
            if !self.may_fail(&stage.errors) {
                return Some(Box::new(local));
            }
            return Some(Box::new(Effects::new(local.services, stage.errors.clone())));
        }
        stage.runtime.then(|| {
            Box::new(Effects {
                sync: false,
                ..Effects::new(stage.services.clone(), stage.errors.clone())
            })
        })
    }

    /// Whether any performed `(services, errors)` pair in `performed` is
    /// non-empty after row settlement (`T3` value restriction: `Ref.make` and
    /// `lazy` carry `{Alloc}`, whereas pure polymorphic calls settle to `none`).
    pub(in crate::types) fn has_impure_effects(&mut self, performed: &[(Type, Type)]) -> bool {
        if performed.is_empty() {
            return false;
        }
        self.grow();
        performed.iter().any(|(services, errors)| {
            sealed::definitely_non_empty(&self.store, services)
                || sealed::definitely_non_empty(&self.store, errors)
        })
    }

    /// Records a runtime call needing `effects` at the current stage.
    pub fn perform(&mut self, services: &Type, errors: &Type, span: Span) {
        self.perform_inner(services, errors, None, None, span);
    }

    fn perform_inner(
        &mut self,
        services: &Type,
        errors: &Type,
        call_range: Option<super::typing::Range>,
        widened: Option<&Effects>,
        span: Span,
    ) {
        self.note_step(services);
        let services = &self.settle_performed(services, span);
        let services = &self.lexical_owner(services, span);
        let (services, waits) = match widened {
            Some(effects) => self.widened_use(effects, services),
            None => (services.clone(), None),
        };
        let services = &services;
        self.cx.regions.raised.push((errors.clone(), span));
        self.cx.performed.push((services.clone(), errors.clone()));
        self.cx.runtime = true;
        self.cx.stage.runtime = true;
        if let Some(at) = call_range
            && widened.is_some()
        {
            self.cx.stage.runtime_call_ranges.push(at);
        } else {
            self.cx.stage.direct_runtime = true;
        }
        self.cx.stage.calls += 1;
        self.ownership_record_effect(span);
        if self.cx.stage.storage.required.is_some() {
            if sealed::definitely_non_empty(&self.store, services) {
                self.error(
                    codes::E001,
                    span,
                    "a local-state arrow cannot also perform an external runtime call",
                );
                return;
            }
            if call_range.is_some() || widened.is_some() {
                self.cx
                    .stage
                    .storage
                    .pending_at_once
                    .push((call_range, widened.cloned()));
            } else {
                self.cx.stage.storage.at_once = true;
            }
            let site = self.cx.stage.site;
            let error_site = self.cx.stage.error_site.unwrap_or(site);
            let bound_errors = self.cx.stage.errors.clone();
            self.sub_row_waiting(services, &Type::empty_row(), site, span, waits);
            self.sub_row(errors, &bound_errors, error_site, span, true);
            return;
        }
        if self.cx.stage.pure.is_some() {
            if call_range.is_some() || widened.is_some() {
                self.cx
                    .stage
                    .storage
                    .pending_at_once
                    .push((call_range, widened.cloned()));
            } else {
                self.cx.stage.storage.at_once = true;
            }
        }
        if let Some(allowed) = &self.cx.stage.tail_arm {
            let call = (services.clone(), allowed.clone(), span);
            self.cx.regions.tail_calls.push(call);
        }
        let (bound_services, bound_errors) =
            (self.cx.stage.services.clone(), self.cx.stage.errors.clone());
        let site = self.cx.stage.site;
        let error_site = self.cx.stage.error_site.unwrap_or(site);
        self.sub_row_waiting(services, &bound_services, site, span, waits);
        self.sub_row(errors, &bound_errors, error_site, span, true);
    }

    /// A call of `effects` at `span`: performed and recorded for code
    /// generation, unless the stage allows Sync calls alone.
    pub fn call_effects(&mut self, effects: &Effects, span: Span) {
        if let Some(region) = effects.local_arrow() {
            self.require_local(region, span);
            self.local_errors(&effects.errors, span);
            self.record_call(effects, super::typing::range(span));
            return;
        }
        // `mut s` goes to the owner of its region, the rest to this stage
        if let Some(region) = effects.local_region() {
            self.require_local(region, span);
        }
        if !effects.sync && !self.runtime_allowed(span) {
            return;
        }
        // an open `mut` block, or the arrow that owns the region, keeps it live
        let mut services = self.store.normalize(&without_state(&effects.services));
        for region in self.cx.stage.storage.bound.clone() {
            self.discharge_live(&mut services, &region);
        }
        let widened = effects.widened_from_pure.is_some().then_some(effects);
        let call_range = super::typing::range(span);
        self.perform_inner(
            &services.into_type(),
            &effects.errors,
            Some(call_range),
            widened,
            span,
        );
        self.record_call(effects, call_range);
    }

    /// Whether `errors`, the row of a stage, takes an error, known or not
    /// yet: of a call, a raise, or what a construct inside the stage leaves.
    fn may_fail(&self, errors: &Type) -> bool {
        let row = self.store.normalize(errors);
        !row.entries.is_empty()
            || row.tails.iter().any(|tail| {
                (self.cx.subrows.iter().filter(|c| c.errors))
                    .any(|c| self.store.normalize(&c.declared).tails.contains(tail))
            })
    }

    /// The errors a local step may fail with join the stage's, which a
    /// `try` or the stage's own row must take. Failing runs on the runtime.
    pub(super) fn local_errors(&mut self, errors: &Type, span: Span) {
        let norm = self.store.normalize(errors);
        if norm.entries.is_empty() && norm.tails.is_empty() {
            return;
        }
        self.cx.stage.storage.at_once = true;
        let site = self.cx.stage.error_site.unwrap_or(self.cx.stage.site);
        let bound = self.cx.stage.errors.clone();
        self.sub_row(errors, &bound, site, span, true);
    }

    /// A raise in a local stage: it fails with its errors, which a `try` or
    /// the stage's row takes, and runs no other runtime step.
    pub(super) fn raise_locally(&mut self, effects: &Effects, span: Span) {
        self.local_errors(&effects.errors, span);
        self.record_call(effects, super::typing::range(span));
    }

    /// Records a call of local code for code generation.
    pub(super) fn record_local_call(&mut self, effects: &Effects, span: Span) {
        self.record_call(effects, super::typing::range(span));
    }

    /// Whether `head` names `from_result` of the Prelude or `Fail.fail` of
    /// the core: a raise, which fails with its errors and does nothing else.
    pub(super) fn raises(&self, head: &Node) -> bool {
        matches!(self.typing.names.get(&head.range()),
            Some(super::typing::Ref::Value { module, name })
                if super::lang::is(super::lang::Lang::FromResult, module, name)
                    || (module == "Fail" && name == "fail"))
    }

    /// Whether this stage runs local code alone: a local arrow's body, or a
    /// `mut` block where runtime calls are not allowed.
    pub(super) fn in_local_stage(&self) -> bool {
        self.cx.stage.pure.is_some() && !self.cx.stage.storage.bound.is_empty()
    }

    /// Whether a construct that runs on the Effect runtime (a runtime
    /// call, `await`, `scope`, `provide`) may run at `span`; reports it
    /// where the stage allows Sync calls alone.
    pub fn runtime_allowed(&mut self, span: Span) -> bool {
        let Some(reason) = self.cx.stage.only_sync else {
            return true;
        };
        self.cx.stage.runtime = true;
        if !self.diagnostics.iter().any(|d| d.span == Some(span)) {
            self.error(
                codes::E001,
                span,
                format!("this is a runtime call, but {reason}"),
            );
        }
        false
    }

    /// Records the application or pipe at `range` as a call of `effects`.
    fn record_call(&mut self, effects: &Effects, range: super::typing::Range) {
        if effects.widened_from_pure.is_some() {
            self.typing
                .pending_widened_calls
                .push((range, effects.clone()));
            return;
        }
        match effects.stage() {
            super::ty::Stage::Pure => {}
            super::ty::Stage::Sync => {
                self.typing.sync.insert(range);
            }
            super::ty::Stage::Runtime => {
                self.typing.runtime.insert(range);
            }
        }
    }

    /// Requires the row `actual` to be part of `declared`.
    pub fn sub_row(
        &mut self,
        actual: &Type,
        declared: &Type,
        site: usize,
        span: Span,
        errors: bool,
    ) {
        self.push_sub_row(actual, declared, site, span, errors, None);
    }

    /// `sub_row` of services that hold back the `Live` of a widened arrow.
    pub(super) fn sub_row_waiting(
        &mut self,
        actual: &Type,
        declared: &Type,
        site: usize,
        span: Span,
        waits: Option<WaitingLive>,
    ) {
        self.push_sub_row(actual, declared, site, span, false, waits);
    }

    fn push_sub_row(
        &mut self,
        actual: &Type,
        declared: &Type,
        site: usize,
        span: Span,
        errors: bool,
        waits: Option<WaitingLive>,
    ) {
        let norm = self.store.normalize(actual);
        if waits.is_none() && norm.entries.is_empty() && norm.tails.is_empty() {
            return;
        }
        self.cx.subrows.push(SubRow {
            actual: actual.clone(),
            declared: declared.clone(),
            site,
            span,
            errors,
            provides: None,
            givens: self.equalities_in_scope(),
            waits,
        });
    }

    /// The services `needed` by the body of a `scope` of `region` must be
    /// `outer`, the services around it, besides `Scope region`.
    pub fn scope_row(&mut self, needed: &Type, outer: &Type, region: &Type, span: Span) {
        let site = self.cx.stage.site;
        self.cx.subrows.push(SubRow {
            actual: needed.clone(),
            declared: outer.clone(),
            site,
            span,
            errors: false,
            provides: Some(region.clone()),
            givens: self.equalities_in_scope(),
            waits: None,
        });
    }

    pub(super) fn expected_site(&mut self, expected: &Type, written: Written) -> usize {
        self.sites.push(Site::Expected(expected.clone(), written));
        self.sites.len() - 1
    }
}

#[cfg(test)]
mod fix_tests;
#[cfg(test)]
mod ownership_fix_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod unified_tests;
