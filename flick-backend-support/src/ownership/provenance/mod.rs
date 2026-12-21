//! Path-sensitive allocation and subobject provenance tracking across matches,
//! destructuring, loops, and control-flow joins (`#1678`).

mod calls;
mod eval;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact,
    OwnershipSite, OwnershipSummary, Pat, Retention, StorageOwner, SubobjectPath,
};

use super::{
    ModuleOwnershipPlan, expr_key, foreign_retentions, pat_binders, record_update_parts,
    type_is_non_duplicable,
};
use calls::collect_free_vars;

/// Proven exclusive record update eligible for in-place mutation or cell reuse.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExclusiveUpdatePlan {
    pub binding: String,
    pub fields: Vec<String>,
    pub path: SubobjectPath,
    pub fact: OwnershipFact,
}

/// Proven bounded read-only field loan (valid even when the parent is shared).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadLoanPlan {
    pub binding: String,
    pub path: SubobjectPath,
    pub parent_may_be_shared: bool,
}

/// Abstract provenance of a local binding or subobject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Provenance {
    /// Fresh allocation created in the current frame; `fields` tracks per-field
    /// subobject provenance when a record literal holds nested values.
    FreshExclusive {
        alloc_id: u32,
        fields: BTreeMap<String, Provenance>,
    },
    /// Function parameter known to carry an exclusive or non-duplicable handle.
    ExclusiveParam { non_duplicable: bool },
    /// Bounded read-only loan (safe even when `parent_may_be_shared`).
    ReadLoan {
        path: SubobjectPath,
        parent_may_be_shared: bool,
    },
    /// Shared, aliased, sliced, captured, or escaped value.
    Shared,
    /// Unknown provenance (conservative fallback).
    Unknown,
}

impl Provenance {
    pub(super) fn is_exclusive(&self) -> bool {
        matches!(
            self,
            Self::FreshExclusive { .. } | Self::ExclusiveParam { .. }
        )
    }

    pub(super) fn join(a: &Self, b: &Self) -> Self {
        match (a, b) {
            (Self::Shared, _) | (_, Self::Shared) => Self::Shared,
            (
                Self::FreshExclusive {
                    alloc_id,
                    fields: fa,
                },
                Self::FreshExclusive { fields: fb, .. },
            ) => {
                let mut joined = BTreeMap::new();
                for (k, va) in fa {
                    if let Some(vb) = fb.get(k) {
                        joined.insert(k.clone(), Self::join(va, vb));
                    }
                }
                Self::FreshExclusive {
                    alloc_id: *alloc_id,
                    fields: joined,
                }
            }
            (
                Self::ExclusiveParam { non_duplicable: a },
                Self::ExclusiveParam { non_duplicable: b },
            ) => Self::ExclusiveParam {
                non_duplicable: *a && *b,
            },
            (
                Self::ReadLoan {
                    path: pa,
                    parent_may_be_shared: sa,
                },
                Self::ReadLoan {
                    path: pb,
                    parent_may_be_shared: sb,
                },
            ) if pa == pb => Self::ReadLoan {
                path: pa.clone(),
                parent_may_be_shared: *sa || *sb,
            },
            _ => Self::Unknown,
        }
    }
}

#[derive(Default, Clone)]
pub(super) struct Env {
    pub(super) bindings: BTreeMap<String, Provenance>,
    /// Tracks aliases `alias -> root_binding` within a lexical scope.
    pub(super) alias_of: BTreeMap<String, String>,
    /// Bindings known to be non-duplicable (linear/affine handles).
    pub(super) non_duplicable: BTreeSet<String>,
    /// Bindings invalidated by an escape, slice, callback, or cleanup.
    pub(super) invalidated: BTreeSet<String>,
}

impl Env {
    pub(super) fn mark_shared(&mut self, name: &str) {
        self.bindings.insert(name.to_owned(), Provenance::Shared);
        self.invalidated.insert(name.to_owned());
        if let Some(root) = self.alias_of.get(name).cloned() {
            self.bindings.insert(root.clone(), Provenance::Shared);
            self.invalidated.insert(root);
        }
        let dependents: Vec<String> = self
            .alias_of
            .iter()
            .filter_map(|(k, v)| (v == name).then_some(k.clone()))
            .collect();
        for dep in dependents {
            self.bindings.insert(dep.clone(), Provenance::Shared);
            self.invalidated.insert(dep);
        }
    }

    pub(super) fn is_exclusive(&self, name: &str) -> bool {
        !self.invalidated.contains(name)
            && self
                .bindings
                .get(name)
                .is_some_and(Provenance::is_exclusive)
    }

    pub(super) fn join(&self, other: &Self) -> Self {
        let mut out = Self::default();
        for (k, v) in &self.bindings {
            let joined = match other.bindings.get(k) {
                Some(ov) => Provenance::join(v, ov),
                None => Provenance::Unknown,
            };
            out.bindings.insert(k.clone(), joined);
        }
        out.non_duplicable = self
            .non_duplicable
            .intersection(&other.non_duplicable)
            .cloned()
            .collect();
        out.invalidated = self
            .invalidated
            .union(&other.invalidated)
            .cloned()
            .collect();
        out
    }
}

pub(super) struct Analyzer<'a> {
    pub(super) module: &'a Module,
    pub(super) item_name: &'a str,
    pub(super) imported: &'a dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    pub(super) foreigns: BTreeMap<(&'a str, &'a str), Option<Retention>>,
    pub(super) next_alloc: u32,
    pub(super) plan: &'a mut ModuleOwnershipPlan,
}

pub(crate) fn analyze_module_bodies(
    module: &Module,
    imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    non_duplicable_params: &BTreeMap<String, Vec<bool>>,
    plan: &mut ModuleOwnershipPlan,
) {
    let foreigns = foreign_retentions(module);
    for item in &module.items {
        let ItemKind::Value { name, body, .. } = &item.kind else {
            continue;
        };
        let mask = non_duplicable_params.get(name.as_str());
        let mut analyzer = Analyzer {
            module,
            item_name: name.as_str(),
            imported,
            foreigns: foreigns.clone(),
            next_alloc: 1,
            plan,
        };
        let mut env = Env::default();
        analyzer.analyze_item(body, mask, &mut env);
    }
}

impl Analyzer<'_> {
    pub(super) fn fresh_alloc(&mut self) -> u32 {
        let id = self.next_alloc;
        self.next_alloc = self.next_alloc.saturating_add(1);
        id
    }

    pub(super) fn summary_for(&self, module: &str, name: &str) -> Option<OwnershipSummary> {
        if module == self.module.name {
            self.plan.summaries.get(name).cloned()
        } else {
            (self.imported)(module, name)
        }
    }

    fn analyze_item(&mut self, mut expr: &Expr, mask: Option<&Vec<bool>>, env: &mut Env) {
        let mut param_idx = 0usize;
        while let ExprKind::Abstract(_, inner) = &expr.kind {
            expr = inner;
        }
        while let ExprKind::Lambda { params, body } = &expr.kind {
            for p in params {
                let non_dup = mask
                    .and_then(|m| m.get(param_idx).copied())
                    .unwrap_or(false)
                    || type_is_non_duplicable(p.ty.as_deref());
                let is_shared =
                    p.ty.as_deref()
                        .and_then(flick_ir::StorageLayout::from_type)
                        .is_some_and(|l| l.owner == StorageOwner::Shared);
                if let Pat::Bind(name) = &p.pat {
                    if is_shared {
                        env.mark_shared(name);
                    } else if non_dup {
                        env.non_duplicable.insert(name.clone());
                        env.bindings.insert(
                            name.clone(),
                            Provenance::ExclusiveParam {
                                non_duplicable: true,
                            },
                        );
                    } else {
                        env.bindings.insert(name.clone(), Provenance::Shared);
                    }
                }
                param_idx += 1;
            }
            expr = body;
        }
        self.eval_expr(expr, env, &BTreeSet::new(), false);
    }

    /// Evaluates `expr`, returning its provenance while recording validated
    /// moves, exclusive updates, and read-only loans into `self.plan`.
    /// `live_after` names bindings that are definitely read AFTER `expr`.
    pub(super) fn eval_expr(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        match &expr.kind {
            ExprKind::Record(fields) => self.eval_record(fields, env, live_after, in_sync_borrow),
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                self.eval_seq(items, env, live_after, in_sync_borrow)
            }
            ExprKind::Local(name) => {
                if env.non_duplicable.contains(name) && !live_after.contains(name) {
                    self.plan.move_sites.insert(expr_key(expr), name.clone());
                    self.plan.stats.non_duplicable_moves =
                        self.plan.stats.non_duplicable_moves.saturating_add(1);
                    self.plan.push_evidence(OwnershipEvidence {
                        version: OWNERSHIP_EVIDENCE_VERSION,
                        item: self.item_name.to_owned(),
                        fact: OwnershipFact::NonDuplicableMove,
                        site: OwnershipSite::MoveLocal {
                            binding: name.clone(),
                        },
                        required_capability: None,
                    });
                }
                env.bindings
                    .get(name)
                    .cloned()
                    .unwrap_or(Provenance::Unknown)
            }
            ExprKind::Var(name) => env
                .bindings
                .get(name)
                .cloned()
                .unwrap_or(Provenance::Unknown),
            ExprKind::Field(base, field) => {
                self.eval_field(expr, base, &field.label, env, live_after, in_sync_borrow)
            }
            ExprKind::Update(..) | ExprKind::RecordOverlay(..)
                if record_update_parts(expr).is_some() =>
            {
                let (base, updates) = record_update_parts(expr).expect("matched update");
                self.eval_update(expr, base, updates, env, live_after, in_sync_borrow)
            }
            ExprKind::Block(stmts, tail) => {
                self.eval_block(stmts, tail, env, live_after, in_sync_borrow)
            }
            ExprKind::If(cond, then_e, else_e) => {
                let mut cond_live = live_after.clone();
                collect_free_vars(then_e, &mut cond_live);
                collect_free_vars(else_e, &mut cond_live);
                self.eval_expr(cond, env, &cond_live, in_sync_borrow);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                let pt = self.eval_expr(then_e, &mut then_env, live_after, in_sync_borrow);
                let pe = self.eval_expr(else_e, &mut else_env, live_after, in_sync_borrow);
                *env = then_env.join(&else_env);
                Provenance::join(&pt, &pe)
            }
            ExprKind::Match(scrut, arms) => {
                self.eval_match(scrut, arms, env, live_after, in_sync_borrow)
            }
            ExprKind::Loop { condition, body } => {
                self.eval_loop(Some(condition), body, env, live_after, in_sync_borrow)
            }
            ExprKind::ControlLoop {
                condition, body, ..
            } => self.eval_loop(condition.as_deref(), body, env, live_after, in_sync_borrow),
            ExprKind::Lambda { params, body } => {
                self.eval_lambda(params, body, env, in_sync_borrow)
            }
            ExprKind::Task(inner) | ExprKind::Generate { body: inner, .. } => {
                self.eval_capture_body(inner, env)
            }
            ExprKind::Storage(storage) => {
                self.eval_storage(storage, env, live_after, in_sync_borrow)
            }
            ExprKind::App { .. } => self.eval_app(expr, env, live_after, in_sync_borrow),
            _ => {
                self.eval_plain_children(expr, env, live_after, in_sync_borrow);
                Provenance::Unknown
            }
        }
    }

    fn eval_plain_children(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) {
        let mut stack = Vec::new();
        let mut children = Vec::new();
        expr.each_child(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
        while let Some(cur) = stack.pop() {
            if matches!(
                cur.kind,
                ExprKind::Record(_)
                    | ExprKind::Tuple(_)
                    | ExprKind::List(_)
                    | ExprKind::Local(_)
                    | ExprKind::Var(_)
                    | ExprKind::Field(..)
                    | ExprKind::Block(..)
                    | ExprKind::If(..)
                    | ExprKind::Match(..)
                    | ExprKind::Loop { .. }
                    | ExprKind::ControlLoop { .. }
                    | ExprKind::Lambda { .. }
                    | ExprKind::Task(_)
                    | ExprKind::Generate { .. }
                    | ExprKind::Storage(_)
                    | ExprKind::App { .. }
            ) || (matches!(cur.kind, ExprKind::Update(..) | ExprKind::RecordOverlay(..))
                && record_update_parts(cur).is_some())
            {
                self.eval_expr(cur, env, live_after, in_sync_borrow);
            } else {
                cur.each_child(&mut |c| children.push(c));
                stack.extend(children.drain(..).rev());
            }
        }
    }

    fn eval_field(
        &mut self,
        expr: &Expr,
        base: &Expr,
        label: &str,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let base_prov = self.eval_expr(base, env, live_after, in_sync_borrow);
        let (ExprKind::Local(name) | ExprKind::Var(name)) = &base.kind else {
            return Provenance::Unknown;
        };
        let parent_shared = !env.is_exclusive(name);
        let path = SubobjectPath::field(label.to_owned());
        self.plan.read_loans.insert(
            expr_key(expr),
            ReadLoanPlan {
                binding: name.clone(),
                path: path.clone(),
                parent_may_be_shared: parent_shared,
            },
        );
        self.plan.stats.read_loans = self.plan.stats.read_loans.saturating_add(1);
        if in_sync_borrow {
            self.plan.push_evidence(OwnershipEvidence {
                version: OWNERSHIP_EVIDENCE_VERSION,
                item: self.item_name.to_owned(),
                fact: OwnershipFact::ReadOnlyLoan {
                    path: path.clone(),
                    parent_may_be_shared: parent_shared,
                },
                site: OwnershipSite::MoveLocal {
                    binding: name.clone(),
                },
                required_capability: None,
            });
        }
        if let Provenance::FreshExclusive { fields, .. } = &base_prov
            && let Some(sub) = fields.get(label)
            && !live_after.contains(name)
        {
            return sub.clone();
        }
        Provenance::ReadLoan {
            path,
            parent_may_be_shared: parent_shared,
        }
    }

    fn eval_loop(
        &mut self,
        condition: Option<&Expr>,
        body: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        let mut loop_live = live_after.clone();
        if let Some(c) = condition {
            collect_free_vars(c, &mut loop_live);
        }
        collect_free_vars(body, &mut loop_live);
        if let Some(c) = condition {
            self.eval_expr(c, env, &loop_live, in_sync_borrow);
        }
        let mut body_env = env.clone();
        self.eval_expr(body, &mut body_env, &loop_live, in_sync_borrow);
        *env = env.join(&body_env);
        Provenance::Unknown
    }

    fn eval_lambda(
        &mut self,
        params: &[flick_ir::Param],
        body: &Expr,
        env: &mut Env,
        in_sync_borrow: bool,
    ) -> Provenance {
        if !in_sync_borrow {
            let mut captured = BTreeSet::new();
            collect_free_vars(body, &mut captured);
            for p in params {
                for b in pat_binders(&p.pat) {
                    captured.remove(b);
                }
            }
            for cap in captured {
                if env.bindings.contains_key(&cap) {
                    if env.is_exclusive(&cap) {
                        self.plan.stats.declined_captured =
                            self.plan.stats.declined_captured.saturating_add(1);
                    }
                    env.mark_shared(&cap);
                }
            }
        }
        let mut inner_env = env.clone();
        for p in params {
            for b in pat_binders(&p.pat) {
                inner_env.bindings.insert(b.to_owned(), Provenance::Shared);
            }
        }
        self.eval_expr(body, &mut inner_env, &BTreeSet::new(), false);
        Provenance::Unknown
    }

    fn eval_capture_body(&mut self, inner: &Expr, env: &mut Env) -> Provenance {
        let mut captured = BTreeSet::new();
        collect_free_vars(inner, &mut captured);
        for cap in captured {
            if env.bindings.contains_key(&cap) {
                if env.is_exclusive(&cap) {
                    self.plan.stats.declined_captured =
                        self.plan.stats.declined_captured.saturating_add(1);
                }
                env.mark_shared(&cap);
            }
        }
        let mut inner_env = env.clone();
        self.eval_expr(inner, &mut inner_env, &BTreeSet::new(), false);
        Provenance::Unknown
    }
}
