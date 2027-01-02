//! Path-sensitive allocation and subobject provenance tracking across matches,
//! destructuring, loops, and control-flow joins (`#1678`).

mod bodies;
mod calls;
mod eval;
mod single;

pub use single::ModuleOwnership;

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_ir::{
    Expr, ExprKind, ItemKind, Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact,
    OwnershipSite, OwnershipSummary, Pat, Retention, StorageOwner, SubobjectPath,
};

use super::{
    ModuleOwnershipPlan, expr_key, foreign_retentions, is_primitive_scalar, record_update_parts,
    source_of, type_is_non_duplicable,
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

    /// The same value once something else may refer to its parts.
    pub(super) fn without_parts(self) -> Self {
        match self {
            Self::FreshExclusive { alloc_id, .. } => Self::FreshExclusive {
                alloc_id,
                fields: BTreeMap::new(),
            },
            other => other,
        }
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

    /// Forgets what the parts of the record `name` hold, or only its part
    /// `label`: something else may refer to them now.
    pub(super) fn forget_parts(&mut self, name: &str, label: Option<&str>) {
        if let Some(Provenance::FreshExclusive { fields, .. }) = self.bindings.get_mut(name) {
            match label {
                Some(label) => drop(fields.remove(label)),
                None => fields.clear(),
            }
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
    pub(super) module: &'a str,
    pub(super) item_name: &'a str,
    pub(super) imported: &'a dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    pub(super) foreigns: &'a BTreeMap<(&'a str, &'a str), Option<Retention>>,
    /// Of the values of its own module.
    pub(super) summaries: &'a BTreeMap<String, OwnershipSummary>,
    pub(super) next_alloc: u32,
    pub(super) plan: &'a mut ModuleOwnershipPlan,
}

/// The local record a chain of projections starts from, and its part there.
fn part_of(expr: &Expr) -> Option<(&str, &str)> {
    let ExprKind::Field(base, field) = &expr.kind else {
        return None;
    };
    part_of(base).or_else(|| Some((local_name(base)?, &field.label)))
}

/// The name of a bare local.
pub(super) fn local_name(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Local(name) | ExprKind::Var(name) => Some(name),
        _ => None,
    }
}

pub(crate) fn analyze_module_bodies(
    module: &Module,
    imported: &dyn Fn(&str, &str) -> Option<OwnershipSummary>,
    non_duplicable_params: &BTreeMap<String, Vec<bool>>,
    plan: &mut ModuleOwnershipPlan,
) {
    let foreigns = foreign_retentions(module);
    let summaries = mem::take(&mut plan.summaries);
    for item in &module.items {
        let ItemKind::Value { name, body, .. } = &item.kind else {
            continue;
        };
        let mask = non_duplicable_params.get(name.as_str());
        let mut analyzer = Analyzer {
            module: &module.name,
            item_name: name.as_str(),
            imported,
            foreigns: &foreigns,
            summaries: &summaries,
            next_alloc: 1,
            plan,
        };
        let mut env = Env::default();
        analyzer.analyze_item(body, mask, &mut env);
    }
    plan.summaries = summaries;
}

impl Analyzer<'_> {
    pub(super) fn fresh_alloc(&mut self) -> u32 {
        let id = self.next_alloc;
        self.next_alloc = self.next_alloc.saturating_add(1);
        id
    }

    pub(super) fn summary_for(&self, module: &str, name: &str) -> Option<OwnershipSummary> {
        if module == self.module {
            // a copy keeps no more of its arguments than its source
            self.summaries.get(source_of(name)).cloned()
        } else {
            (self.imported)(module, name)
        }
    }

    pub(super) fn analyze_item(
        &mut self,
        mut expr: &Expr,
        mask: Option<&Vec<bool>>,
        env: &mut Env,
    ) {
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

    /// Evaluates `expr` for its value, which its place keeps, returning its
    /// provenance while recording validated moves, exclusive updates, and
    /// read-only loans into `self.plan`. `live_after` names bindings that are
    /// definitely read AFTER `expr`: a local among them has a second reference
    /// from here on, so no later update may write into it.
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
            ExprKind::Local(name) | ExprKind::Var(name) => {
                if live_after.contains(name) {
                    env.mark_shared(name);
                }
                self.eval_read(expr, env, live_after, in_sync_borrow)
            }
            ExprKind::Field(base, field) => {
                let part =
                    self.eval_field(expr, base, &field.label, env, live_after, in_sync_borrow);
                if !is_primitive_scalar(expr.ty.as_deref())
                    && let Some((name, label)) = part_of(expr)
                {
                    env.forget_parts(name, Some(label));
                }
                part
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
                self.eval_read(cond, env, &cond_live, in_sync_borrow);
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
            ExprKind::Loop { .. }
            | ExprKind::ControlLoop { .. }
            | ExprKind::Each { .. }
            | ExprKind::Handle(_) => self.eval_repeated(expr, env, live_after, in_sync_borrow),
            ExprKind::Lambda { params, body } => {
                self.eval_lambda(params, body, env, live_after, in_sync_borrow)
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

    /// Evaluates `expr` for a look at it that keeps no reference: a bare
    /// local stays as exclusive as it was.
    pub(super) fn eval_read(
        &mut self,
        expr: &Expr,
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Provenance {
        if let ExprKind::Field(base, field) = &expr.kind {
            return self.eval_field(expr, base, &field.label, env, live_after, in_sync_borrow);
        }
        let Some(name) = local_name(expr) else {
            return self.eval_expr(expr, env, live_after, in_sync_borrow);
        };
        if matches!(expr.kind, ExprKind::Local(_))
            && env.non_duplicable.contains(name)
            && !live_after.contains(name)
        {
            self.plan.move_sites.insert(expr_key(expr), name.to_owned());
            self.plan.stats.non_duplicable_moves =
                self.plan.stats.non_duplicable_moves.saturating_add(1);
            self.plan.push_evidence(OwnershipEvidence {
                version: OWNERSHIP_EVIDENCE_VERSION,
                item: self.item_name.to_owned(),
                fact: OwnershipFact::NonDuplicableMove,
                site: OwnershipSite::MoveLocal {
                    binding: name.to_owned(),
                },
                required_capability: None,
            });
        }
        env.bindings
            .get(name)
            .cloned()
            .unwrap_or(Provenance::Unknown)
    }

    /// Evaluates the operands of one expression, each with whether its place
    /// keeps the value. A backend may read a pure operand after a later one
    /// ran, so each sees what any other names as read after it.
    pub(super) fn eval_operands(
        &mut self,
        operands: &[(&Expr, bool)],
        env: &mut Env,
        live_after: &BTreeSet<String>,
        in_sync_borrow: bool,
    ) -> Vec<Provenance> {
        let mut later = vec![live_after.clone()];
        for (operand, _) in operands.iter().skip(1).rev() {
            let mut names = later[later.len() - 1].clone();
            collect_free_vars(operand, &mut names);
            later.push(names);
        }
        let mut earlier = BTreeSet::new();
        let mut out = Vec::with_capacity(operands.len());
        for (i, (&(operand, keeps), mut live)) in
            operands.iter().zip(later.into_iter().rev()).enumerate()
        {
            live.extend(earlier.iter().cloned());
            if i + 1 < operands.len() {
                collect_free_vars(operand, &mut earlier);
            }
            out.push(if keeps {
                self.eval_expr(operand, env, &live, in_sync_borrow)
            } else {
                self.eval_read(operand, env, &live, in_sync_borrow)
            });
        }
        out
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
        let base_prov = self.eval_read(base, env, live_after, in_sync_borrow);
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
}
