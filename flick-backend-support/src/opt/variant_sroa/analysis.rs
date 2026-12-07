//! Branch constructor summarization, escape analysis, and pattern matching
//! for variant scalar replacement.

use super::{BranchSummary, CtorInfo};
use crate::ir::{Arm, Expr, ExprKind, Pat, Stmt};
use crate::opt::walk::{applied, size};
use flick_ir::{Rep, Span, Stage, TypeRef};

/// Maximum arm body size copied when a fallback arm must be duplicated into
/// multiple constructor branches (e.g. refutable subpattern + wildcard).
const MAX_COPY_ARM_SIZE: usize = 16;

/// Collects the constructors produced at every branch end of `value`.
pub(super) fn summarize_branches(
    value: &Expr,
    block_ctors: &[(String, Expr)],
) -> Option<BranchSummary> {
    let mut ty_key: Option<(String, String)> = None;
    let mut ctors: Vec<CtorInfo> = Vec::new();
    let mut known: Vec<(String, Expr)> = block_ctors.to_vec();
    let mut is_branching = false;

    collect_branch_ends(
        value,
        &mut known,
        &mut ty_key,
        &mut ctors,
        &mut is_branching,
    )?;

    let (ty_module, ty_name) = ty_key?;
    Some(BranchSummary {
        ty_module,
        ty_name,
        ctors,
        is_branching,
    })
}

fn collect_branch_ends(
    e: &Expr,
    known: &mut Vec<(String, Expr)>,
    ty_key: &mut Option<(String, String)>,
    ctors: &mut Vec<CtorInfo>,
    is_branching: &mut bool,
) -> Option<()> {
    match &e.kind {
        ExprKind::Block(_, tail) => collect_branch_ends(tail, known, ty_key, ctors, is_branching),
        ExprKind::If(_, then, els) => {
            *is_branching = true;
            collect_branch_ends(then, known, ty_key, ctors, is_branching)?;
            collect_branch_ends(els, known, ty_key, ctors, is_branching)
        }
        ExprKind::Match(scrut, arms) => {
            *is_branching = true;
            if arms.is_empty() {
                return None;
            }
            for arm in arms {
                let mark = known.len();
                if let Some(binding) = known_arm_binding(scrut, arm) {
                    known.push(binding);
                }
                let ok = collect_branch_ends(&arm.body, known, ty_key, ctors, is_branching);
                known.truncate(mark);
                ok?;
            }
            Some(())
        }
        _ => {
            let resolved = resolve_con_expr(e, known)?;
            let (con, args) = applied(&resolved)?;
            if con.dicts != 0 || con.rep != Rep::Tagged || args.len() != con.arity {
                return None;
            }
            match ty_key {
                Some((m, t)) => {
                    if m != &con.module || t != &con.ty {
                        return None;
                    }
                }
                None => *ty_key = Some((con.module.clone(), con.ty.clone())),
            }
            let ci = if let Some(idx) = ctors.iter().position(|c| c.con.name == con.name) {
                idx
            } else {
                let field_tys: Vec<Option<TypeRef>> = (0..con.arity)
                    .map(|j| con.fields.get(j).cloned().or_else(|| args[j].ty.clone()))
                    .collect();
                ctors.push(CtorInfo {
                    con: con.clone(),
                    field_tys,
                    zero_samples: vec![None; con.arity],
                });
                ctors.len() - 1
            };
            let entry = &mut ctors[ci];
            for (j, arg) in args.iter().enumerate() {
                if entry.field_tys[j].is_none() {
                    entry.field_tys[j] = con.fields.get(j).cloned().or_else(|| arg.ty.clone());
                }
                if entry.zero_samples[j].is_none() && is_zero_cost_closed_atom(arg) {
                    entry.zero_samples[j] = Some((*arg).clone());
                }
            }
            Some(())
        }
    }
}

pub(super) fn known_arm_binding(scrut: &Expr, arm: &Arm) -> Option<(String, Expr)> {
    let ExprKind::Local(name) = &scrut.kind else {
        return None;
    };
    let data = described_pat(&arm.pat, &arm.binder_types, scrut.ty.as_ref(), scrut.span)?;
    Some((name.clone(), data))
}

fn described_pat(
    pat: &Pat,
    binder_types: &[(String, TypeRef)],
    ty: Option<&TypeRef>,
    span: Span,
) -> Option<Expr> {
    match pat {
        Pat::Bind(name) => {
            let local_ty = binder_types
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.clone())
                .or_else(|| ty.cloned());
            Some(Expr::with_ty(ExprKind::Local(name.clone()), span, local_ty))
        }
        Pat::Con(c, parts) if c.dicts == 0 && c.rep == Rep::Tagged && parts.len() == c.arity => {
            let mut data = Expr::new(ExprKind::Con(c.clone()), span);
            for (idx, part) in parts.iter().enumerate() {
                let field_ty = c.fields.get(idx);
                let arg = described_pat(part, binder_types, field_ty, span)?;
                data = Expr::new(
                    ExprKind::App {
                        func: Box::new(data),
                        arg: Box::new(arg),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    span,
                );
            }
            data.ty = ty.cloned();
            Some(data)
        }
        _ => None,
    }
}

pub(super) fn resolve_con_expr(e: &Expr, known: &[(String, Expr)]) -> Option<Expr> {
    if applied(e).is_some() {
        return Some(e.clone());
    }
    let ExprKind::Local(name) = &e.kind else {
        return None;
    };
    known
        .iter()
        .rev()
        .find(|(n, _)| n == name)
        .map(|(_, expr)| expr.clone())
}

fn is_zero_cost_closed_atom(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) => true,
        ExprKind::Con(c) => c.arity == 0 && c.dicts == 0,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Escape and field-read analysis
// ---------------------------------------------------------------------------

pub(super) struct UseAnalysis<'a> {
    name: &'a str,
    ty_module: &'a str,
    ty_name: &'a str,
    ctors: &'a [CtorInfo],
    read_fields: Vec<Vec<bool>>,
    match_count: usize,
    ok: bool,
}

impl<'a> UseAnalysis<'a> {
    pub(super) fn new(name: &'a str, summary: &'a BranchSummary) -> Self {
        Self {
            name,
            ty_module: &summary.ty_module,
            ty_name: &summary.ty_name,
            ctors: &summary.ctors,
            read_fields: summary
                .ctors
                .iter()
                .map(|c| vec![false; c.con.arity])
                .collect(),
            match_count: 0,
            ok: true,
        }
    }

    pub(super) fn is_ok(&self) -> bool {
        self.ok
    }

    pub(super) fn into_read_fields(self) -> Option<Vec<Vec<bool>>> {
        (self.ok && self.match_count > 0).then_some(self.read_fields)
    }

    pub(super) fn visit_stmt(&mut self, stmt: &Stmt) {
        if !self.ok {
            return;
        }
        match stmt {
            Stmt::Fun { value, .. } => {
                if value.uses(self.name) > 0 {
                    self.ok = false;
                }
            }
            Stmt::Assign(lhs, value) => {
                if lhs == self.name {
                    self.ok = false;
                    return;
                }
                self.visit_expr(value);
            }
            Stmt::Let { pat, value, .. } => {
                self.visit_expr(value);
                if pat_binds(pat, self.name) {
                    self.ok = false;
                }
            }
            Stmt::Var { name, value, .. } => {
                if name == self.name {
                    self.ok = false;
                    return;
                }
                self.visit_expr(value);
            }
            Stmt::Expr(value) => self.visit_expr(value),
        }
    }

    pub(super) fn visit_expr(&mut self, e: &Expr) {
        if !self.ok {
            return;
        }
        match &e.kind {
            ExprKind::Local(l) | ExprKind::Var(l) | ExprKind::Within(l, _) if l == self.name => {
                self.ok = false;
            }
            // Do not allow `Stmt::Var` reads inside deferred/closure boundaries.
            ExprKind::Lambda { .. }
            | ExprKind::Task(_)
            | ExprKind::Abstract(..)
            | ExprKind::Lift(..)
            | ExprKind::Method { .. } => {
                if e.uses(self.name) > 0 {
                    self.ok = false;
                }
            }
            ExprKind::Generate {
                strict: false,
                limit,
                body,
                ..
            } => {
                if let Some(lim) = limit {
                    self.visit_expr(lim);
                }
                if body.uses(self.name) > 0 {
                    self.ok = false;
                }
            }
            ExprKind::Handle(h) => {
                if h.effects.iter().any(|eff| {
                    eff.operations
                        .iter()
                        .any(|op| op.function.uses(self.name) > 0)
                }) || h.ret.as_ref().is_some_and(|r| r.uses(self.name) > 0)
                {
                    self.ok = false;
                    return;
                }
                self.visit_expr(&h.body);
                for arm in &h.errors {
                    if pat_binds(&arm.pat, self.name) {
                        self.ok = false;
                        return;
                    }
                    if let Some(g) = &arm.guard {
                        self.visit_expr(g);
                    }
                    self.visit_expr(&arm.body);
                }
            }
            ExprKind::Dicts(inner, _) => {
                if e.uses(self.name) > inner.uses(self.name) {
                    self.ok = false;
                    return;
                }
                self.visit_expr(inner);
            }
            ExprKind::Match(scrut, arms) if matches!(&scrut.kind, ExprKind::Local(l) if l == self.name) =>
            {
                self.match_count += 1;
                self.check_match_arms(arms);
            }
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    self.visit_stmt(s);
                }
                self.visit_expr(tail);
            }
            _ => {
                e.each_child(&mut |c| self.visit_expr(c));
            }
        }
    }

    fn check_match_arms(&mut self, arms: &[Arm]) {
        // Validate patterns and check coverage + arm duplication budget.
        for arm in arms {
            if pat_binds(&arm.pat, self.name) || !check_top_pat(&arm.pat) {
                self.ok = false;
                return;
            }
            if let Some(g) = &arm.guard {
                self.visit_expr(g);
            }
            self.visit_expr(&arm.body);
            if !self.ok {
                return;
            }
        }
        let per_ctor = collect_ctor_arms(arms, self.ty_module, self.ty_name, self.ctors);
        // Every reachable constructor must match at least one arm.
        if per_ctor.iter().any(Vec::is_empty) {
            self.ok = false;
            return;
        }
        // Track which constructors can be coalesced into one shared wildcard arm.
        let shared_default_arm = find_shared_default_arm(&per_ctor, arms);
        let mut arm_copies = vec![0usize; arms.len()];
        for (ci, matched) in per_ctor.iter().enumerate() {
            if shared_default_arm
                .as_ref()
                .is_some_and(|(_, group)| group.contains(&ci))
            {
                continue;
            }
            for entry in matched {
                arm_copies[entry.arm_idx] += 1;
            }
        }
        if let Some((arm_idx, _)) = shared_default_arm {
            arm_copies[arm_idx] += 1;
        }
        for (arm_idx, &copies) in arm_copies.iter().enumerate() {
            if copies > 1 && size(&arms[arm_idx].body) > MAX_COPY_ARM_SIZE {
                self.ok = false;
                return;
            }
        }
        // Record read fields from every reachable constructor arm.
        for (ci, matched) in per_ctor.iter().enumerate() {
            for entry in matched {
                if let MatchedPat::Con(subpats) = &entry.pat {
                    for (fi, sub) in subpats.iter().enumerate() {
                        if !matches!(sub, Pat::Wild) {
                            self.read_fields[ci][fi] = true;
                        }
                    }
                } else if let MatchedPat::ConOr(alts) = &entry.pat {
                    for subpats in alts {
                        for (fi, sub) in subpats.iter().enumerate() {
                            if !matches!(sub, Pat::Wild) {
                                self.read_fields[ci][fi] = true;
                            }
                        }
                    }
                }
            }
        }
    }
}

fn check_top_pat(pat: &Pat) -> bool {
    match pat {
        Pat::Wild => true,
        Pat::Con(c, subpats) => c.dicts == 0 && c.arity == subpats.len(),
        Pat::Or(alts) => !alts.is_empty() && alts.iter().all(check_top_pat),
        _ => false,
    }
}

fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&name)
}

#[derive(Clone)]
pub(super) enum MatchedPat {
    Wild,
    Con(Vec<Pat>),
    ConOr(Vec<Vec<Pat>>),
}

impl MatchedPat {
    pub(super) fn is_irrefutable(&self) -> bool {
        match self {
            MatchedPat::Wild => true,
            MatchedPat::Con(subs) => subs.iter().all(Pat::irrefutable),
            MatchedPat::ConOr(alts) => alts.iter().any(|subs| subs.iter().all(Pat::irrefutable)),
        }
    }
}

pub(super) struct MatchedArm {
    pub(super) arm_idx: usize,
    pub(super) pat: MatchedPat,
}

fn match_pat_for_ctor(
    pat: &Pat,
    ty_module: &str,
    ty_name: &str,
    ctor_name: &str,
) -> Option<MatchedPat> {
    match pat {
        Pat::Wild => Some(MatchedPat::Wild),
        Pat::Con(c, subs) => {
            if c.module == ty_module && c.ty == ty_name && c.name == ctor_name {
                Some(MatchedPat::Con(subs.clone()))
            } else {
                None
            }
        }
        Pat::Or(alts) => {
            let mut con_alts: Vec<Vec<Pat>> = Vec::new();
            for alt in alts {
                match match_pat_for_ctor(alt, ty_module, ty_name, ctor_name) {
                    Some(MatchedPat::Wild) => return Some(MatchedPat::Wild),
                    Some(MatchedPat::Con(subs)) => con_alts.push(subs),
                    Some(MatchedPat::ConOr(more)) => con_alts.extend(more),
                    None => {}
                }
            }
            match con_alts.len() {
                0 => None,
                1 => Some(MatchedPat::Con(con_alts.pop().expect("len checked as 1"))),
                _ => Some(MatchedPat::ConOr(con_alts)),
            }
        }
        _ => None,
    }
}

pub(super) fn collect_ctor_arms(
    arms: &[Arm],
    ty_module: &str,
    ty_name: &str,
    ctors: &[CtorInfo],
) -> Vec<Vec<MatchedArm>> {
    let mut result = Vec::with_capacity(ctors.len());
    for ctor in ctors {
        let mut matched = Vec::new();
        for (arm_idx, arm) in arms.iter().enumerate() {
            if let Some(pat) = match_pat_for_ctor(&arm.pat, ty_module, ty_name, &ctor.con.name) {
                let stops = arm.guard.is_none() && pat.is_irrefutable();
                matched.push(MatchedArm { arm_idx, pat });
                if stops {
                    break;
                }
            }
        }
        result.push(matched);
    }
    result
}

/// Finds a single unguarded wildcard arm that is the sole arm for 2+ constructors,
/// so the outer tag `match` can share one trailing `Pat::Wild` arm without copying it.
pub(super) fn find_shared_default_arm(
    per_ctor: &[Vec<MatchedArm>],
    arms: &[Arm],
) -> Option<(usize, Vec<usize>)> {
    let mut best: Option<(usize, Vec<usize>)> = None;
    for (arm_idx, arm) in arms.iter().enumerate() {
        if arm.guard.is_some() {
            continue;
        }
        let group: Vec<usize> = per_ctor
            .iter()
            .enumerate()
            .filter_map(|(ci, list)| {
                (list.len() == 1
                    && list[0].arm_idx == arm_idx
                    && matches!(list[0].pat, MatchedPat::Wild))
                .then_some(ci)
            })
            .collect();
        if group.len() >= 2 && best.as_ref().is_none_or(|(_, g)| group.len() > g.len()) {
            best = Some((arm_idx, group));
        }
    }
    best
}
