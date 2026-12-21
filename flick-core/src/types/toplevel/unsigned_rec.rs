//! Stage-aware inference for unsigned recursive functions: local `let rec`,
//! top-level `let rec`, and top-level `rec { … }` groups (including groups
//! mixing signed and unsigned members).
//!
//! An unsigned recursive function cannot simply be seeded with a bare type
//! variable because applying an unknown meta assumes a pure arrow
//! (`calls::apply_meta`), which fails to record `typing.runtime`/`typing.sync`
//! and rejects effectful or `{mut s}` recursive bodies. Instead we seed each
//! unsigned member with an explicit arrow stage (`Pure < LocalSync <
//! LocalRaises < Runtime`) and re-check on rollback only when a body's
//! inferred stage promotes above its seed. Pure recursion converges in one
//! pass with zero rollback.

use std::collections::HashSet;
use std::mem;

use super::State;
use crate::iface::Namespace;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::clause_arity;
use crate::types::bindings::{LetParts, UnsignedBody, UnsignedMark, let_parts};
use crate::types::kinds::Kind;
use crate::types::patterns::is_pattern;
use crate::types::ty::{Effects, ParamName, Type};
use crate::types::typing::Range;
use crate::types::{Checker, ItemCx, sugar_lints};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RecStage {
    Pure,
    LocalSync,
    LocalRaises,
    Runtime,
}

impl RecStage {
    fn rank(self) -> u8 {
        match self {
            RecStage::Pure => 0,
            RecStage::LocalSync => 1,
            RecStage::LocalRaises => 2,
            RecStage::Runtime => 3,
        }
    }
}

impl<'a> Checker<'a> {
    /// Checks an unsigned local `let rec` binding, converging its outer arrow
    /// stage (`Pure` / `{mut s}` / `{mut s; E}` / runtime) before generalizing.
    pub(in crate::types) fn local_unsigned_rec(
        &mut self,
        decl: &Node,
        parts: &LetParts,
        name: &str,
        at: u32,
    ) -> Type {
        self.pre_check_top_deps(decl, &[]);
        let arity = function_arity(parts);
        let ranges = [decl.range()];
        let mark = self.unsigned_mark();
        let mut stage = RecStage::Pure;
        loop {
            let store_cp = self.store.checkpoint();
            let kinds_cp = self.kinds.checkpoint();
            let trial = self.mark_rec_trial(true);
            self.store.level += 1;
            let seed = self.rec_seed(arity, stage);
            self.store.level -= 1;
            self.push_local(name, at, seed.clone());
            let checked = self.check_unsigned_body(decl, parts, name);
            let next = self.actual_rec_stage(&checked.ty, arity, stage);
            if next.rank() > stage.rank() {
                self.cx.locals.pop();
                self.store.rollback(store_cp);
                self.kinds.rollback(kinds_cp);
                self.rollback_rec_trial(trial, &ranges);
                self.cx.local_params.remove(&at);
                stage = next;
                continue;
            }
            if arity > 0 {
                let actual = self.whnf_captured(&checked.ty).0;
                self.expect(&actual, &seed, self.span(decl));
            }
            self.store.commit(store_cp);
            self.kinds.commit(kinds_cp);
            self.cx.locals.pop();
            return self.finish_unsigned(decl, parts, name, checked, mark);
        }
    }

    /// Checks a top-level `rec` group (single `let rec` or `rec { … }`) that
    /// contains at least one unsigned `let` binding.
    pub(super) fn check_unsigned_rec_group(&mut self, members: &[usize]) {
        for &j in members {
            let decl = self.top.items[j].decl;
            self.pre_check_top_deps(decl, members);
        }
        let mut unsigned_members: Vec<(usize, String, usize)> = Vec::new();
        for &j in members {
            let item = &self.top.items[j];
            if item.decl.kind == K::LetDecl && item.scheme.is_none() {
                let parts = let_parts(item.decl, self.text);
                let arity = function_arity(&parts);
                if let Some(name) = parts.name {
                    unsigned_members.push((j, name, arity));
                }
            }
        }
        let mut stages = vec![RecStage::Pure; unsigned_members.len()];
        let ranges: Vec<Range> = members
            .iter()
            .map(|&j| self.top.items[j].decl.range())
            .collect();
        let mark = self.unsigned_mark();

        loop {
            let store_cp = self.store.checkpoint();
            let kinds_cp = self.kinds.checkpoint();
            let trial = self.mark_rec_trial(false);
            let row_steps = mem::take(&mut self.row_steps);

            for &j in members {
                let monomorphic = matches!(self.top.items[j].scheme, Some((_, false)));
                if self.top.items[j].group.is_some() && monomorphic {
                    let name = self.top.items[j].names.first().cloned().unwrap_or_default();
                    self.top.items[j].rec = Some(self.new_rec(&name));
                }
            }
            self.store.level = 1;
            let mut seeds = Vec::with_capacity(unsigned_members.len());
            for (k, &(_, ref name, arity)) in unsigned_members.iter().enumerate() {
                let seed = self.rec_seed(arity, stages[k]);
                let entity = self.env.entity(Namespace::Value, name);
                self.env.set_value(entity, seed.clone());
                seeds.push(seed);
            }
            self.store.level = 0;

            let checked_unsigned = self.check_rec_group_pass(members, unsigned_members.len());

            let mut changed = false;
            for (k, &(_, _, arity)) in unsigned_members.iter().enumerate() {
                let next = self.actual_rec_stage(&checked_unsigned[k].2.ty, arity, stages[k]);
                if next.rank() > stages[k].rank() {
                    stages[k] = next;
                    changed = true;
                }
            }
            if changed {
                self.store.rollback(store_cp);
                self.kinds.rollback(kinds_cp);
                self.rollback_rec_trial(trial, &ranges);
                self.cx = ItemCx::default();
                self.row_steps = row_steps;
                for &j in members {
                    self.top.items[j].rec = None;
                }
                continue;
            }

            for (k, &(j, _, arity)) in unsigned_members.iter().enumerate() {
                if arity > 0 {
                    let decl = self.top.items[j].decl;
                    let actual = self.whnf_captured(&checked_unsigned[k].2.ty).0;
                    self.expect(&actual, &seeds[k], self.span(decl));
                }
            }
            self.store.commit(store_cp);
            self.kinds.commit(kinds_cp);
            self.settle_operators();
            self.finish_unsigned_rec_group(checked_unsigned, mark);
            return;
        }
    }

    fn check_rec_group_pass(
        &mut self,
        members: &[usize],
        unsigned_count: usize,
    ) -> Vec<(usize, String, UnsignedBody<'a>)> {
        let mut checked_unsigned = Vec::with_capacity(unsigned_count);
        for &j in members {
            self.top.current = Some(j);
            let decl = self.top.items[j].decl;
            if decl.kind != K::LetDecl {
                continue;
            }
            let scheme = self.top.items[j].scheme.clone();
            let rec = self.top.items[j].rec;
            if let Some((scheme, _)) = scheme {
                let parts = let_parts(decl, self.text);
                if let Some(name) = parts.name.clone() {
                    let outer = self.begin_row_steps(&scheme);
                    let runtime = self.check_signed(decl, &parts, &scheme, rec, None);
                    self.end_row_steps(&name, outer);
                    self.polymorphic_signature(&name, &scheme, runtime, decl, &parts);
                    if let Some(binder) = parts.pattern {
                        self.note_type(self.span(binder), &scheme);
                    }
                }
            } else {
                let parts = let_parts(decl, self.text);
                let Some(name) = parts.name.clone() else {
                    self.check_definition(j);
                    continue;
                };
                let checked = self.check_unsigned_body(decl, &parts, &name);
                checked_unsigned.push((j, name, checked));
            }
        }
        checked_unsigned
    }

    fn finish_unsigned_rec_group(
        &mut self,
        checked_unsigned: Vec<(usize, String, UnsignedBody<'_>)>,
        mark: UnsignedMark,
    ) {
        let mut mono_flags = Vec::with_capacity(checked_unsigned.len());
        for &(j, ref name, ref checked) in &checked_unsigned {
            let decl = self.top.items[j].decl;
            let parts = let_parts(decl, self.text);
            let mono_for_sig = self.check_unsigned_signature(decl, &parts, name, checked);
            let must_stay_mono = checked.runtime
                || mono_for_sig
                || !self.store.equalities.is_empty()
                || !self.store.row_equalities.is_empty();
            if must_stay_mono {
                self.store.lower(&checked.ty);
            }
            mono_flags.push(must_stay_mono);
        }

        let poly_indices: Vec<usize> = mono_flags
            .iter()
            .enumerate()
            .filter_map(|(k, &mono)| (!mono).then_some(k))
            .collect();
        let poly_tys: Vec<Type> = poly_indices
            .iter()
            .map(|&k| checked_unsigned[k].2.ty.clone())
            .collect();
        let generalized = if poly_tys.is_empty() {
            Vec::new()
        } else {
            self.generalize_rec_group(&poly_tys, mark)
        };
        let mut final_tys: Vec<Type> = checked_unsigned
            .iter()
            .map(|(_, _, c)| c.ty.clone())
            .collect();
        for (idx, ty) in poly_indices.into_iter().zip(generalized) {
            final_tys[idx] = ty;
        }

        for ((j, name, checked), ty) in checked_unsigned.into_iter().zip(final_tys) {
            let decl = self.top.items[j].decl;
            let parts = let_parts(decl, self.text);
            if let (None, Some(body)) = (parts.header, parts.body)
                && !checked.runtime
            {
                self.polymorphic_cell(Some(&name), &ty, self.span(body));
            }
            if let Some(binder) = parts.pattern {
                self.note_type(self.span(binder), &ty);
            }
            let entity = self.env.entity(Namespace::Value, &name);
            self.env.set_value(entity, ty);
        }
    }

    /// Generalizes all non-monomorphic members of a `rec` group together so
    /// metas shared across mutually recursive definitions become properly
    /// quantified on every member that mentions them.
    fn generalize_rec_group(&mut self, tys: &[Type], mark: UnsignedMark) -> Vec<Type> {
        if let [single] = tys {
            let prev = mem::replace(&mut self.cx.ownership.in_body, true);
            let out = self.generalize_since(single, mark.operands, mark.wanted, mark.check_mark);
            self.cx.ownership.in_body = prev;
            return vec![out];
        }
        let tuple = Type::Tuple(tys.to_vec());
        let prev = mem::replace(&mut self.cx.ownership.in_body, true);
        let poly = self.generalize_since(&tuple, mark.operands, mark.wanted, mark.check_mark);
        self.cx.ownership.in_body = prev;
        let (vars, constraints, parts) = match poly {
            Type::Forall {
                vars,
                constraints,
                body,
            } => match *body {
                Type::Tuple(parts) => (vars, constraints, parts),
                other => return vec![other; tys.len()],
            },
            Type::Tuple(parts) => return parts,
            other => return vec![other; tys.len()],
        };
        parts
            .into_iter()
            .map(|part| {
                let mut used = HashSet::new();
                collect_type_vars(&part, &mut used);
                let mut member_constraints = Vec::new();
                loop {
                    let before = used.len();
                    let before_c = member_constraints.len();
                    for c in &constraints {
                        if member_constraints.contains(c) {
                            continue;
                        }
                        let mut cvars = HashSet::new();
                        collect_type_vars(c, &mut cvars);
                        if cvars.iter().any(|v| used.contains(v)) {
                            used.extend(cvars);
                            member_constraints.push(c.clone());
                        }
                    }
                    if used.len() == before && member_constraints.len() == before_c {
                        break;
                    }
                }
                let member_vars: Vec<_> = vars
                    .iter()
                    .filter(|b| used.contains(&b.name))
                    .cloned()
                    .collect();
                if member_vars.is_empty() && member_constraints.is_empty() {
                    part
                } else {
                    Type::Forall {
                        vars: member_vars,
                        constraints: member_constraints,
                        body: Box::new(part),
                    }
                }
            })
            .collect()
    }

    /// Pre-checks any `State::Waiting` top-level items referenced inside
    /// `node` (excluding `skip`) before starting a speculative stage trial so
    /// no unrelated top-level item is checked inside a rollback transaction.
    fn pre_check_top_deps(&mut self, node: &Node, skip: &[usize]) {
        let mut stack = vec![node];
        while let Some(cur) = stack.pop() {
            if cur.kind == K::NameExpr {
                let mut tokens = cur.child_tokens().filter(|t| t.kind != K::Dot);
                if let (Some(tok), None) = (tokens.next(), tokens.next())
                    && let Some(&idx) = self.top.by_name.get(tok.text(self.text))
                    && !skip.contains(&idx)
                    && self.top.items[idx].state == State::Waiting
                {
                    self.check_item(idx);
                }
            }
            for child in cur.nodes() {
                stack.push(child);
            }
        }
    }

    fn rec_seed(&mut self, arity: usize, stage: RecStage) -> Type {
        if arity == 0 {
            return self.fresh();
        }
        let mut ty = self.fresh();
        for i in (0..arity).rev() {
            let param = self.fresh();
            let effects = if i + 1 == arity {
                match stage {
                    RecStage::Pure => None,
                    RecStage::LocalSync => {
                        let region = self.store.fresh_of(&Kind::Region);
                        Some(Box::new(Effects::local(region)))
                    }
                    RecStage::LocalRaises => {
                        let region = self.store.fresh_of(&Kind::Region);
                        let local = Effects::local(region);
                        let errors = self.store.fresh_error_row();
                        Some(Box::new(Effects::new(local.services, errors)))
                    }
                    RecStage::Runtime => {
                        let services = self.store.fresh_of(&Kind::ServiceRow);
                        let errors = self.store.fresh_error_row();
                        Some(Box::new(Effects {
                            sync: false,
                            ..Effects::new(services, errors)
                        }))
                    }
                }
            } else {
                None
            };
            ty = Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(param),
                effects,
                stage: super::super::ty::ArrowStage::Pure,
                result: Box::new(ty),
            };
        }
        ty
    }

    fn actual_rec_stage(&self, ty: &Type, arity: usize, fallback: RecStage) -> RecStage {
        if arity == 0 {
            return fallback;
        }
        let mut cur = ty.clone();
        for i in 0..arity {
            let bare = self.whnf_captured(&cur).0;
            let Type::Fun {
                effects, result, ..
            } = bare
            else {
                return fallback;
            };
            if i + 1 == arity {
                return match effects.as_deref() {
                    None => RecStage::Pure,
                    Some(e) if e.local_arrow().is_some() && e.sync => RecStage::LocalSync,
                    Some(e) if e.local_arrow().is_some() => RecStage::LocalRaises,
                    Some(_) => RecStage::Runtime,
                };
            }
            cur = *result;
        }
        fallback
    }
}

fn function_arity(parts: &LetParts) -> usize {
    let mut count = parts.params.len();
    let mut body = parts.body;
    while let Some(block) = body {
        let mut stmts = block.nodes();
        let (Some(stmt), None) = (stmts.next(), stmts.next()) else {
            break;
        };
        let expr = sugar_lints::unparen(stmt);
        match expr.kind {
            K::FunExpr => {
                count += expr.nodes().filter(|n| is_pattern(n.kind)).count();
                body = expr.nodes().find(|n| n.kind == K::Block);
            }
            K::ClauseFunExpr => {
                count += clause_arity(expr);
                break;
            }
            _ => break,
        }
    }
    count
}

fn collect_type_vars(ty: &Type, out: &mut HashSet<String>) {
    ty.visit(&mut |t| {
        if let Type::Var(name) = t {
            out.insert(name.clone());
        }
    });
}
