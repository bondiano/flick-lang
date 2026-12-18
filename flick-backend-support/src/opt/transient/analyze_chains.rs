//! Block-level transient session analysis (`let mut`, `let` chains, nested
//! pipelines), collection-kind inference, and update claiming.

use std::collections::HashSet;

use crate::ir::{Expr, ExprKind, Lit, Pat, Stmt};
use crate::tail::{Calls, Target, self_call};

use super::analyze::Analyzer;
use super::ops::match_update_call;
use super::safety::check_mut_stmt;
use super::safety_escape::{check_no_mention, check_no_mention_stmt, stmt_shadows};
use super::{CollectionKind, DeclineReason, LetChainPlan, LetMutSessionPlan, expr_key};

impl Analyzer<'_> {
    pub(super) fn walk_block_remainder(
        &mut self,
        stmts: &[Stmt],
        res: &Expr,
        claimed_stmts: &HashSet<usize>,
    ) {
        for (idx, stmt) in stmts.iter().enumerate() {
            if claimed_stmts.contains(&idx) {
                if let Stmt::Let { value, .. } = stmt
                    && let Some(upd) = match_update_call(value, self.builtins, self.module_name)
                {
                    for arg in upd.args {
                        self.walk_expr(arg);
                    }
                    let is_continuation =
                        self.plan.let_chains.values().any(|c| {
                            c.step_stmts.contains(&idx) && c.step_stmts.first() != Some(&idx)
                        });
                    if !is_continuation {
                        self.walk_expr(upd.target);
                    }
                }
                continue;
            }
            match stmt {
                Stmt::Let { value, .. }
                | Stmt::Var { value, .. }
                | Stmt::Assign(_, value)
                | Stmt::Expr(value)
                | Stmt::Fun { value, .. } => self.walk_expr(value),
            }
        }
        self.walk_expr(res);
    }

    pub(super) fn try_let_mut_session(
        &mut self,
        block_key: usize,
        stmts: &[Stmt],
        _res: &Expr,
        var_idx: usize,
        var_name: &str,
    ) {
        let Some(coll) = self.infer_let_mut_collection(&stmts[var_idx + 1..], var_name) else {
            return;
        };
        if !self.caps.supports(coll) {
            self.plan
                .stats
                .record_decline(DeclineReason::DisabledByTarget);
            return;
        }
        let mut updates = 0u32;
        let mut in_loop = false;
        let mut end_stmt_idx = None;
        for (offset, stmt) in stmts[var_idx + 1..].iter().enumerate() {
            let j = var_idx + 1 + offset;
            if check_no_mention_stmt(stmt, var_name, true).is_ok() {
                continue;
            }
            match check_mut_stmt(stmt, var_name, coll, self.builtins, self.module_name) {
                Ok((u, l)) => {
                    updates += u;
                    in_loop |= l;
                }
                Err(reason) => {
                    // Once we have already proven a loop or >=2 linear updates with
                    // zero escape before `stmts[j]`, close the session right before
                    // `stmts[j]` so `var_name` materializes as a normal persistent value.
                    if in_loop || updates >= 2 {
                        end_stmt_idx = Some(j);
                        break;
                    }
                    self.plan.stats.record_decline(reason);
                    return;
                }
            }
        }
        if !in_loop && updates < 2 {
            if updates > 0 {
                self.plan.stats.record_decline(DeclineReason::TooShort);
            }
            return;
        }
        let stop = end_stmt_idx.unwrap_or(stmts.len());
        for stmt in &stmts[var_idx + 1..stop] {
            if let Stmt::Assign(lhs, rhs) = stmt
                && lhs == var_name
            {
                self.claim_linear_updates(rhs);
            } else if let Stmt::Expr(e) = stmt {
                self.claim_updates_in_mut_expr(e, var_name);
            }
        }
        self.plan.let_muts.insert(
            (block_key, var_name.to_owned()),
            LetMutSessionPlan {
                collection: coll,
                var_idx,
                end_stmt_idx,
            },
        );
        self.plan.stats.let_mut_sessions += 1;
    }

    pub(super) fn try_let_chain(
        &mut self,
        _block_key: usize,
        stmts: &[Stmt],
        res: &Expr,
        start: usize,
    ) -> Option<LetChainPlan> {
        let Stmt::Let {
            pat: Pat::Bind(first_name),
            value: first_val,
            ..
        } = &stmts[start]
        else {
            return None;
        };
        let first_upd = match_update_call(first_val, self.builtins, self.module_name)?;
        let coll = first_upd.collection;
        if !self.caps.supports(coll) {
            self.plan
                .stats
                .record_decline(DeclineReason::DisabledByTarget);
            return None;
        }
        let mut step_stmts = vec![start];
        let mut cur_name = first_name.as_str();
        let mut end_stmt = start;
        let mut j = start + 1;
        while j < stmts.len() {
            if check_no_mention_stmt(&stmts[j], cur_name, false).is_ok() {
                j += 1;
                continue;
            }
            let Stmt::Let {
                pat: Pat::Bind(next_name),
                value: next_val,
                ..
            } = &stmts[j]
            else {
                if let Err(reason) = check_no_mention_stmt(&stmts[j], cur_name, false) {
                    if step_stmts.len() == 1
                        && !self.res_or_later_updates(cur_name, &stmts[j..], res, coll)
                    {
                        return None;
                    }
                    self.plan.stats.record_decline(reason);
                }
                return None;
            };
            let Some(next_upd) = match_update_call(next_val, self.builtins, self.module_name)
            else {
                if let Err(reason) = check_no_mention(next_val, cur_name, false)
                    && self.res_or_later_updates(cur_name, &stmts[j + 1..], res, coll)
                {
                    self.plan.stats.record_decline(reason);
                }
                return None;
            };
            if next_upd.collection != coll
                || !matches!(&next_upd.target.kind, ExprKind::Local(n) if n == cur_name)
                || next_upd
                    .args
                    .iter()
                    .any(|a| check_no_mention(a, cur_name, false).is_err())
            {
                self.plan.stats.record_decline(DeclineReason::MultiUse);
                return None;
            }
            if let Err(reason) = check_dead_after(cur_name, &stmts[j + 1..], res) {
                self.plan.stats.record_decline(reason);
                return None;
            }
            step_stmts.push(j);
            end_stmt = j;
            cur_name = next_name.as_str();
            j += 1;
        }
        let mut result_is_step = false;
        if let Some(res_upd) = match_update_call(res, self.builtins, self.module_name)
            && res_upd.collection == coll
            && matches!(&res_upd.target.kind, ExprKind::Local(n) if n == cur_name)
            && res_upd
                .args
                .iter()
                .all(|a| check_no_mention(a, cur_name, false).is_ok())
        {
            result_is_step = true;
        }
        let total_steps = step_stmts.len() + usize::from(result_is_step);
        if total_steps < 2 {
            return None;
        }
        Some(LetChainPlan {
            collection: coll,
            start_stmt: start,
            end_stmt,
            step_stmts,
            result_is_step,
        })
    }

    pub(super) fn try_nested_pipeline(&mut self, e: &Expr) -> bool {
        let Some(outer) = match_update_call(e, self.builtins, self.module_name) else {
            return false;
        };
        let coll = outer.collection;
        let mut depth = 1usize;
        let mut cur = outer.target;
        let mut chain_nodes = vec![expr_key(e)];
        while let Some(inner) = match_update_call(cur, self.builtins, self.module_name) {
            if inner.collection != coll {
                self.plan
                    .stats
                    .record_decline(DeclineReason::MixedCollection);
                break;
            }
            chain_nodes.push(expr_key(cur));
            depth += 1;
            cur = inner.target;
        }
        if depth < 2 {
            return false;
        }
        if !self.caps.supports(coll) {
            self.plan
                .stats
                .record_decline(DeclineReason::DisabledByTarget);
            return false;
        }
        self.plan.nested_pipelines.insert(expr_key(e), coll);
        self.plan.stats.pipeline_sessions += 1;
        for k in chain_nodes {
            self.claimed_exprs.insert(k);
        }
        let mut walk_cur = e;
        for _ in 0..depth {
            if let Some(u) = match_update_call(walk_cur, self.builtins, self.module_name) {
                for arg in u.args {
                    self.walk_expr(arg);
                }
                walk_cur = u.target;
            }
        }
        self.walk_expr(walk_cur);
        true
    }

    fn res_or_later_updates(
        &self,
        name: &str,
        rest: &[Stmt],
        res: &Expr,
        coll: CollectionKind,
    ) -> bool {
        let hits_update = |expr: &Expr| {
            match_update_call(expr, self.builtins, self.module_name).is_some_and(|u| {
                u.collection == coll && matches!(&u.target.kind, ExprKind::Local(n) if n == name)
            })
        };
        if hits_update(res) {
            return true;
        }
        rest.iter().any(|s| match s {
            Stmt::Let { value, .. } | Stmt::Expr(value) | Stmt::Assign(_, value) => {
                hits_update(value)
            }
            _ => false,
        })
    }

    pub(super) fn infer_collection_from_expr(
        &self,
        e: &Expr,
        name: &str,
        is_var: bool,
    ) -> Option<CollectionKind> {
        if let Some(u) = match_update_call(e, self.builtins, self.module_name)
            && check_no_mention(u.target, name, is_var).is_err()
        {
            return Some(u.collection);
        }
        match &e.kind {
            ExprKind::If(_, t, f) => self
                .infer_collection_from_expr(t, name, is_var)
                .or_else(|| self.infer_collection_from_expr(f, name, is_var)),
            ExprKind::Match(_, arms) => arms
                .iter()
                .find_map(|a| self.infer_collection_from_expr(&a.body, name, is_var)),
            ExprKind::Block(stmts, res) => {
                let mut cur = name;
                let mut cur_var = is_var;
                for s in stmts {
                    if let Stmt::Let {
                        pat: Pat::Bind(a),
                        value,
                        ..
                    } = s
                    {
                        if let Some(c) = self.infer_collection_from_expr(value, cur, cur_var) {
                            return Some(c);
                        }
                        if is_direct_alias(value, cur, cur_var) {
                            cur = a.as_str();
                            cur_var = false;
                        }
                    }
                }
                self.infer_collection_from_expr(res, cur, cur_var)
            }
            _ => None,
        }
    }

    pub(super) fn infer_tail_param_collection(
        &self,
        e: &Expr,
        members: &[(Target, usize)],
        idx: usize,
        param: &str,
    ) -> Option<CollectionKind> {
        if let Some((_, args)) = self_call(e, members, Calls::Direct) {
            return self.infer_collection_from_expr(args[idx], param, false);
        }
        match &e.kind {
            ExprKind::If(_, t, f) => self
                .infer_tail_param_collection(t, members, idx, param)
                .or_else(|| self.infer_tail_param_collection(f, members, idx, param)),
            ExprKind::Match(_, arms) => arms
                .iter()
                .find_map(|a| self.infer_tail_param_collection(&a.body, members, idx, param)),
            ExprKind::Block(stmts, res) => {
                let mut cur = param;
                for s in stmts {
                    if let Stmt::Let {
                        pat: Pat::Bind(a),
                        value,
                        ..
                    } = s
                    {
                        if let Some(c) = self.infer_collection_from_expr(value, cur, false) {
                            return Some(c);
                        }
                        if is_direct_alias(value, cur, false) {
                            cur = a.as_str();
                        }
                    }
                }
                self.infer_tail_param_collection(res, members, idx, cur)
            }
            _ => None,
        }
    }

    fn infer_let_mut_collection(&self, stmts: &[Stmt], var: &str) -> Option<CollectionKind> {
        stmts
            .iter()
            .find_map(|s| self.infer_mut_stmt_collection(s, var))
    }

    fn infer_mut_stmt_collection(&self, stmt: &Stmt, var: &str) -> Option<CollectionKind> {
        match stmt {
            Stmt::Assign(lhs, rhs) if lhs == var => self.infer_collection_from_expr(rhs, var, true),
            Stmt::Expr(e)
            | Stmt::Let {
                pat: Pat::Wild | Pat::Lit(Lit::Unit),
                value: e,
                ..
            } => self.infer_mut_expr_collection(e, var),
            _ => None,
        }
    }

    fn infer_mut_expr_collection(&self, e: &Expr, var: &str) -> Option<CollectionKind> {
        match &e.kind {
            ExprKind::Loop { body, .. }
            | ExprKind::ControlLoop { body, .. }
            | ExprKind::Generate {
                body, strict: true, ..
            }
            | ExprKind::Each { body, .. }
            | ExprKind::Ignore(body) => self.infer_mut_expr_collection(body, var),
            ExprKind::If(_, t, f) => self
                .infer_mut_expr_collection(t, var)
                .or_else(|| self.infer_mut_expr_collection(f, var)),
            ExprKind::Match(_, arms) => arms
                .iter()
                .find_map(|a| self.infer_mut_expr_collection(&a.body, var)),
            ExprKind::Block(stmts, res) => {
                let mut alias: Option<&str> = None;
                for s in stmts {
                    if let Some(a) = alias
                        && let Stmt::Assign(lhs, rhs) = s
                        && lhs == var
                    {
                        return self.infer_collection_from_expr(rhs, a, false);
                    }
                    if let Stmt::Let {
                        pat: Pat::Bind(a),
                        value,
                        ..
                    } = s
                    {
                        if let Some(c) = self.infer_collection_from_expr(value, var, true) {
                            return Some(c);
                        }
                        if is_direct_alias(value, var, true) {
                            alias = Some(a.as_str());
                            continue;
                        }
                    }
                    if let Some(c) = self.infer_mut_stmt_collection(s, var) {
                        return Some(c);
                    }
                }
                self.infer_mut_expr_collection(res, var)
            }
            _ => None,
        }
    }

    pub(super) fn claim_linear_updates(&mut self, e: &Expr) {
        if let Some(u) = match_update_call(e, self.builtins, self.module_name) {
            self.claimed_exprs.insert(expr_key(e));
            for arg in u.args {
                self.walk_expr(arg);
            }
            self.claim_linear_updates(u.target);
            return;
        }
        match &e.kind {
            ExprKind::If(c, t, f) => {
                self.walk_expr(c);
                self.claim_linear_updates(t);
                self.claim_linear_updates(f);
            }
            ExprKind::Match(s, arms) => {
                self.walk_expr(s);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g);
                    }
                    self.claim_linear_updates(&arm.body);
                }
            }
            ExprKind::Block(stmts, res) => {
                for stmt in stmts {
                    if let Stmt::Let { value, .. } = stmt {
                        self.claim_linear_updates(value);
                    }
                }
                self.claim_linear_updates(res);
            }
            _ => {}
        }
    }

    fn claim_updates_in_mut_expr(&mut self, e: &Expr, var: &str) {
        match &e.kind {
            ExprKind::Loop { body, .. }
            | ExprKind::ControlLoop { body, .. }
            | ExprKind::Generate {
                body, strict: true, ..
            }
            | ExprKind::Each { body, .. }
            | ExprKind::Ignore(body) => self.claim_updates_in_mut_expr(body, var),
            ExprKind::If(_, t, f) => {
                self.claim_updates_in_mut_expr(t, var);
                self.claim_updates_in_mut_expr(f, var);
            }
            ExprKind::Match(_, arms) => {
                for a in arms {
                    self.claim_updates_in_mut_expr(&a.body, var);
                }
            }
            ExprKind::Block(stmts, res) => {
                for s in stmts {
                    if let Stmt::Assign(lhs, rhs) = s
                        && lhs == var
                    {
                        self.claim_linear_updates(rhs);
                    } else if let Stmt::Expr(inner) = s {
                        self.claim_updates_in_mut_expr(inner, var);
                    }
                }
                self.claim_updates_in_mut_expr(res, var);
            }
            _ => {}
        }
    }

    pub(super) fn claim_tail_updates(&mut self, e: &Expr, members: &[(Target, usize)], idx: usize) {
        if let Some((_, args)) = self_call(e, members, Calls::Direct) {
            self.claim_linear_updates(args[idx]);
            return;
        }
        match &e.kind {
            ExprKind::If(_, t, f) => {
                self.claim_tail_updates(t, members, idx);
                self.claim_tail_updates(f, members, idx);
            }
            ExprKind::Match(_, arms) => {
                for a in arms {
                    self.claim_tail_updates(&a.body, members, idx);
                }
            }
            ExprKind::Block(_, res) => self.claim_tail_updates(res, members, idx),
            _ => {}
        }
    }
}

fn is_direct_alias(e: &Expr, name: &str, is_var: bool) -> bool {
    match &e.kind {
        ExprKind::Local(n) => !is_var && n == name,
        ExprKind::Var(n) => is_var && n == name,
        _ => false,
    }
}

fn check_dead_after(name: &str, rest: &[Stmt], res: &Expr) -> Result<(), DeclineReason> {
    for stmt in rest {
        check_no_mention_stmt(stmt, name, false)?;
        if stmt_shadows(stmt, name, false) {
            return Ok(());
        }
    }
    check_no_mention(res, name, false)
}
