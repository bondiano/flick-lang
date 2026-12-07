//! Uncurrying and loop inlining of non-escaping local functions (`Stmt::Fun`)
//! in JS release mode.
//!
//! Local recursive helpers (`let rec read_fields cur nodes count acc = ...`)
//! are otherwise emitted as curried arrow chains, allocating one closure per
//! parameter on every invocation. When every use in scope is a full-arity,
//! left-to-right call and the binding is never shadowed, emit a multi-parameter
//! arrow and call it directly. When a pure self-tail-recursive local helper is
//! only entered by a single full call at the end of a block in tail position
//! and every internal self-call is also in tail position, inline its `for (;;)`
//! loop directly to avoid allocating the helper closure altogether.

use flick_pretty::docvec;

use crate::codegen::tail::{Callee, Calls, Target, binds, has_tail_call, self_call};
use crate::ir::{Arm, BinOp, Expr, ExprKind, Lit, Param, Pat, Stage, Stmt as IrStmt};

use super::doc::{MULTILINE, Stmt, block, stmt_flags};
use super::{Gen, Tail, function, names, view};

struct InlinableTailLoop<'a> {
    params: &'a [Param],
    body: &'a Expr,
    members: Vec<(Target, usize)>,
    init_args: Vec<&'a Expr>,
}

impl Gen<'_, '_> {
    /// Inlines a single-entry, pure, self-tail-recursive local `Stmt::Fun`
    /// directly as a `for (;;)` loop when emitted in tail position, avoiding a
    /// closure allocation on every enclosing call.
    pub(super) fn try_emit_inlined_local_tail_loop(
        &mut self,
        stmts: &[IrStmt],
        result: &Expr,
    ) -> bool {
        let Some((prefix_len, plan)) = self.find_inlinable_local_tail_loop(stmts, result) else {
            return false;
        };
        let scopes = self.emit_block_stmts_until(stmts, prefix_len, result);
        let init_js = self.ordered(&plan.init_args);
        let mut heads = Vec::with_capacity(plan.params.len());
        let mut destructure = Vec::new();
        for (i, p) in plan.params.iter().enumerate() {
            let head = match &p.pat {
                Pat::Bind(n) => names::ident(n),
                Pat::Wild | Pat::Lit(Lit::Unit) if heads.iter().any(|h| h == "$_") => {
                    format!("$_{i}")
                }
                Pat::Wild | Pat::Lit(Lit::Unit) => "$_".to_owned(),
                pat => {
                    let t = self.temp();
                    destructure.push((pat.clone(), t.clone()));
                    t
                }
            };
            heads.push(head);
        }
        let vars: Vec<String> = (0..heads.len()).map(|i| format!("$l{i}")).collect();
        let offsets =
            function::offsets(&view::positions(&[(plan.params, plan.body)], &plan.members));
        for (var, val) in vars.iter().zip(init_js) {
            self.buf.push(self.variable(var, val));
        }
        for offset in offsets.iter().flatten() {
            self.buf.push(self.line(&format!("let {offset} = 0;")));
        }
        let tail = Tail {
            members: plan.members,
            current: 0,
            vars: vars.clone(),
            binds: binds(plan.params),
            state: None,
            offsets: offsets.clone(),
        };
        let (inner, ()) = self.block(|g| {
            for (head, var) in heads.iter().zip(&vars) {
                let c = g.constant(head, g.leaf(var));
                g.buf.push(c);
            }
            for (pat, t) in &destructure {
                g.destructure(pat, t);
            }
            g.walk(&heads, &offsets, |g| {
                g.tail = Some(tail);
                g.tail_expr(plan.body);
                g.tail = None;
            });
        });
        let a = self.a;
        let flags = stmt_flags(&inner) | MULTILINE;
        let doc = docvec![a, "for (;;) ", block(a, &inner)];
        self.buf.push(Stmt::new(doc, flags));
        self.pop_block_scopes(&scopes);
        true
    }

    fn find_inlinable_local_tail_loop<'a>(
        &self,
        stmts: &'a [IrStmt],
        result: &'a Expr,
    ) -> Option<(usize, InlinableTailLoop<'a>)> {
        if !self.options.release
            || self.options.typescript()
            || self.generator
            || self.sync
            || self.tail.is_some()
            || self.collector.is_some()
        {
            return None;
        }
        let (last_stmt, prefix) = stmts.split_last()?;
        let IrStmt::Fun {
            name,
            rec: true,
            dicts,
            value,
            ..
        } = last_stmt
        else {
            return None;
        };
        if !dicts.is_empty()
            || self.local_uncurried.contains_key(name)
            || matches!(prefix.last(), Some(IrStmt::Fun { rec: true, .. }))
        {
            return None;
        }
        let ExprKind::Lambda { params, body } = &value.kind else {
            return None;
        };
        if params.is_empty()
            || params
                .iter()
                .any(|p| p.stage != Stage::Pure || pat_binds(&p.pat, name))
        {
            return None;
        }
        let target = Target {
            callee: Callee::Local(name.clone()),
            dicts: Vec::new(),
        };
        let members = vec![(target, params.len())];
        let calls = self.calls();
        if !has_tail_call(body, &members, calls) {
            return None;
        }
        let (_, init_args) = self_call(result, &members, Calls::Pure)?;
        if !init_args.iter().all(|a| no_mentions_expr(a, name))
            || !no_mentions_stmts(prefix, name)
            || !only_tail_self_calls(body, name, &members, calls)
        {
            return None;
        }
        Some((
            prefix.len(),
            InlinableTailLoop {
                params,
                body,
                members,
                init_args,
            },
        ))
    }

    /// Emits `stmt` as an uncurried multi-parameter arrow when it is a
    /// non-escaping local `Stmt::Fun` in release mode, returning its name so
    /// the caller pops `self.local_uncurried` at block exit.
    pub(super) fn try_emit_uncurried_local_fun(
        &mut self,
        stmt: &IrStmt,
        stmts: &[IrStmt],
        idx: usize,
        result: &Expr,
    ) -> Option<String> {
        if !self.options.release || self.options.typescript() {
            return None;
        }
        let IrStmt::Fun {
            name,
            rec,
            dicts,
            value,
            ..
        } = stmt
        else {
            return None;
        };
        if !dicts.is_empty() || self.local_uncurried.contains_key(name) {
            return None;
        }
        // Skip members of a mutually recursive local `Stmt::Fun` group: an
        // earlier peer in the group may call `name` before it is registered.
        if *rec {
            let prev_rec = idx > 0 && matches!(stmts[idx - 1], IrStmt::Fun { rec: true, .. });
            let next_rec = stmts
                .get(idx + 1)
                .is_some_and(|s| matches!(s, IrStmt::Fun { rec: true, .. }));
            if prev_rec || next_rec {
                return None;
            }
        }
        let ExprKind::Lambda { params, body } = &value.kind else {
            return None;
        };
        let arity = params.len();
        if arity < 2 || params[..arity - 1].iter().any(|p| p.stage != Stage::Pure) {
            return None;
        }
        // Ensure `name` is never shadowed anywhere inside `body`, `rest`, or
        // `result`, and every occurrence of `Local(name)` is a full call.
        for p in params {
            if pat_binds(&p.pat, name) {
                return None;
            }
        }
        if *rec && !only_full_calls_expr(body, name, arity) {
            return None;
        }
        let rest = &stmts[idx + 1..];
        if !only_full_calls_block(rest, result, name, arity) {
            return None;
        }

        let target = rec.then(|| Target {
            callee: Callee::Local(name.clone()),
            dicts: Vec::new(),
        });
        if *rec {
            self.local_uncurried.insert(name.clone(), arity);
        }
        let f = self.lambda(params, body, target, true);
        if !*rec {
            self.local_uncurried.insert(name.clone(), arity);
        }
        self.buf.push(self.constant(&names::ident(name), f));
        Some(name.clone())
    }
}

fn pat_binds(pat: &Pat, name: &str) -> bool {
    let mut binders = Vec::new();
    pat.binders(&mut binders);
    binders.contains(&name)
}

fn only_full_calls_block(stmts: &[IrStmt], result: &Expr, name: &str, arity: usize) -> bool {
    for stmt in stmts {
        match stmt {
            IrStmt::Let { pat, value, .. } => {
                if pat_binds(pat, name) || !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
            IrStmt::Var { name: n, value, .. }
            | IrStmt::Fun { name: n, value, .. }
            | IrStmt::Assign(n, value) => {
                if n == name || !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
            IrStmt::Expr(value) => {
                if !only_full_calls_expr(value, name, arity) {
                    return false;
                }
            }
        }
    }
    only_full_calls_expr(result, name, arity)
}

fn only_full_calls_arms(arms: &[Arm], name: &str, arity: usize) -> bool {
    arms.iter().all(|arm| {
        !pat_binds(&arm.pat, name)
            && arm
                .guard
                .as_ref()
                .is_none_or(|g| only_full_calls_expr(g, name, arity))
            && only_full_calls_expr(&arm.body, name, arity)
    })
}

fn only_full_calls_expr(e: &Expr, name: &str, arity: usize) -> bool {
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => return n != name,
        ExprKind::App { .. } => {
            let mut args = Vec::new();
            let mut head = e;
            let mut last = true;
            while let ExprKind::App {
                func,
                arg,
                stage,
                arg_first,
            } = &head.kind
            {
                if *arg_first || (*stage == Stage::Runtime && !last) {
                    break;
                }
                last = false;
                args.push(&**arg);
                head = func;
            }
            if let ExprKind::Local(n) = &head.kind
                && n == name
            {
                return args.len() == arity
                    && args.iter().all(|a| only_full_calls_expr(a, name, arity));
            }
        }
        ExprKind::Block(stmts, tail) => return only_full_calls_block(stmts, tail, name, arity),
        ExprKind::Lambda { params, body } => {
            if params.iter().any(|p| pat_binds(&p.pat, name)) {
                return false;
            }
            return only_full_calls_expr(body, name, arity);
        }
        ExprKind::Match(scrutinee, arms) => {
            return only_full_calls_expr(scrutinee, name, arity)
                && only_full_calls_arms(arms, name, arity);
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if pat_binds(pat, name)
                || stop
                    .as_ref()
                    .is_some_and(|s| !only_full_calls_expr(s, name, arity))
                || !only_full_calls_expr(source, name, arity)
                || !only_full_calls_expr(body, name, arity)
            {
                return false;
            }
            return true;
        }
        ExprKind::Handle(h) => {
            return only_full_calls_expr(&h.body, name, arity)
                && only_full_calls_arms(&h.errors, name, arity)
                && h.effects.iter().all(|eff| {
                    eff.operations
                        .iter()
                        .all(|op| only_full_calls_expr(&op.function, name, arity))
                })
                && h.ret
                    .as_ref()
                    .is_none_or(|ret| only_full_calls_expr(ret, name, arity));
        }
        _ => {}
    }
    let mut ok = true;
    e.each_child(&mut |c| ok &= only_full_calls_expr(c, name, arity));
    ok
}

fn only_tail_self_calls(e: &Expr, name: &str, members: &[(Target, usize)], calls: Calls) -> bool {
    match &e.kind {
        ExprKind::Block(stmts, result) => {
            no_mentions_stmts(stmts, name) && only_tail_self_calls(result, name, members, calls)
        }
        ExprKind::If(c, t, f) => {
            no_mentions_expr(c, name)
                && only_tail_self_calls(t, name, members, calls)
                && only_tail_self_calls(f, name, members, calls)
        }
        ExprKind::Match(scrutinee, arms) => {
            no_mentions_expr(scrutinee, name)
                && arms.iter().all(|arm| {
                    !pat_binds(&arm.pat, name)
                        && arm.guard.as_ref().is_none_or(|g| no_mentions_expr(g, name))
                        && only_tail_self_calls(&arm.body, name, members, calls)
                })
        }
        ExprKind::Binary(BinOp::And | BinOp::Or, lhs, rhs)
            if has_tail_call(rhs, members, calls) =>
        {
            no_mentions_expr(lhs, name) && only_tail_self_calls(rhs, name, members, calls)
        }
        _ => match self_call(e, members, calls) {
            Some((_, args)) => args.iter().all(|a| no_mentions_expr(a, name)),
            None => no_mentions_expr(e, name),
        },
    }
}

fn no_mentions_stmts(stmts: &[IrStmt], name: &str) -> bool {
    for stmt in stmts {
        match stmt {
            IrStmt::Let { pat, value, .. } => {
                if pat_binds(pat, name) || !no_mentions_expr(value, name) {
                    return false;
                }
            }
            IrStmt::Var { name: n, value, .. }
            | IrStmt::Fun { name: n, value, .. }
            | IrStmt::Assign(n, value) => {
                if n == name || !no_mentions_expr(value, name) {
                    return false;
                }
            }
            IrStmt::Expr(value) => {
                if !no_mentions_expr(value, name) {
                    return false;
                }
            }
        }
    }
    true
}

fn no_mentions_arms(arms: &[Arm], name: &str) -> bool {
    arms.iter().all(|arm| {
        !pat_binds(&arm.pat, name)
            && arm.guard.as_ref().is_none_or(|g| no_mentions_expr(g, name))
            && no_mentions_expr(&arm.body, name)
    })
}

fn no_mentions_expr(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Local(n) | ExprKind::Var(n) => return n != name,
        ExprKind::Within(owner, call) => return owner != name && no_mentions_expr(call, name),
        ExprKind::Block(stmts, tail) => {
            return no_mentions_stmts(stmts, name) && no_mentions_expr(tail, name);
        }
        ExprKind::Lambda { params, body } => {
            if params.iter().any(|p| pat_binds(&p.pat, name)) {
                return false;
            }
            return no_mentions_expr(body, name);
        }
        ExprKind::Match(scrutinee, arms) => {
            return no_mentions_expr(scrutinee, name) && no_mentions_arms(arms, name);
        }
        ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } => {
            if pat_binds(pat, name)
                || stop.as_ref().is_some_and(|s| !no_mentions_expr(s, name))
                || !no_mentions_expr(source, name)
                || !no_mentions_expr(body, name)
            {
                return false;
            }
            return true;
        }
        ExprKind::Handle(h) => {
            return no_mentions_expr(&h.body, name)
                && no_mentions_arms(&h.errors, name)
                && h.effects.iter().all(|eff| {
                    eff.operations
                        .iter()
                        .all(|op| no_mentions_expr(&op.function, name))
                })
                && h.ret.as_ref().is_none_or(|ret| no_mentions_expr(ret, name));
        }
        _ => {}
    }
    let mut ok = true;
    e.each_child(&mut |c| ok &= no_mentions_expr(c, name));
    ok
}
