//! Dead-version `List` append accumulation in Go release self-tail loops (`#1041`).
//!
//! When a self-tail loop parameter `acc : List T` is updated solely by
//! `acc ++ [elem]`, `List.append elem acc`, or `acc ++ rhs` on recursive jumps
//! and read only on loop exit, the loop copies `acc` into a private growable Go
//! slice on the first append, grows in place with Go's `append`, and caps its
//! capacity (`xs[:len(xs):len(xs)]`) on exit. Callers' input slices remain
//! immutable and unaliased without per-element atomic CAS bookkeeping.

use flick_backend_support::tail::{Calls, Target, has_tail_call, passed_on, self_call};
use flick_ir::{BinOp, Expr, ExprKind, Param, Pat};
use flick_pretty::docvec;

use super::Gen;
use super::go_type::GoType;
use super::layout::{StmtItem, statement};
use super::ref_local::{expr_mentions_name, pat_binds_name};
use super::stream_fuse::peel_call;

/// Approved dead-version list-append accumulator in an active self-tail loop.
#[derive(Clone)]
pub(super) struct TailListAppend<'a> {
    pub(super) param_idx: usize,
    pub(super) acc_name: String,
    pub(super) owned_var: &'a str,
    pub(super) elem_ty: GoType,
}

enum TailListStep<'e> {
    Unchanged,
    AppendOne(&'e Expr),
    Concat(&'e Expr),
}

impl<'a> Gen<'a> {
    /// Plans and initializes an eligible self-tail list-append accumulator.
    pub(super) fn init_tail_list_append(
        &mut self,
        params: &[Param],
        loop_types: &[Option<GoType>],
        body: &Expr,
        target: &Target,
        stmts: &mut Vec<StmtItem<'a>>,
    ) -> Option<TailListAppend<'a>> {
        let (param_idx, acc_name, elem_ty) =
            self.plan_tail_list_append(params, loop_types, body, target)?;
        let a = self.a;
        let owned_var = self.temp();
        stmts.push(statement(a, docvec![a, "var ", owned_var, " bool = false"]).into());
        stmts.push(StmtItem::Guard(owned_var));
        Some(TailListAppend {
            param_idx,
            acc_name,
            owned_var,
            elem_ty,
        })
    }

    /// Finds a self-tail loop parameter eligible for private growable slice
    /// accumulation when no transient collection session owns the loop.
    fn plan_tail_list_append(
        &self,
        params: &[Param],
        loop_types: &[Option<GoType>],
        body: &Expr,
        target: &Target,
    ) -> Option<(usize, String, GoType)> {
        if !self.expand_loops() {
            return None;
        }
        let members = [(target.clone(), params.len())];
        for (i, (param, loop_ty)) in params.iter().zip(loop_types).enumerate() {
            let Pat::Bind(acc_name) = &param.pat else {
                continue;
            };
            let Some(GoType::List(elem_ty)) = loop_ty else {
                continue;
            };
            let mut saw_append = false;
            if self.check_tail_list_body(body, &members, i, acc_name, &mut saw_append) && saw_append
            {
                return Some((i, acc_name.clone(), (**elem_ty).clone()));
            }
        }
        None
    }

    fn match_tail_list_step<'e>(&self, expr: &'e Expr, acc_name: &str) -> Option<TailListStep<'e>> {
        if let ExprKind::Local(n) = &expr.kind
            && n == acc_name
        {
            return Some(TailListStep::Unchanged);
        }
        if let ExprKind::Binary(BinOp::ListConcat, lhs, rhs) = &expr.kind
            && matches!(&lhs.kind, ExprKind::Local(n) if n == acc_name)
        {
            if let ExprKind::List(items) = &rhs.kind
                && items.len() == 1
            {
                return (!expr_mentions_name(&items[0], acc_name))
                    .then_some(TailListStep::AppendOne(&items[0]));
            }
            return (!expr_mentions_name(rhs, acc_name)).then_some(TailListStep::Concat(rhs));
        }
        let (head, args) = peel_call(expr);
        if let ExprKind::Global { module, name, .. } = &head.kind
            && let Some((mod_name, export)) = self.builtin_list_foreign(module, name, 0)
            && mod_name == "flick:Array"
            && let [(first, _, _), (xs, _, _)] = args.as_slice()
            && matches!(&xs.kind, ExprKind::Local(n) if n == acc_name)
            && !expr_mentions_name(first, acc_name)
        {
            return match export {
                "append" => Some(TailListStep::AppendOne(first)),
                "flickAppendAll" => Some(TailListStep::Concat(first)),
                _ => None,
            };
        }
        None
    }

    fn check_tail_list_body(
        &self,
        e: &Expr,
        members: &[(Target, usize)],
        param_idx: usize,
        acc_name: &str,
        saw_append: &mut bool,
    ) -> bool {
        if !has_tail_call(e, members, Calls::Direct) {
            return true;
        }
        if let Some((_, args)) = self_call(e, members, Calls::Direct) {
            for (j, arg) in args.iter().enumerate() {
                if j == param_idx {
                    match self.match_tail_list_step(arg, acc_name) {
                        Some(TailListStep::Unchanged) => {}
                        Some(TailListStep::AppendOne(_) | TailListStep::Concat(_)) => {
                            *saw_append = true;
                        }
                        None => return false,
                    }
                } else if expr_mentions_name(arg, acc_name) {
                    return false;
                }
            }
            return true;
        }
        match &e.kind {
            ExprKind::If(cond, then, other) => {
                !expr_mentions_name(cond, acc_name)
                    && self.check_tail_list_body(then, members, param_idx, acc_name, saw_append)
                    && self.check_tail_list_body(other, members, param_idx, acc_name, saw_append)
            }
            ExprKind::Block(stmts, res) => {
                for stmt in stmts {
                    let touches = match stmt {
                        flick_ir::Stmt::Let { pat, value, .. } => {
                            pat_binds_name(pat, acc_name) || expr_mentions_name(value, acc_name)
                        }
                        flick_ir::Stmt::Var { name, value, .. }
                        | flick_ir::Stmt::Fun { name, value, .. } => {
                            name == acc_name || expr_mentions_name(value, acc_name)
                        }
                        flick_ir::Stmt::Assign(lhs, value) => {
                            lhs == acc_name || expr_mentions_name(value, acc_name)
                        }
                        flick_ir::Stmt::Expr(s) => expr_mentions_name(s, acc_name),
                    };
                    if touches {
                        return false;
                    }
                }
                self.check_tail_list_body(res, members, param_idx, acc_name, saw_append)
            }
            ExprKind::Match(scrut, arms) => {
                !expr_mentions_name(scrut, acc_name)
                    && arms.iter().all(|arm| {
                        !arm.guard
                            .as_ref()
                            .is_some_and(|g| expr_mentions_name(g, acc_name))
                            && (!pat_binds_name(&arm.pat, acc_name)
                                || !has_tail_call(&arm.body, members, Calls::Direct))
                            && self.check_tail_list_body(
                                &arm.body, members, param_idx, acc_name, saw_append,
                            )
                    })
            }
            ExprKind::Binary(BinOp::And | BinOp::Or, lhs, rhs) => {
                !expr_mentions_name(lhs, acc_name)
                    && self.check_tail_list_body(rhs, members, param_idx, acc_name, saw_append)
            }
            _ => !expr_mentions_name(e, acc_name),
        }
    }

    /// Freezes an active dead-version list-append loop variable on a non-jump
    /// tail exit by capping slice capacity (`xs[:len(xs):len(xs)]`).
    pub(super) fn try_exit_tail_list_append(&mut self, e: &Expr) -> bool {
        let Some((var, plan)) = self
            .tail
            .as_ref()
            .and_then(|t| t.exit_list_append_if_no_jump(e))
        else {
            return false;
        };
        let saved_tail = self.tail.take();
        let list_gt = GoType::List(Box::new(plan.elem_ty));
        let frozen = format!("{var}[:len({var}):len({var})]");
        self.bind_typed(&plan.acc_name, self.code(&frozen), Some(list_gt));
        self.tail_expr(e);
        self.tail = saved_tail;
        true
    }

    /// Emits a self-tail jump updating the private growable slice in place,
    /// cloning the caller's slice on the first append.
    pub(super) fn emit_tail_list_jump(
        &mut self,
        plan: &TailListAppend<'a>,
        args: &[&Expr],
        vars: &[&'a str],
        binds: &[Option<String>],
        tail_types: &[Option<GoType>],
    ) {
        let a = self.a;
        let step = self
            .match_tail_list_step(args[plan.param_idx], &plan.acc_name)
            .expect("verified dead-version list append step");
        let list_gt = GoType::List(Box::new(plan.elem_ty.clone()));
        let mut eval_exprs: Vec<&Expr> = Vec::with_capacity(args.len());
        let mut eval_wants: Vec<Option<GoType>> = Vec::with_capacity(args.len());
        let mut other_indices: Vec<(usize, usize)> = Vec::new();
        let mut step_pos: Option<usize> = None;

        for (i, &arg) in args.iter().enumerate() {
            if i == plan.param_idx {
                match step {
                    TailListStep::Unchanged => {}
                    TailListStep::AppendOne(elem) => {
                        step_pos = Some(eval_exprs.len());
                        eval_exprs.push(elem);
                        eval_wants.push(Some(plan.elem_ty.clone()));
                    }
                    TailListStep::Concat(rhs) => {
                        step_pos = Some(eval_exprs.len());
                        eval_exprs.push(rhs);
                        eval_wants.push(Some(list_gt.clone()));
                    }
                }
            } else if !passed_on(args, binds, i) {
                other_indices.push((i, eval_exprs.len()));
                eval_exprs.push(arg);
                eval_wants.push(tail_types[i].clone());
            }
        }
        let values = self.ordered_into(&eval_exprs, &eval_wants);
        if let Some(pos) = step_pos {
            self.emit_tail_list_step(
                &step,
                vars[plan.param_idx],
                plan.owned_var,
                &list_gt,
                values[pos].doc,
            );
        }
        if !other_indices.is_empty() {
            let targets = a.join(
                other_indices.iter().map(|&(i, _)| a.text(vars[i])),
                a.text(", "),
            );
            let rhs = a.join(
                other_indices.iter().map(|&(_, pos)| values[pos].doc),
                a.text(", "),
            );
            self.emit(docvec![a, targets, " = ", rhs]);
        }
        self.emit("continue");
    }

    fn emit_tail_list_step(
        &mut self,
        step: &TailListStep<'_>,
        acc_var: &'a str,
        owned: &'a str,
        list_gt: &GoType,
        val_doc: flick_pretty::Document<'a>,
    ) {
        let a = self.a;
        let buf = self.temp();
        let slice_ty = self.go_type_name(Some(list_gt));
        match step {
            TailListStep::AppendOne(_) => {
                self.emit(docvec![
                    a,
                    "if !",
                    owned,
                    " { ",
                    buf,
                    " := make(",
                    slice_ty,
                    ", len(",
                    acc_var,
                    "), max(len(",
                    acc_var,
                    ")+1, len(",
                    acc_var,
                    ")*2)); copy(",
                    buf,
                    ", ",
                    acc_var,
                    "); ",
                    acc_var,
                    " = ",
                    buf,
                    "; ",
                    owned,
                    " = true }"
                ]);
                self.emit(docvec![
                    a,
                    acc_var,
                    " = append(",
                    acc_var,
                    ", ",
                    val_doc,
                    ")"
                ]);
            }
            TailListStep::Concat(_) => {
                let rhs_var = self.temp();
                self.emit(docvec![a, rhs_var, " := ", val_doc]);
                self.emit(docvec![
                    a,
                    "if len(",
                    rhs_var,
                    ") > 0 { if !",
                    owned,
                    " { ",
                    buf,
                    " := make(",
                    slice_ty,
                    ", len(",
                    acc_var,
                    "), max(len(",
                    acc_var,
                    ")+len(",
                    rhs_var,
                    "), len(",
                    acc_var,
                    ")*2)); copy(",
                    buf,
                    ", ",
                    acc_var,
                    "); ",
                    acc_var,
                    " = ",
                    buf,
                    "; ",
                    owned,
                    " = true }; ",
                    acc_var,
                    " = append(",
                    acc_var,
                    ", ",
                    rhs_var,
                    "...) }"
                ]);
            }
            TailListStep::Unchanged => {}
        }
    }
}
