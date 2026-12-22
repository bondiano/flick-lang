//! Expression walker for the bounded concrete evaluation pass.

use std::mem;

use flick_ir::{Arm, BinOp, Expr, ExprKind, Lit, Stage};

use super::block::shadow_pat;
use super::{EvalAttempt, Hint, PassCtx};
use crate::opt::eval::materialize::contains_callable;
use crate::opt::eval::value::{Env, Value};

/// Maximum AST recursion depth during the module walk (keeps native & WASM safe).
const MAX_WALK_DEPTH: u32 = 256;

impl<'a> PassCtx<'a, '_> {
    #[allow(clippy::too_many_lines, reason = "exhaustive IR expression walker")]
    pub(super) fn visit_expr<'e>(
        &mut self,
        e: &'e mut Expr,
        env: &Env<'e>,
        is_pure_app_callee: bool,
        depth: u32,
    ) -> Hint
    where
        'a: 'e,
    {
        if depth >= MAX_WALK_DEPTH {
            return Hint::NonConcrete;
        }
        match &mut e.kind {
            // Preserve canonical owner evidence brackets verbatim.
            ExprKind::WithOwnerEvidence(owner, _) => {
                self.visit_expr(owner, env, false, depth + 1);
                Hint::NonConcrete
            }
            ExprKind::Within(_, call) => {
                call.each_child_mut(&mut |child| {
                    self.visit_expr(child, env, false, depth + 1);
                });
                Hint::NonConcrete
            }
            ExprKind::Lit(_)
            | ExprKind::Con(_)
            | ExprKind::Global { .. }
            | ExprKind::Method { .. } => Hint::Concrete,
            ExprKind::Local(name) => {
                if env.peek(name).is_some() {
                    Hint::Concrete
                } else {
                    Hint::NonConcrete
                }
            }
            ExprKind::Lambda { params, body } => {
                let mut inner_env = env.clone();
                for param in params.iter() {
                    shadow_pat(&param.pat, &mut inner_env);
                }
                self.visit_expr(body, &inner_env, false, depth + 1);
                Hint::Concrete
            }
            ExprKind::Abstract(_, inner) => {
                self.visit_expr(inner, env, false, depth + 1);
                Hint::Concrete
            }
            ExprKind::Dicts(inner, _) => {
                if self.visit_expr(inner, env, true, depth + 1) != Hint::Concrete {
                    return Hint::NonConcrete;
                }
                if is_pure_app_callee {
                    return Hint::Concrete;
                }
                self.try_eval_call_site(e, env)
            }
            ExprKind::If(cond, then_expr, else_expr) => {
                let cond_hint = self.visit_expr(cond, env, false, depth + 1);
                if let ExprKind::Lit(Lit::Bool(flag)) = cond.kind {
                    let chosen = if flag { then_expr } else { else_expr };
                    *e = mem::replace(chosen, Expr::new(ExprKind::Lit(Lit::Unit), e.span));
                    self.changed = true;
                    return self.visit_expr(e, env, is_pure_app_callee, depth + 1);
                }
                if cond_hint == Hint::Concrete
                    && self.try_eval_and_replace(e, env) != EvalAttempt::Stopped
                {
                    return Hint::Concrete;
                }
                if let ExprKind::If(_, then_expr, else_expr) = &mut e.kind {
                    self.visit_expr(then_expr, env, false, depth + 1);
                    self.visit_expr(else_expr, env, false, depth + 1);
                }
                Hint::NonConcrete
            }
            // Keep simple strict operators on the allocation-free child walk.
            ExprKind::Binary(op, left, right)
                if matches!(op, BinOp::And | BinOp::Or)
                    || matches!(left.kind, ExprKind::Binary(..))
                    || matches!(right.kind, ExprKind::Binary(..)) =>
            {
                self.visit_binary(e, env, depth)
            }
            ExprKind::App {
                func,
                arg,
                stage,
                arg_first,
            } => {
                let is_pure = *stage == Stage::Pure;
                let arg_first = *arg_first;
                let callee_flag = is_pure && is_curried_prefix(func);
                let (func_hint, arg_hint) = if arg_first {
                    let ah = self.visit_expr(arg, env, false, depth + 1);
                    let fh = self.visit_expr(func, env, callee_flag, depth + 1);
                    (fh, ah)
                } else {
                    let fh = self.visit_expr(func, env, callee_flag, depth + 1);
                    let ah = self.visit_expr(arg, env, false, depth + 1);
                    (fh, ah)
                };
                if !is_pure || func_hint != Hint::Concrete || arg_hint != Hint::Concrete {
                    if callee_flag && func_hint == Hint::Concrete {
                        self.try_eval_prefix(func, env);
                    }
                    return Hint::NonConcrete;
                }
                if is_pure_app_callee {
                    return Hint::Concrete;
                }
                self.try_eval_call_site(e, env)
            }
            ExprKind::Block(..) => self.visit_block(e, env, depth),
            ExprKind::Match(scrutinee, _) => {
                let scrutinee_hint = self.visit_expr(scrutinee, env, false, depth + 1);
                if scrutinee_hint == Hint::Concrete
                    && self.try_eval_and_replace(e, env) != EvalAttempt::Stopped
                {
                    return Hint::Concrete;
                }
                if let ExprKind::Match(scrutinee, arms) = &mut e.kind {
                    if scrutinee_hint == Hint::Concrete
                        && matches!(scrutinee.kind, ExprKind::Global { .. } | ExprKind::Local(_))
                    {
                        let _ = self.try_eval_and_replace(scrutinee, env);
                    }
                    self.visit_arms(arms, env, depth);
                }
                Hint::NonConcrete
            }
            ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::Record(_)
            | ExprKind::Dictionary(_) => {
                if self.visit_children_concrete(e, env, depth) {
                    Hint::Concrete
                } else {
                    Hint::NonConcrete
                }
            }
            ExprKind::Update(..)
            | ExprKind::RecordOverlay(..)
            | ExprKind::Field(..)
            | ExprKind::Binary(..)
            | ExprKind::Neg(..)
            | ExprKind::Not(_)
            | ExprKind::Ignore(_) => {
                if self.visit_children_concrete(e, env, depth) {
                    self.eval_attempt_hint(e, env)
                } else {
                    Hint::NonConcrete
                }
            }
            ExprKind::Each { .. } => {
                self.visit_each(e, env, depth);
                Hint::NonConcrete
            }
            // the machine runs the clauses, so only the outer source must be known
            ExprKind::Generate {
                body,
                strict: true,
                sync: false,
                limit: None,
            } if matches!(body.kind, ExprKind::Each { stop: None, .. }) => {
                if self.visit_each(body, env, depth + 1) == Hint::Concrete {
                    self.eval_attempt_hint(e, env)
                } else {
                    Hint::NonConcrete
                }
            }
            ExprKind::Handle(h) => {
                for eff in &mut h.effects {
                    for op in &mut eff.operations {
                        self.visit_expr(&mut op.function, env, false, depth + 1);
                    }
                }
                self.visit_expr(&mut h.body, env, false, depth + 1);
                if let Some(ret) = &mut h.ret {
                    self.visit_expr(ret, env, false, depth + 1);
                }
                self.visit_arms(&mut h.errors, env, depth);
                Hint::NonConcrete
            }
            _ => {
                e.each_child_mut(&mut |child| {
                    self.visit_expr(child, env, false, depth + 1);
                });
                Hint::NonConcrete
            }
        }
    }

    /// Propagation can turn a long sequence of lets into one operator tree.
    /// Keep its pending nodes on the heap. Even the bounded walk can exhaust
    /// a small native stack before reaching `MAX_WALK_DEPTH` in debug builds.
    fn visit_binary<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>, mut depth: u32) -> Hint
    where
        'a: 'e,
    {
        let take =
            |child: &mut Expr| mem::replace(child, Expr::new(ExprKind::Lit(Lit::Unit), child.span));
        let mut current = take(e);
        let mut pending = Vec::new();
        'descend: loop {
            while depth < MAX_WALK_DEPTH
                && let ExprKind::Binary(_, left, _) = &mut current.kind
            {
                let child = take(left);
                pending.push((current, None));
                current = child;
                depth += 1;
            }
            let mut hint = self.visit_expr(&mut current, env, false, depth);
            while let Some((mut parent, left_hint)) = pending.pop() {
                let ExprKind::Binary(op, left, right) = &mut parent.kind else {
                    unreachable!("only operators are pending");
                };
                if let Some(lhs) = left_hint {
                    **right = current;
                    current = parent;
                    hint = if lhs == Hint::Concrete && hint == Hint::Concrete {
                        self.eval_attempt_hint(&mut current, env)
                    } else {
                        Hint::NonConcrete
                    };
                } else if matches!(
                    (*op, &current.kind),
                    (BinOp::And, ExprKind::Lit(Lit::Bool(false)))
                        | (BinOp::Or, ExprKind::Lit(Lit::Bool(true)))
                ) {
                    self.changed = true;
                    hint = Hint::Concrete;
                } else {
                    **left = current;
                    current = take(right);
                    pending.push((parent, Some(hint)));
                    continue 'descend;
                }
                depth -= 1;
            }
            *e = current;
            return hint;
        }
    }

    /// Visits the parts of an `Each`; the hint is the one of its source.
    fn visit_each<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>, depth: u32) -> Hint
    where
        'a: 'e,
    {
        let ExprKind::Each {
            stop,
            pat,
            source,
            body,
            ..
        } = &mut e.kind
        else {
            return Hint::NonConcrete;
        };
        if let Some(stop) = stop {
            self.visit_expr(stop, env, false, depth + 1);
        }
        let hint = self.visit_expr(source, env, false, depth + 1);
        let mut body_env = env.clone();
        shadow_pat(pat, &mut body_env);
        self.visit_expr(body, &body_env, false, depth + 1);
        hint
    }

    fn visit_arms<'e>(&mut self, arms: &'e mut [Arm], env: &Env<'e>, depth: u32)
    where
        'a: 'e,
    {
        for arm in arms {
            let mut arm_env = env.clone();
            shadow_pat(&arm.pat, &mut arm_env);
            if let Some(guard) = &mut arm.guard {
                self.visit_expr(guard, &arm_env, false, depth + 1);
            }
            self.visit_expr(&mut arm.body, &arm_env, false, depth + 1);
        }
    }

    fn visit_children_concrete<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>, depth: u32) -> bool
    where
        'a: 'e,
    {
        let mut all_concrete = true;
        e.each_child_mut(&mut |child| {
            if self.visit_expr(child, env, false, depth + 1) != Hint::Concrete {
                all_concrete = false;
            }
        });
        all_concrete
    }

    fn eval_attempt_hint<'e>(&mut self, e: &'e mut Expr, env: &Env<'e>) -> Hint
    where
        'a: 'e,
    {
        match self.try_eval_and_replace(e, env) {
            EvalAttempt::Replaced | EvalAttempt::KnownKept => Hint::Concrete,
            EvalAttempt::Stopped => Hint::NonConcrete,
        }
    }

    fn try_eval_prefix<'e>(&mut self, mut e: &'e mut Expr, env: &Env<'e>)
    where
        'a: 'e,
    {
        if !self.spine_has_callable_data(e, env) {
            return;
        }
        loop {
            if !matches!(
                e.kind,
                ExprKind::App {
                    stage: Stage::Pure,
                    ..
                }
            ) {
                return;
            }
            if self.try_eval_call_site(e, env) != Hint::NonConcrete {
                return;
            }
            match &mut e.kind {
                ExprKind::App {
                    func,
                    stage: Stage::Pure,
                    ..
                } => e = func,
                _ => return,
            }
        }
    }

    fn spine_has_callable_data<'e>(&mut self, e: &'e Expr, env: &Env<'e>) -> bool
    where
        'a: 'e,
    {
        let (_, args) = e.pure_spine();
        args.into_iter().any(|arg| {
            self.eval_for_env(arg, env)
                .is_some_and(|val| !matches!(val, Value::Callable(_)) && contains_callable(&val))
        })
    }
}

fn is_curried_prefix(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::App {
            stage: Stage::Pure,
            ..
        } | ExprKind::Global { .. }
            | ExprKind::Con(_)
            | ExprKind::Method { .. }
            | ExprKind::Dicts(..)
    )
}
