//! Purity and pure-specializability analyses for effect-polymorphic callees.

use std::collections::{HashMap, HashSet};

use flick_ir::{Expr, ExprKind, Lift, Stage, Stmt};

use super::{bind_pat, bind_pats, unbind};

pub(super) struct AppChainInfo {
    pub module: String,
    pub name: String,
    pub arity: usize,
    pub pure_cbs: Vec<(usize, usize)>,
}

pub(super) struct SelfTarget<'a> {
    pub module: &'a str,
    pub name: &'a str,
    pub arity: usize,
    pub cb_param_indices: &'a [(usize, String, usize)],
}

/// Whether evaluating `e` directly executes no runtime, Sync, handler, await,
/// or storage operations (nested `Lambda`/`Task` bodies are deferred).
pub(super) fn is_pure_eval(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Var(_)
        | ExprKind::Global { .. }
        | ExprKind::Method { .. }
        | ExprKind::Con(_)
        | ExprKind::ServiceTag(_)
        | ExprKind::Label(_)
        | ExprKind::Lambda { .. }
        | ExprKind::Task(_) => true,
        ExprKind::Perform { .. }
        | ExprKind::Await(_)
        | ExprKind::Within(_, _)
        | ExprKind::ReadOwnerEvidence
        | ExprKind::WithOwnerEvidence(_, _)
        | ExprKind::Handle(_)
        | ExprKind::Storage(_) => false,
        ExprKind::Generate {
            strict,
            sync,
            limit,
            body,
        } => {
            if *strict {
                !*sync && is_pure_eval(body)
            } else {
                !*sync && limit.as_deref().is_none_or(is_pure_eval)
            }
        }
        ExprKind::App {
            func, arg, stage, ..
        } => *stage == Stage::Pure && is_pure_eval(func) && is_pure_eval(arg),
        ExprKind::Each {
            stop, source, body, ..
        } => stop.as_deref().is_none_or(is_pure_eval) && is_pure_eval(source) && is_pure_eval(body),
        ExprKind::Yield(inner)
        | ExprKind::Dicts(inner, _)
        | ExprKind::Abstract(_, inner)
        | ExprKind::Field(inner, _)
        | ExprKind::Not(inner)
        | ExprKind::Unwrap(inner)
        | ExprKind::Neg(_, inner)
        | ExprKind::Ignore(inner)
        | ExprKind::Lift(inner, _) => is_pure_eval(inner),
        ExprKind::Loop { condition, body } => is_pure_eval(condition) && is_pure_eval(body),
        ExprKind::ControlLoop {
            condition, body, ..
        } => condition.as_deref().is_none_or(is_pure_eval) && is_pure_eval(body),
        ExprKind::LoopExit { value, .. } => value.as_deref().is_none_or(is_pure_eval),
        ExprKind::Block(stmts, tail) => stmts.iter().all(is_pure_stmt) && is_pure_eval(tail),
        ExprKind::If(c, t, f) => is_pure_eval(c) && is_pure_eval(t) && is_pure_eval(f),
        ExprKind::Match(scrut, arms) => {
            is_pure_eval(scrut)
                && arms.iter().all(|arm| {
                    arm.guard.as_ref().is_none_or(is_pure_eval) && is_pure_eval(&arm.body)
                })
        }
        ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().all(is_pure_eval),
        ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
            fields.iter().all(|(_, v)| is_pure_eval(v))
        }
        ExprKind::Update(base, fields) => {
            is_pure_eval(base) && fields.iter().all(|(_, v)| is_pure_eval(v))
        }
        ExprKind::RecordOverlay(a, b) | ExprKind::Binary(_, a, b) => {
            is_pure_eval(a) && is_pure_eval(b)
        }
    }
}

fn is_pure_stmt(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Let { value, .. }
        | Stmt::Var { value, .. }
        | Stmt::Assign(_, value)
        | Stmt::Fun { value, .. }
        | Stmt::Expr(value) => is_pure_eval(value),
    }
}

/// If `lift` adapts a pure function of `arity` stages into one whose last
/// stage is `Stage::Runtime` (with no contravariant param lifts), returns
/// `Some(arity)`.
pub(super) fn pure_to_runtime_arity(lift: &Lift) -> Option<usize> {
    match lift {
        Lift::Stage {
            param: None,
            from: Stage::Pure,
            to: Stage::Runtime,
            result: None,
        } => Some(1),
        Lift::Stage {
            param: None,
            from: Stage::Pure,
            to: Stage::Pure,
            result: Some(inner),
        } => pure_to_runtime_arity(inner).map(|n| n + 1),
        _ => None,
    }
}

pub(super) fn inspect_app_chain(e: &Expr) -> Option<AppChainInfo> {
    let mut args = Vec::new();
    let mut cur = e;
    while let ExprKind::App {
        func, arg, stage, ..
    } = &cur.kind
    {
        if *stage == Stage::Sync {
            return None;
        }
        args.push(&**arg);
        cur = func;
    }
    let ExprKind::Global { module, name, .. } = &cur.kind else {
        return None;
    };
    args.reverse();
    let pure_cbs: Vec<(usize, usize)> = args
        .iter()
        .enumerate()
        .filter_map(|(i, arg)| match &arg.kind {
            ExprKind::Lift(_, lift) => pure_to_runtime_arity(lift).map(|a| (i, a)),
            _ => None,
        })
        .collect();
    if pure_cbs.is_empty() {
        return None;
    }
    Some(AppChainInfo {
        module: module.clone(),
        name: name.clone(),
        arity: args.len(),
        pure_cbs,
    })
}

struct BodyCheck<'a> {
    cb_params: &'a HashMap<String, usize>,
    self_target: &'a SelfTarget<'a>,
    shadowed: &'a mut HashSet<String>,
}

impl BodyCheck<'_> {
    fn check(&mut self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Local(_)
            | ExprKind::Var(_)
            | ExprKind::Global { .. }
            | ExprKind::Method { .. }
            | ExprKind::Con(_)
            | ExprKind::ServiceTag(_)
            | ExprKind::Label(_) => true,
            ExprKind::Perform { .. }
            | ExprKind::Await(_)
            | ExprKind::Within(_, _)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(_, _)
            | ExprKind::Handle(_)
            | ExprKind::Storage(_)
            | ExprKind::Task(_) => false,
            ExprKind::Lambda { params, body } => {
                if params.iter().any(|p| p.stage != Stage::Pure) {
                    return false;
                }
                let added = bind_pats(params.iter().map(|p| &p.pat), self.shadowed);
                let ok = self.check(body);
                unbind(added, self.shadowed);
                ok
            }
            ExprKind::Generate {
                strict,
                sync,
                limit,
                body,
            } => {
                !*sync && (*strict || limit.as_deref().is_none_or(is_pure_eval)) && self.check(body)
            }
            ExprKind::App {
                func, arg, stage, ..
            } => self.check_app(e, func, arg, *stage),
            ExprKind::Block(stmts, tail) => self.check_block(stmts, tail),
            ExprKind::If(c, t, f) => self.check(c) && self.check(t) && self.check(f),
            ExprKind::Match(scrut, arms) => {
                self.check(scrut)
                    && arms.iter().all(|arm| {
                        let added = bind_pat(&arm.pat, self.shadowed);
                        let ok = arm.guard.as_ref().is_none_or(|g| self.check(g))
                            && self.check(&arm.body);
                        unbind(added, self.shadowed);
                        ok
                    })
            }
            ExprKind::Each {
                stop,
                pat,
                source,
                body,
                ..
            } => {
                stop.as_deref().is_none_or(|s| self.check(s)) && self.check(source) && {
                    let added = bind_pat(pat, self.shadowed);
                    let ok = self.check(body);
                    unbind(added, self.shadowed);
                    ok
                }
            }
            ExprKind::Yield(x)
            | ExprKind::Dicts(x, _)
            | ExprKind::Abstract(_, x)
            | ExprKind::Field(x, _)
            | ExprKind::Not(x)
            | ExprKind::Unwrap(x)
            | ExprKind::Neg(_, x)
            | ExprKind::Ignore(x)
            | ExprKind::Lift(x, _) => self.check(x),
            ExprKind::Loop { condition, body } => self.check(condition) && self.check(body),
            ExprKind::ControlLoop {
                condition, body, ..
            } => condition.as_deref().is_none_or(|c| self.check(c)) && self.check(body),
            ExprKind::LoopExit { value, .. } => value.as_deref().is_none_or(|v| self.check(v)),
            ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().all(|x| self.check(x)),
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => {
                fields.iter().all(|(_, v)| self.check(v))
            }
            ExprKind::Update(base, fields) => {
                self.check(base) && fields.iter().all(|(_, v)| self.check(v))
            }
            ExprKind::RecordOverlay(a, b) | ExprKind::Binary(_, a, b) => {
                self.check(a) && self.check(b)
            }
        }
    }

    fn check_app(&mut self, e: &Expr, func: &Expr, arg: &Expr, stage: Stage) -> bool {
        if stage == Stage::Sync {
            return false;
        }
        if stage == Stage::Runtime {
            if let Some(call_args) =
                match_specializable_rt_call(e, self.cb_params, self.self_target, self.shadowed)
            {
                return call_args.into_iter().all(|a| self.check(a));
            }
            return false;
        }
        self.check(func) && self.check(arg)
    }

    fn check_block(&mut self, stmts: &[Stmt], tail: &Expr) -> bool {
        let mut added = Vec::new();
        for stmt in stmts {
            let ok = match stmt {
                Stmt::Let { pat, value, .. } => {
                    let ok = self.check(value);
                    added.extend(bind_pat(pat, self.shadowed));
                    ok
                }
                Stmt::Var { name, value, .. } => {
                    let ok = self.check(value);
                    if self.shadowed.insert(name.clone()) {
                        added.push(name.clone());
                    }
                    ok
                }
                Stmt::Assign(_, value) | Stmt::Expr(value) => self.check(value),
                Stmt::Fun { name, value, .. } => {
                    if self.shadowed.insert(name.clone()) {
                        added.push(name.clone());
                    }
                    self.check(value)
                }
            };
            if !ok {
                unbind(added, self.shadowed);
                return false;
            }
        }
        let ok = self.check(tail);
        unbind(added, self.shadowed);
        ok
    }
}

pub(super) fn body_is_pure_specializable(
    e: &Expr,
    cb_params: &HashMap<String, usize>,
    self_target: &SelfTarget<'_>,
    shadowed: &mut HashSet<String>,
) -> bool {
    BodyCheck {
        cb_params,
        self_target,
        shadowed,
    }
    .check(e)
}

fn match_specializable_rt_call<'a>(
    e: &'a Expr,
    cb_params: &HashMap<String, usize>,
    self_target: &SelfTarget<'_>,
    shadowed: &HashSet<String>,
) -> Option<Vec<&'a Expr>> {
    let mut args = Vec::new();
    let mut cur = e;
    while let ExprKind::App {
        func, arg, stage, ..
    } = &cur.kind
    {
        if *stage == Stage::Sync {
            return None;
        }
        if !args.is_empty() && *stage != Stage::Pure {
            return None;
        }
        args.push(&**arg);
        cur = func;
    }
    args.reverse();
    match &cur.kind {
        ExprKind::Local(name)
            if !shadowed.contains(name) && cb_params.get(name) == Some(&args.len()) =>
        {
            Some(args)
        }
        ExprKind::Global { module, name, .. }
            if module == self_target.module
                && name == self_target.name
                && args.len() == self_target.arity =>
        {
            let preserves_cbs = self_target.cb_param_indices.iter().all(|(idx, pname, _)| {
                !shadowed.contains(pname)
                    && matches!(&args[*idx].kind, ExprKind::Local(n) if n == pname)
            });
            preserves_cbs.then_some(args)
        }
        _ => None,
    }
}
