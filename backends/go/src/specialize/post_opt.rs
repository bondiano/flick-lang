//! Fast post-specialization simplifier for newly materialized `$s_`/`$m_`
//! definitions in built-in modules (`#1049`, `#1781`).
//!
//! Runs directly on the `staged` specialized definitions in `O(|staged|)` time
//! without rescanning untouched program modules: inlines small specialized
//! combinator wrappers (`Result.bind$s_`, `Result.map_err$s_`,
//! `Optic.replace_result$s_`) and tiny `$s_` helpers (`Option.with_default$s_`,
//! etc.) across built-in callers (including hot non-`$s_` callers like
//! `Fln.Fast`), beta-reduces callback lambdas, and fuses `Match`-of-`Match`
//! and `Match`-of-constructor trees.

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, InlineHint, Item, ItemKind, Param, Pat, Span, Stage, TypeRef};

use super::one_module::home;
use super::post_opt_fuse::{alpha_instantiate, is_renamable_expr};
use super::post_opt_walk::rewrite_expr;

const MAX_CALLEE_NODES: usize = 28;
const MAX_CALLER_NODES: usize = 128;
const MAX_TINY_CALLER_NODES: usize = 4096;
const ALWAYS_INLINE_NODES: usize = 8;
const MAX_TINY_INLINES_PER_CALLER: usize = 64;

pub(super) struct Callee {
    pub(super) params: Vec<Param>,
    pub(super) body: Expr,
    pub(super) nodes: usize,
}

pub(super) struct RewriteEnv<'a> {
    pub(super) callees: &'a BTreeMap<(String, String), Callee>,
    pub(super) self_key: &'a (String, String),
    pub(super) in_scrutinee: bool,
    pub(super) tiny_only: bool,
    pub(super) local_lambdas: BTreeMap<String, Expr>,
}

impl RewriteEnv<'_> {
    pub(super) fn sub(&self) -> Self {
        Self {
            callees: self.callees,
            self_key: self.self_key,
            in_scrutinee: false,
            tiny_only: self.tiny_only,
            local_lambdas: self.local_lambdas.clone(),
        }
    }

    pub(super) fn clone_env(&self) -> Self {
        Self {
            callees: self.callees,
            self_key: self.self_key,
            in_scrutinee: self.in_scrutinee,
            tiny_only: self.tiny_only,
            local_lambdas: self.local_lambdas.clone(),
        }
    }

    pub(super) fn with_lambdas(
        &self,
        in_scrutinee: bool,
        local_lambdas: BTreeMap<String, Expr>,
    ) -> Self {
        Self {
            callees: self.callees,
            self_key: self.self_key,
            in_scrutinee,
            tiny_only: self.tiny_only,
            local_lambdas,
        }
    }
}

pub(super) struct RewriteState {
    pub(super) counter: u32,
    pub(super) inline_budget: usize,
}

fn is_irrefutable_pat(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::Tuple(xs) => xs.iter().all(is_irrefutable_pat),
        Pat::Record(fs) => fs.iter().all(|(_, p)| is_irrefutable_pat(p)),
        _ => false,
    }
}

/// Simplifies the functions of built-in modules among `staged`, the items of
/// `module` with their names. `is_own` tells the modules of the program.
pub(super) fn simplify_staged(
    staged: &mut [(String, Item)],
    module: &str,
    is_own: &dyn Fn(&str) -> bool,
) {
    // of each item, so that its names tell nothing of the others
    let mut counters = vec![0; staged.len()];
    for _round in 0..2 {
        // also without any: what becomes of an item does not tell of the others
        let callees = collect_callees(staged, module, is_own);
        let has_tiny = callees.values().any(|c| c.nodes <= ALWAYS_INLINE_NODES);
        for ((name, item), counter) in staged.iter_mut().zip(&mut counters) {
            if is_own(home(module, name))
                || matches!(
                    item.optimize_mode(),
                    Some(flick_ir::OptimizeMode::None | flick_ir::OptimizeMode::Size)
                )
            {
                continue;
            }
            let ItemKind::Value { body, .. } = &mut item.kind else {
                continue;
            };
            let nodes = count_nodes(body, MAX_TINY_CALLER_NODES);
            let tiny_only = if nodes <= MAX_CALLER_NODES {
                false
            } else if has_tiny
                && nodes <= MAX_TINY_CALLER_NODES
                && mentions_tiny_callee(body, &callees)
            {
                true
            } else {
                continue;
            };
            let mut state = RewriteState {
                counter: *counter,
                inline_budget: if tiny_only {
                    MAX_TINY_INLINES_PER_CALLER
                } else {
                    usize::MAX
                },
            };
            let cur_key = (module.to_owned(), name.clone());
            let env = RewriteEnv {
                callees: &callees,
                self_key: &cur_key,
                in_scrutinee: false,
                tiny_only,
                local_lambdas: BTreeMap::new(),
            };
            *body = rewrite_expr(body, &env, &mut state);
            *counter = state.counter;
        }
    }
}

fn collect_callees(
    staged: &[(String, Item)],
    module: &str,
    is_own: &dyn Fn(&str) -> bool,
) -> BTreeMap<(String, String), Callee> {
    let mut map = BTreeMap::new();
    for (n, item) in staged {
        if is_own(home(module, n)) || !n.contains("$s_") {
            continue;
        }
        let ItemKind::Value {
            dicts,
            inline,
            body,
            ..
        } = &item.kind
        else {
            continue;
        };
        if !item.allows_optimization() || !dicts.is_empty() || *inline == Some(InlineHint::Never) {
            continue;
        }
        let ExprKind::Lambda {
            params,
            body: inner,
        } = &body.kind
        else {
            continue;
        };
        if params.is_empty()
            || !params
                .iter()
                .all(|p| p.stage == Stage::Pure && matches!(p.pat, Pat::Bind(_) | Pat::Wild))
        {
            continue;
        }
        let nodes = count_nodes(inner, MAX_CALLEE_NODES);
        if nodes > MAX_CALLEE_NODES
            || !is_renamable_expr(inner)
            || mentions_global(inner, module, n)
        {
            continue;
        }
        map.insert(
            (module.to_owned(), n.clone()),
            Callee {
                params: params.clone(),
                body: (**inner).clone(),
                nodes,
            },
        );
    }
    map
}

fn count_nodes(root: &Expr, limit: usize) -> usize {
    let mut total = 0;
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        total += 1;
        if total > limit {
            return total;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    total
}

fn mentions_tiny_callee(root: &Expr, callees: &BTreeMap<(String, String), Callee>) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if let ExprKind::Global { module, name, .. } = &e.kind
            && callees
                .get(&(module.clone(), name.clone()))
                .is_some_and(|c| c.nodes <= ALWAYS_INLINE_NODES)
        {
            return true;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    false
}

fn mentions_global(root: &Expr, target_m: &str, target_n: &str) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if let ExprKind::Global { module, name, .. } = &e.kind
            && module == target_m
            && name == target_n
        {
            return true;
        }
        e.each_child(&mut |c| stack.push(c));
    }
    false
}

pub(super) fn rewrite_app(e: &Expr, env: &RewriteEnv<'_>, state: &mut RewriteState) -> Expr {
    let sub_env = env.sub();
    let mut cur = e;
    let mut piped_first: Option<Expr> = None;
    if let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        arg_first: true,
    } = &e.kind
    {
        piped_first = Some(rewrite_expr(arg, &sub_env, state));
        cur = func;
    }
    let (head, raw_args) = cur.spine();
    if raw_args.iter().all(|(_, s)| *s == Stage::Pure) {
        let rw_head = rewrite_expr(head, &sub_env, state);
        let rw_args: Vec<Expr> = raw_args
            .iter()
            .map(|(a, _)| rewrite_expr(a, &sub_env, state))
            .collect();
        if let Some(inlined) = try_inline_or_beta(
            &rw_head,
            &rw_args,
            piped_first.as_ref(),
            env,
            (e.span, e.ty.clone()),
            state,
        ) {
            let empty = BTreeMap::new();
            let local_env = RewriteEnv {
                callees: &empty,
                self_key: env.self_key,
                in_scrutinee: env.in_scrutinee,
                tiny_only: env.tiny_only,
                local_lambdas: env.local_lambdas.clone(),
            };
            return rewrite_expr(&inlined, &local_env, state);
        }
        return rebuild_pure_app(rw_head, rw_args, piped_first, e.span, e.ty.clone());
    }
    let ExprKind::App {
        func,
        arg,
        stage,
        arg_first,
    } = &e.kind
    else {
        unreachable!()
    };
    Expr {
        kind: ExprKind::App {
            func: Box::new(rewrite_expr(func, &sub_env, state)),
            arg: Box::new(rewrite_expr(arg, &sub_env, state)),
            stage: *stage,
            arg_first: *arg_first,
        },
        span: e.span,
        ty: e.ty.clone(),
    }
}

fn try_inline_or_beta(
    head: &Expr,
    args: &[Expr],
    piped: Option<&Expr>,
    env: &RewriteEnv<'_>,
    (span, ty): (Span, Option<TypeRef>),
    state: &mut RewriteState,
) -> Option<Expr> {
    let total = args.len() + usize::from(piped.is_some());
    let resolved_head = match &head.kind {
        ExprKind::Local(n) => env.local_lambdas.get(n).unwrap_or(head),
        _ => head,
    };
    if let ExprKind::Lambda { params, body } = &resolved_head.kind
        && params.len() == total
        && params
            .iter()
            .all(|p| p.stage == Stage::Pure && is_irrefutable_pat(&p.pat))
    {
        return Some(alpha_instantiate(
            params,
            body,
            args,
            piped,
            span,
            ty,
            &mut state.counter,
        ));
    }
    if state.inline_budget == 0 {
        return None;
    }
    let ExprKind::Global { module, name, .. } = &head.kind else {
        return None;
    };
    if module == &env.self_key.0 && name == &env.self_key.1 {
        return None;
    }
    let callee = env.callees.get(&(module.clone(), name.clone()))?;
    if callee.params.len() != total {
        return None;
    }
    if env.tiny_only && callee.nodes > ALWAYS_INLINE_NODES {
        return None;
    }
    let has_lambda_arg = args
        .iter()
        .any(|a| matches!(a.kind, ExprKind::Lambda { .. }))
        || piped.is_some_and(|p| matches!(p.kind, ExprKind::Lambda { .. }));
    if callee.nodes > ALWAYS_INLINE_NODES && !has_lambda_arg && !env.in_scrutinee {
        return None;
    }
    state.inline_budget = state.inline_budget.saturating_sub(1);
    Some(alpha_instantiate(
        &callee.params,
        &callee.body,
        args,
        piped,
        span,
        ty,
        &mut state.counter,
    ))
}

fn rebuild_pure_app(
    head: Expr,
    args: Vec<Expr>,
    piped: Option<Expr>,
    span: Span,
    ty: Option<TypeRef>,
) -> Expr {
    let total = args.len() + usize::from(piped.is_some());
    let mut cur = head;
    let mut idx = 0;
    for arg in args {
        idx += 1;
        cur = Expr {
            kind: ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            ty: (idx == total).then(|| ty.clone()).flatten(),
        };
    }
    if let Some(p) = piped {
        cur = Expr {
            kind: ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(p),
                stage: Stage::Pure,
                arg_first: true,
            },
            span,
            ty,
        };
    }
    cur
}

#[cfg(test)]
mod tests {
    use flick_ir::FileId;

    use super::*;

    fn ex(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::new(FileId::new(0), 0, 0))
    }

    /// `name x = body` of the built-in module `Option`.
    fn staged(name: &str, inline: Option<InlineHint>, body: ExprKind) -> (String, Item) {
        let param = Param {
            pat: Pat::Bind("x".into()),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        };
        let kind = ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline,
            optimize: None,
            body: ex(ExprKind::Lambda {
                params: vec![param],
                body: Box::new(ex(body)),
            }),
        };
        let span = Span::new(FileId::new(0), 0, 0);
        (name.into(), Item { kind, span })
    }

    /// Whether `caller` still calls `held$s_1` of this hint.
    fn stays_a_call(inline: Option<InlineHint>) -> bool {
        let callee = ExprKind::Global {
            module: "Option".into(),
            name: "held$s_1".into(),
            type_args: Vec::new(),
        };
        let call = ExprKind::App {
            func: Box::new(ex(callee)),
            arg: Box::new(ex(ExprKind::Local("x".into()))),
            stage: Stage::Pure,
            arg_first: false,
        };
        let mut items = [
            staged("held$s_1", inline, ExprKind::Local("x".into())),
            staged("caller$s_1", None, call),
        ];
        simplify_staged(&mut items, "Option", &|_| false);
        format!("{:?}", items[1].1).contains("held$s_1")
    }

    #[test]
    fn a_specialized_copy_never_to_inline_stays_a_call() {
        assert!(!stays_a_call(None));
        assert!(stays_a_call(Some(InlineHint::Never)));
    }

    #[test]
    fn what_becomes_of_a_copy_does_not_tell_of_the_others() {
        let param = Param {
            pat: Pat::Bind("y".into()),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        };
        let same = ExprKind::Lambda {
            params: vec![param],
            body: Box::new(ex(ExprKind::Local("y".into()))),
        };
        let call = ExprKind::App {
            func: Box::new(ex(same)),
            arg: Box::new(ex(ExprKind::Local("x".into()))),
            stage: Stage::Pure,
            arg_first: false,
        };
        let caller = staged("caller$s_1", Some(InlineHint::Never), call);
        let held = staged("held$s_1", None, ExprKind::Local("x".into()));
        let (mut alone, mut beside) = ([caller.clone()], [caller.clone(), held]);
        simplify_staged(&mut alone, "Option", &|_| false);
        simplify_staged(&mut beside, "Option", &|_| false);
        assert_ne!(alone[0], caller);
        assert_eq!(alone[0], beside[0]);
    }
}
