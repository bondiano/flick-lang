//! Normalize immutable continuation aliases and beta-reduce their known callers
//! before assigning the loop completion protocol. Evaluation stays left to right.
use std::collections::{HashMap, HashSet, VecDeque};

use super::Tr;
use crate::syntax::Path;
use flick_core::{
    ir::{self, ExprKind, Pat, Stmt},
    opt,
    source::Span,
};

impl Tr<'_> {
    pub(super) fn normalize_resumptions(&mut self, body: &ir::Expr, id: &str) -> ir::Expr {
        let roots = self
            .resumptions
            .iter()
            .filter(|(_, target)| target == id)
            .map(|(name, _)| name.clone())
            .collect();
        Normalize {
            tr: self,
            roots,
            aliases: HashMap::new(),
            active: Vec::new(),
        }
        .expr(body)
    }
}

struct Normalize<'a, 'b> {
    tr: &'a mut Tr<'b>,
    roots: HashSet<String>,
    aliases: HashMap<String, ir::Expr>,
    active: Vec<Path>,
}

struct ResolvedCallee {
    keys: Vec<Path>,
    prefix_args: Vec<ir::Expr>,
    function: ir::Expr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Active {
    Ignore,
    Reject,
}

fn mentions(e: &ir::Expr, roots: &HashSet<String>) -> bool {
    if matches!(&e.kind, ExprKind::Local(n) if roots.contains(n)) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= mentions(c, roots));
    found
}

impl Normalize<'_, '_> {
    fn resolve_callee(
        &self,
        mut cur: &ir::Expr,
        visited: &mut HashSet<Path>,
        active: Active,
    ) -> Option<ResolvedCallee> {
        while let ExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        match &cur.kind {
            ExprKind::Lambda { .. } => Some(ResolvedCallee {
                keys: Vec::new(),
                prefix_args: Vec::new(),
                function: cur.clone(),
            }),
            ExprKind::Global { module, name, .. } => {
                let key = Path::new(module, name);
                if (active == Active::Reject && self.active.contains(&key))
                    || !visited.insert(key.clone())
                {
                    return None;
                }
                let resolved = self
                    .tr
                    .functions
                    .get(&key)
                    .and_then(|body| self.resolve_callee(body, visited, active));
                visited.remove(&key);
                let mut resolved = resolved?;
                resolved.keys.push(key);
                Some(resolved)
            }
            ExprKind::App { .. } => {
                let mut head = cur;
                let mut own_args = Vec::new();
                while let ExprKind::App {
                    func,
                    arg,
                    stage: ir::Stage::Pure,
                    ..
                } = &head.kind
                {
                    if !self.value_visited(arg, visited) {
                        return None;
                    }
                    own_args.push((**arg).clone());
                    head = func;
                    while let ExprKind::Lift(inner, _) = &head.kind {
                        head = inner;
                    }
                }
                if own_args.is_empty() {
                    return None;
                }
                own_args.reverse();
                let mut resolved = self.resolve_callee(head, visited, active)?;
                let ExprKind::Lambda { params, .. } = &resolved.function.kind else {
                    return None;
                };
                if resolved.prefix_args.len() + own_args.len() >= params.len() {
                    return None;
                }
                resolved.prefix_args.extend(own_args);
                Some(resolved)
            }
            _ => None,
        }
    }

    /// A strict prefix of a known lambda only constructs a closure. Merely
    /// being pure is insufficient: a full application can diverge or die.
    fn value(&self, e: &ir::Expr) -> bool {
        self.value_visited(e, &mut HashSet::new())
    }

    fn value_visited(&self, e: &ir::Expr, visited: &mut HashSet<Path>) -> bool {
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Local(_)
            | ExprKind::Global { .. }
            | ExprKind::Con(_)
            | ExprKind::ServiceTag(_)
            | ExprKind::Lambda { .. }
            | ExprKind::Task(_) => true,
            ExprKind::Neg(_, inner) => matches!(inner.kind, ExprKind::Lit(_)),
            ExprKind::Abstract(_, inner) | ExprKind::Lift(inner, _) | ExprKind::Dicts(inner, _) => {
                self.value_visited(inner, visited)
            }
            ExprKind::Tuple(items) | ExprKind::List(items) => {
                items.iter().all(|item| self.value_visited(item, visited))
            }
            ExprKind::Record(fields) | ExprKind::Dictionary(fields) => fields
                .iter()
                .all(|(_, field)| self.value_visited(field, visited)),
            ExprKind::App { .. } => {
                let mut head = e;
                let mut count = 0;
                while let ExprKind::App {
                    func,
                    arg,
                    stage: ir::Stage::Pure,
                    ..
                } = &head.kind
                {
                    if !self.value_visited(arg, visited) {
                        return false;
                    }
                    count += 1;
                    head = func;
                    while let ExprKind::Lift(inner, _) = &head.kind {
                        head = inner;
                    }
                }
                if count == 0 {
                    return false;
                }
                let mut inner = head;
                while let ExprKind::Lift(x, _) | ExprKind::Dicts(x, _) = &inner.kind {
                    inner = x;
                }
                if let ExprKind::Con(c) = &inner.kind {
                    return count <= c.arity;
                }
                let Some(resolved) = self.resolve_callee(head, visited, Active::Ignore) else {
                    return false;
                };
                matches!(
                    &resolved.function.kind,
                    ExprKind::Lambda { params, .. } if resolved.prefix_args.len() + count < params.len()
                )
            }
            _ => false,
        }
    }

    fn value_tail(&self, e: &ir::Expr) -> bool {
        if let ExprKind::Block(_, tail) = &e.kind {
            return self.value_tail(tail);
        }
        self.value(e)
    }

    fn has_block_head(e: &ir::Expr) -> bool {
        let mut cur = e;
        while let ExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        matches!(cur.kind, ExprKind::Block(..))
    }

    fn peel_block(e: ir::Expr, lifted: &mut Vec<Stmt>) -> ir::Expr {
        let (kind, span, ty) = e.into_parts();
        match kind {
            ExprKind::Block(stmts, tail) => {
                lifted.extend(stmts);
                Self::peel_block(*tail, lifted)
            }
            ExprKind::Lift(inner, lift) if Self::has_block_head(&inner) => {
                let inner = Self::peel_block(*inner, lifted);
                ir::Expr::with_ty(ExprKind::Lift(Box::new(inner), lift), span, ty)
            }
            other => ir::Expr::with_ty(other, span, ty),
        }
    }

    fn lift_spine_blocks(&mut self, e: ir::Expr) -> ir::Expr {
        let (kind, span, ty) = e.into_parts();
        let ExprKind::App {
            func,
            mut arg,
            stage,
            mut arg_first,
        } = kind
        else {
            return ir::Expr::with_ty(kind, span, ty);
        };
        let func = self.lift_spine_blocks(*func);
        if !Self::has_block_head(&func) {
            return ir::Expr::with_ty(
                ExprKind::App {
                    func: Box::new(func),
                    arg,
                    stage,
                    arg_first,
                },
                span,
                ty,
            );
        }
        let mut lifted = Vec::new();
        if arg_first {
            if !self.value(&arg) {
                let name = self.tr.fresh("resume_arg").to_string();
                let arg_span = arg.span;
                let value = *arg;
                *arg = ir::Expr::new(ExprKind::Local(name.clone()), arg_span);
                lifted.push(Stmt::let_bind(Pat::Bind(name), value));
            }
            arg_first = false;
        }
        let func = Self::peel_block(func, &mut lifted);
        let app = ir::Expr::with_ty(
            ExprKind::App {
                func: Box::new(func),
                arg,
                stage,
                arg_first,
            },
            span,
            ty.clone(),
        );
        ir::Expr::with_ty(ExprKind::Block(lifted, Box::new(app)), span, ty)
    }

    fn expr(&mut self, e: &ir::Expr) -> ir::Expr {
        if let ExprKind::Local(n) = &e.kind
            && let Some(alias) = self.aliases.get(n)
        {
            return alias.clone();
        }
        if let ExprKind::Block(stmts, tail) = &e.kind {
            return self.block(stmts, tail, e.span);
        }
        let mut out = e.clone();
        out.each_child_mut(&mut |c| *c = self.expr(c));
        if matches!(out.kind, ExprKind::App { .. }) && mentions(&out, &self.roots) {
            out = self.lift_spine_blocks(out);
            let mut lifted = Vec::new();
            while matches!(out.kind, ExprKind::Block(..)) {
                let ExprKind::Block(stmts, tail) = out.into_kind() else {
                    unreachable!()
                };
                lifted.extend(stmts);
                out = *tail;
            }
            if matches!(out.kind, ExprKind::App { .. })
                && mentions(&out, &self.roots)
                && let Some(inlined) = self.application(&out)
            {
                out = inlined;
            }
            if !lifted.is_empty() {
                while matches!(out.kind, ExprKind::Block(..)) {
                    let ExprKind::Block(stmts, tail) = out.into_kind() else {
                        unreachable!()
                    };
                    lifted.extend(stmts);
                    out = *tail;
                }
                let ty = out.ty.clone();
                out = ir::Expr::with_ty(ExprKind::Block(lifted, Box::new(out)), e.span, ty);
            }
        }
        out
    }

    fn block(&mut self, stmts: &[Stmt], tail: &ir::Expr, span: Span) -> ir::Expr {
        let saved = self.aliases.clone();
        let mut out = Vec::new();
        for stmt in stmts {
            if let Stmt::Fun {
                name,
                rec: false,
                dicts,
                value,
                ..
            } = stmt
                && dicts.is_empty()
                && matches!(value.kind, ExprKind::Lambda { .. })
            {
                let value = self.expr(value);
                self.aliases.insert(name.clone(), value);
                continue;
            }
            if let Stmt::Let {
                pat: p,
                binder_types,
                value: e,
            } = stmt
            {
                let mut e = self.expr(e);
                if let Pat::Bind(name) = p
                    && self.value_tail(&e)
                {
                    while matches!(e.kind, ExprKind::Block(..)) {
                        let ExprKind::Block(stmts, tail) = e.into_kind() else {
                            unreachable!()
                        };
                        out.extend(stmts);
                        e = *tail;
                    }
                    self.aliases.insert(name.clone(), e);
                } else {
                    let mut bound = Vec::new();
                    p.binders(&mut bound);
                    for name in bound {
                        self.aliases.remove(name);
                    }
                    out.push(Stmt::Let {
                        pat: p.clone(),
                        binder_types: binder_types.clone(),
                        value: e,
                    });
                }
            } else {
                let mut stmt = stmt.clone();
                let e = match &mut stmt {
                    Stmt::Let { value: e, .. }
                    | Stmt::Var { value: e, .. }
                    | Stmt::Assign(_, e)
                    | Stmt::Expr(e)
                    | Stmt::Fun { value: e, .. } => e,
                };
                *e = self.expr(e);
                out.push(stmt);
            }
        }
        let tail = self.expr(tail);
        self.aliases = saved;
        if out.is_empty() {
            tail
        } else {
            ir::Expr::new(ExprKind::Block(out, Box::new(tail)), span)
        }
    }

    fn application(&mut self, e: &ir::Expr) -> Option<ir::Expr> {
        let (head, call_args) = peel_call_args(e);
        let mut visited = HashSet::new();
        let resolved = self.resolve_callee(head, &mut visited, Active::Reject)?;
        let mut function = resolved.function;
        let param_count = match &function.kind {
            ExprKind::Lambda { params, .. } => params.len(),
            _ => return None,
        };
        let needed = param_count.checked_sub(resolved.prefix_args.len())?;
        if needed == 0 || call_args.len() < needed {
            return None;
        }
        let suffix = self.tr.fresh("resume_inline").to_string();
        opt::rename(&mut function, &suffix);
        let mut args: Vec<_> = resolved
            .prefix_args
            .into_iter()
            .map(|mut arg| {
                let arg_suffix = self.tr.fresh("resume_inline").to_string();
                opt::rename(&mut arg, &arg_suffix);
                (Some(arg), false)
            })
            .collect();
        let ExprKind::Lambda { params, body } = function.into_kind() else {
            unreachable!()
        };
        let mut rest_call_args = call_args.into_iter();
        let mut consumed_span = e.span;
        let mut consumed_ty = e.ty.clone();
        for _ in 0..needed {
            let call_arg = rest_call_args
                .next()
                .expect("call_args has at least `needed` arguments");
            consumed_span = call_arg.span;
            consumed_ty = call_arg.ty;
            args.push((Some(call_arg.arg), call_arg.arg_first));
        }
        let names: Vec<_> = args
            .iter()
            .map(|_| self.tr.fresh("resume_arg").to_string())
            .collect();
        let mut order = VecDeque::new();
        for (i, (_, first)) in args.iter().enumerate() {
            if *first {
                order.push_front(i);
            } else {
                order.push_back(i);
            }
        }
        let mut captured: Vec<_> = order
            .into_iter()
            .map(|i| {
                let value = args[i]
                    .0
                    .take()
                    .expect("each argument index appears once in order");
                Stmt::let_bind(Pat::Bind(names[i].clone()), value)
            })
            .collect();
        captured.extend(params.into_iter().zip(names).map(|(param, name)| {
            Stmt::let_bind(
                param.pat,
                ir::Expr::new(ExprKind::Local(name), consumed_span),
            )
        }));
        let mut expanded =
            ir::Expr::with_ty(ExprKind::Block(captured, body), consumed_span, consumed_ty);
        for extra in rest_call_args {
            expanded = ir::Expr::with_ty(
                ExprKind::App {
                    func: Box::new(expanded),
                    arg: Box::new(extra.arg),
                    stage: extra.stage,
                    arg_first: extra.arg_first,
                },
                extra.span,
                extra.ty,
            );
        }
        let mark = self.active.len();
        self.active.extend(resolved.keys);
        let result = self.expr(&expanded);
        self.active.truncate(mark);
        Some(result)
    }
}

struct CallArg {
    arg: ir::Expr,
    stage: ir::Stage,
    arg_first: bool,
    span: Span,
    ty: Option<ir::TypeRef>,
}

fn peel_call_args(mut head: &ir::Expr) -> (&ir::Expr, Vec<CallArg>) {
    let mut call_args = Vec::new();
    loop {
        while let ExprKind::Lift(inner, _) = &head.kind {
            head = inner;
        }
        if let ExprKind::App {
            func,
            arg,
            stage,
            arg_first,
        } = &head.kind
        {
            call_args.push(CallArg {
                arg: (**arg).clone(),
                stage: *stage,
                arg_first: *arg_first,
                span: head.span,
                ty: head.ty.clone(),
            });
            head = func;
        } else {
            break;
        }
    }
    call_args.reverse();
    (head, call_args)
}

#[cfg(test)]
#[path = "resumptions_tests.rs"]
mod tests;
