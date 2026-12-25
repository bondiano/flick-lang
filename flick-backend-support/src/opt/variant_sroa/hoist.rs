//! Constant constructor hoisting into deduplicated private module-level values.

use std::collections::HashSet;

use crate::ir::{Expr, ExprKind, Item, ItemKind, Module, Stmt};
use crate::opt::walk::applied;
use flick_ir::{IrType, Rep};

/// Lifts constant tagged constructors (`arity >= 1`, `dicts == 0`, no free type
/// variables) inside repeatable bodies to private module-level constants `$c_<n>`.
pub fn hoist_constants(module: &mut Module, preserve_types: bool) -> bool {
    let existing: HashSet<String> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    let mod_name = module.name.clone();
    let mut hoister = ConstHoister {
        module: &mod_name,
        existing,
        next_id: 0,
        hoisted: Vec::new(),
        preserve_types,
    };

    for item in &mut module.items {
        if !item.allows_optimization() {
            continue;
        }
        match &mut item.kind {
            ItemKind::Value { dicts, body, .. } => {
                hoister.visit(body, !dicts.is_empty());
            }
            ItemKind::Destructure { body, .. } => {
                hoister.visit(body, false);
            }
            ItemKind::Instance { info, methods } => {
                let in_fn = !info.context.is_empty();
                for (_, m) in methods {
                    hoister.visit(m, in_fn);
                }
            }
            ItemKind::Foreign(f) => {
                if let Some(catch) = &mut f.catch {
                    hoister.visit(catch, false);
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }

    if hoister.hoisted.is_empty() {
        return false;
    }

    for (name, body) in hoister.hoisted {
        let span = body.span;
        let ty = preserve_types.then(|| body.ty.clone()).flatten();
        module.items.push(Item {
            kind: ItemKind::Value {
                name,
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty,
                inline: None,
                optimize: None,
                body,
            },
            span,
        });
    }
    true
}

struct ConstHoister<'a> {
    module: &'a str,
    existing: HashSet<String>,
    next_id: usize,
    hoisted: Vec<(String, Expr)>,
    preserve_types: bool,
}

impl ConstHoister<'_> {
    fn visit(&mut self, e: &mut Expr, repeatable: bool) {
        let mut stack = vec![(e, repeatable)];
        let mut children = Vec::new();
        while let Some((cur, repeatable)) = stack.pop() {
            if repeatable && is_hoistable_constant_ctor(cur, self.preserve_types) {
                let name = self.intern(cur);
                let ty = self.preserve_types.then(|| cur.ty.clone()).flatten();
                *cur = Expr::with_ty(
                    ExprKind::Global {
                        module: self.module.to_owned(),
                        name,
                        type_args: Vec::new(),
                    },
                    cur.span,
                    ty,
                );
                continue;
            }
            if !matches!(
                cur.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::Task(_)
                    | ExprKind::Loop { .. }
                    | ExprKind::ControlLoop { .. }
                    | ExprKind::Each { .. }
                    | ExprKind::Generate { .. }
                    | ExprKind::Handle(_)
                    | ExprKind::Block(..)
            ) {
                cur.each_child_mut(&mut |c| children.push((c, repeatable)));
                stack.extend(children.drain(..).rev());
                continue;
            }
            match &mut cur.kind {
                ExprKind::Lambda { body, .. } | ExprKind::Task(body) => {
                    stack.push((body, true));
                }
                ExprKind::Loop { condition, body } => {
                    stack.push((body, true));
                    stack.push((condition, true));
                }
                ExprKind::ControlLoop {
                    condition, body, ..
                } => {
                    stack.push((body, true));
                    if let Some(cond) = condition {
                        stack.push((cond, true));
                    }
                }
                ExprKind::Each {
                    stop, source, body, ..
                } => {
                    stack.push((body, true));
                    stack.push((source, repeatable));
                    if let Some(s) = stop {
                        stack.push((s, repeatable));
                    }
                }
                ExprKind::Generate { limit, body, .. } => {
                    stack.push((body, true));
                    if let Some(lim) = limit {
                        stack.push((lim, repeatable));
                    }
                }
                ExprKind::Handle(h) => {
                    for arm in h.errors.iter_mut().rev() {
                        stack.push((&mut arm.body, repeatable));
                        if let Some(g) = &mut arm.guard {
                            stack.push((g, repeatable));
                        }
                    }
                    if let Some(ret) = &mut h.ret {
                        stack.push((ret, true));
                    }
                    stack.push((&mut h.body, repeatable));
                    for eff in h.effects.iter_mut().rev() {
                        for op in eff.operations.iter_mut().rev() {
                            stack.push((&mut op.function, true));
                        }
                    }
                }
                ExprKind::Block(stmts, tail) => {
                    stack.push((tail, repeatable));
                    for stmt in stmts.iter_mut().rev() {
                        match stmt {
                            Stmt::Fun { value, .. } => stack.push((value, true)),
                            Stmt::Let { value, .. }
                            | Stmt::Var { value, .. }
                            | Stmt::Assign(_, value)
                            | Stmt::Expr(value) => stack.push((value, repeatable)),
                        }
                    }
                }
                _ => unreachable!("checked above"),
            }
        }
    }

    fn intern(&mut self, e: &Expr) -> String {
        if let Some((name, _)) = self
            .hoisted
            .iter()
            .find(|(_, existing)| const_expr_eq(existing, e))
        {
            return name.clone();
        }
        loop {
            let candidate = format!("$c_{}", self.next_id);
            self.next_id += 1;
            if self.existing.insert(candidate.clone()) {
                self.hoisted.push((candidate.clone(), e.clone()));
                return candidate;
            }
        }
    }
}

fn is_hoistable_constant_ctor(e: &Expr, preserve_types: bool) -> bool {
    let Some((con, args)) = applied(e) else {
        return false;
    };
    if con.arity == 0 || con.dicts != 0 || con.rep != Rep::Tagged || args.len() != con.arity {
        return false;
    }
    if preserve_types && expr_has_type_var(e) {
        return false;
    }
    args.into_iter().all(is_const_arg)
}

fn is_const_arg(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) => true,
        ExprKind::Neg(_, inner) => matches!(inner.kind, ExprKind::Lit(_)),
        ExprKind::Con(c) => c.arity == 0 && c.dicts == 0,
        ExprKind::App { .. } => applied(e).is_some_and(|(c, args)| {
            c.dicts == 0 && args.len() == c.arity && args.into_iter().all(is_const_arg)
        }),
        ExprKind::Tuple(items) => items.iter().all(is_const_arg),
        ExprKind::Record(fields) => fields.iter().all(|(_, v)| is_const_arg(v)),
        _ => false,
    }
}

fn expr_has_type_var(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if cur.ty.as_deref().is_some_and(type_has_var) {
            return true;
        }
        if let ExprKind::Con(c) = &cur.kind
            && (c.fields.iter().any(|t| type_has_var(t))
                || c.type_args.iter().any(|t| type_has_var(t)))
        {
            return true;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    false
}

fn type_has_var(ty: &IrType) -> bool {
    if let IrType::Var(_) = ty {
        true
    } else {
        let mut found = false;
        ty.each_child(&mut |c| found |= type_has_var(c));
        found
    }
}

fn const_expr_eq(a: &Expr, b: &Expr) -> bool {
    if a.ty != b.ty {
        return false;
    }
    match (&a.kind, &b.kind) {
        (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
        (ExprKind::Neg(nx, x), ExprKind::Neg(ny, y)) => nx == ny && const_expr_eq(x, y),
        (ExprKind::Con(x), ExprKind::Con(y)) => x == y,
        (
            ExprKind::App {
                func: fx,
                arg: ax,
                stage: sx,
                arg_first: afx,
            },
            ExprKind::App {
                func: fy,
                arg: ay,
                stage: sy,
                arg_first: afy,
            },
        ) => sx == sy && afx == afy && const_expr_eq(fx, fy) && const_expr_eq(ax, ay),
        (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| const_expr_eq(x, y))
        }
        (ExprKind::Record(xs), ExprKind::Record(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((kx, vx), (ky, vy))| kx == ky && const_expr_eq(vx, vy))
        }
        _ => false,
    }
}
