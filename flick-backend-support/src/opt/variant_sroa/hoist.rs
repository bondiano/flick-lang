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
        if repeatable && is_hoistable_constant_ctor(e, self.preserve_types) {
            let name = self.intern(e);
            let ty = self.preserve_types.then(|| e.ty.clone()).flatten();
            *e = Expr::with_ty(
                ExprKind::Global {
                    module: self.module.to_owned(),
                    name,
                    type_args: Vec::new(),
                },
                e.span,
                ty,
            );
            return;
        }
        match &mut e.kind {
            ExprKind::Lambda { body, .. } | ExprKind::Task(body) => {
                self.visit(body, true);
            }
            ExprKind::Loop { condition, body } => {
                self.visit(condition, true);
                self.visit(body, true);
            }
            ExprKind::ControlLoop {
                condition, body, ..
            } => {
                if let Some(cond) = condition {
                    self.visit(cond, true);
                }
                self.visit(body, true);
            }
            ExprKind::Each {
                stop, source, body, ..
            } => {
                if let Some(s) = stop {
                    self.visit(s, repeatable);
                }
                self.visit(source, repeatable);
                self.visit(body, true);
            }
            ExprKind::Generate { limit, body, .. } => {
                if let Some(lim) = limit {
                    self.visit(lim, repeatable);
                }
                self.visit(body, true);
            }
            ExprKind::Handle(h) => {
                for eff in &mut h.effects {
                    for op in &mut eff.operations {
                        self.visit(&mut op.function, true);
                    }
                }
                self.visit(&mut h.body, repeatable);
                if let Some(ret) = &mut h.ret {
                    self.visit(ret, true);
                }
                for arm in &mut h.errors {
                    if let Some(g) = &mut arm.guard {
                        self.visit(g, repeatable);
                    }
                    self.visit(&mut arm.body, repeatable);
                }
            }
            ExprKind::Block(stmts, tail) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Fun { value, .. } => self.visit(value, true),
                        Stmt::Let { value, .. }
                        | Stmt::Var { value, .. }
                        | Stmt::Assign(_, value)
                        | Stmt::Expr(value) => self.visit(value, repeatable),
                    }
                }
                self.visit(tail, repeatable);
            }
            _ => {
                e.each_child_mut(&mut |c| self.visit(c, repeatable));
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
    if e.ty.as_deref().is_some_and(type_has_var) {
        return true;
    }
    if let ExprKind::Con(c) = &e.kind
        && (c.fields.iter().any(|t| type_has_var(t)) || c.type_args.iter().any(|t| type_has_var(t)))
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= expr_has_type_var(c));
    found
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
