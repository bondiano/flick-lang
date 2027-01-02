//! Iterative `PartialEq` for [`Expr`] and [`ExprKind`].
//!
//! Derived `PartialEq` recurses once per expression level, which overflows
//! small host or Wasm stacks on deep release-inlined chains.

use crate::{Arm, Expr, ExprKind, Handler, Stmt};

fn stmt_shell_eq(a: &Stmt, b: &Stmt) -> bool {
    match (a, b) {
        (
            Stmt::Let {
                pat: p1,
                binder_types: bt1,
                ..
            },
            Stmt::Let {
                pat: p2,
                binder_types: bt2,
                ..
            },
        ) => p1 == p2 && bt1 == bt2,
        (
            Stmt::Var {
                name: n1, ty: t1, ..
            },
            Stmt::Var {
                name: n2, ty: t2, ..
            },
        ) => n1 == n2 && t1 == t2,
        (Stmt::Assign(n1, _), Stmt::Assign(n2, _)) => n1 == n2,
        (
            Stmt::Fun {
                name: n1,
                rec: r1,
                type_params: tp1,
                dicts: d1,
                dict_constraints: dc1,
                ty: t1,
                ..
            },
            Stmt::Fun {
                name: n2,
                rec: r2,
                type_params: tp2,
                dicts: d2,
                dict_constraints: dc2,
                ty: t2,
                ..
            },
        ) => n1 == n2 && r1 == r2 && tp1 == tp2 && d1 == d2 && dc1 == dc2 && t1 == t2,
        (Stmt::Expr(_), Stmt::Expr(_)) => true,
        _ => false,
    }
}

fn arm_shell_eq(a: &Arm, b: &Arm) -> bool {
    a.pat == b.pat && a.binder_types == b.binder_types && a.guard.is_some() == b.guard.is_some()
}

fn handler_shell_eq(a: &Handler, b: &Handler) -> bool {
    a.ret.is_some() == b.ret.is_some()
        && a.effects.len() == b.effects.len()
        && a.effects.iter().zip(&b.effects).all(|(e1, e2)| {
            e1.effect == e2.effect
                && e1.record == e2.record
                && e1.operations.len() == e2.operations.len()
                && e1.operations.iter().zip(&e2.operations).all(|(o1, o2)| {
                    o1.name == o2.name
                        && o1.class == o2.class
                        && o1.dicts == o2.dicts
                        && o1.arity == o2.arity
                        && o1.covers == o2.covers
                })
        })
        && a.errors.len() == b.errors.len()
        && a.errors
            .iter()
            .zip(&b.errors)
            .all(|(x, y)| arm_shell_eq(x, y))
}

#[allow(clippy::too_many_lines, reason = "exhaustive ExprKind shell equality")]
fn kind_shell_eq(a: &ExprKind, b: &ExprKind) -> bool {
    match (a, b) {
        (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
        (ExprKind::Local(x), ExprKind::Local(y))
        | (ExprKind::Var(x), ExprKind::Var(y))
        | (ExprKind::ServiceTag(x), ExprKind::ServiceTag(y))
        | (ExprKind::Label(x), ExprKind::Label(y))
        | (ExprKind::Within(x, _), ExprKind::Within(y, _)) => x == y,
        (
            ExprKind::Global {
                module: m1,
                name: n1,
                type_args: ta1,
            },
            ExprKind::Global {
                module: m2,
                name: n2,
                type_args: ta2,
            },
        ) => m1 == m2 && n1 == n2 && ta1 == ta2,
        (
            ExprKind::Method {
                dict: d1,
                name: n1,
                type_args: ta1,
            },
            ExprKind::Method {
                dict: d2,
                name: n2,
                type_args: ta2,
            },
        ) => d1 == d2 && n1 == n2 && ta1 == ta2,
        (ExprKind::Con(x), ExprKind::Con(y)) => x == y,
        (
            ExprKind::Perform {
                effect: e1,
                op: o1,
                stages: s1,
            },
            ExprKind::Perform {
                effect: e2,
                op: o2,
                stages: s2,
            },
        ) => e1 == e2 && o1 == o2 && s1 == s2,
        (ExprKind::ReadOwnerEvidence, ExprKind::ReadOwnerEvidence)
        | (ExprKind::Yield(_), ExprKind::Yield(_))
        | (ExprKind::Loop { .. }, ExprKind::Loop { .. })
        | (ExprKind::If(..), ExprKind::If(..))
        | (ExprKind::RecordOverlay(..), ExprKind::RecordOverlay(..))
        | (ExprKind::Not(_), ExprKind::Not(_))
        | (ExprKind::Unwrap(_), ExprKind::Unwrap(_))
        | (ExprKind::Ignore(_), ExprKind::Ignore(_))
        | (ExprKind::Await(_), ExprKind::Await(_))
        | (ExprKind::Task(_), ExprKind::Task(_))
        | (ExprKind::WithOwnerEvidence(..), ExprKind::WithOwnerEvidence(..)) => true,
        (
            ExprKind::Generate {
                strict: st1,
                sync: sy1,
                limit: l1,
                ..
            },
            ExprKind::Generate {
                strict: st2,
                sync: sy2,
                limit: l2,
                ..
            },
        ) => st1 == st2 && sy1 == sy2 && l1.is_some() == l2.is_some(),
        (
            ExprKind::Each {
                stop: s1,
                pat: p1,
                binder_types: bt1,
                ..
            },
            ExprKind::Each {
                stop: s2,
                pat: p2,
                binder_types: bt2,
                ..
            },
        ) => s1.is_some() == s2.is_some() && p1 == p2 && bt1 == bt2,
        (
            ExprKind::ControlLoop {
                id: i1,
                condition: c1,
                iterable: it1,
                ..
            },
            ExprKind::ControlLoop {
                id: i2,
                condition: c2,
                iterable: it2,
                ..
            },
        ) => i1 == i2 && c1.is_some() == c2.is_some() && it1 == it2,
        (ExprKind::LoopExit { id: i1, value: v1 }, ExprKind::LoopExit { id: i2, value: v2 }) => {
            i1 == i2 && v1.is_some() == v2.is_some()
        }
        (ExprKind::Dicts(_, d1), ExprKind::Dicts(_, d2)) => d1 == d2,
        (ExprKind::Abstract(n1, _), ExprKind::Abstract(n2, _)) => n1 == n2,
        (
            ExprKind::App {
                stage: s1,
                arg_first: af1,
                ..
            },
            ExprKind::App {
                stage: s2,
                arg_first: af2,
                ..
            },
        ) => s1 == s2 && af1 == af2,
        (ExprKind::Lambda { params: p1, .. }, ExprKind::Lambda { params: p2, .. }) => p1 == p2,
        (ExprKind::Block(s1, _), ExprKind::Block(s2, _)) => {
            s1.len() == s2.len() && s1.iter().zip(s2).all(|(x, y)| stmt_shell_eq(x, y))
        }
        (ExprKind::Match(_, a1), ExprKind::Match(_, a2)) => {
            a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| arm_shell_eq(x, y))
        }
        (ExprKind::Tuple(x), ExprKind::Tuple(y)) | (ExprKind::List(x), ExprKind::List(y)) => {
            x.len() == y.len()
        }
        (ExprKind::Record(x), ExprKind::Record(y))
        | (ExprKind::Dictionary(x), ExprKind::Dictionary(y))
        | (ExprKind::Update(_, x), ExprKind::Update(_, y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|((k1, _), (k2, _))| k1 == k2)
        }
        (ExprKind::Field(_, f1), ExprKind::Field(_, f2)) => f1 == f2,
        (ExprKind::Binary(o1, ..), ExprKind::Binary(o2, ..)) => o1 == o2,
        (ExprKind::Neg(n1, _), ExprKind::Neg(n2, _)) => n1 == n2,
        (ExprKind::Handle(h1), ExprKind::Handle(h2)) => handler_shell_eq(h1, h2),
        (ExprKind::Lift(_, l1), ExprKind::Lift(_, l2)) => l1 == l2,
        (ExprKind::Storage(s1), ExprKind::Storage(s2)) => {
            s1.evidence == s2.evidence && s1.op == s2.op && s1.operands.len() == s2.operands.len()
        }
        _ => false,
    }
}

fn eq_expr_iter(a: &Expr, b: &Expr) -> bool {
    if a.span != b.span || a.ty != b.ty || !kind_shell_eq(&a.kind, &b.kind) {
        return false;
    }
    let mut left = Vec::new();
    let mut right = Vec::new();
    a.each_child(&mut |c| left.push(c));
    if left.is_empty() {
        return true;
    }
    b.each_child(&mut |c| right.push(c));
    debug_assert_eq!(left.len(), right.len());
    let mut stack: Vec<(&Expr, &Expr)> = left.drain(..).zip(right.drain(..)).collect();
    while let Some((x, y)) = stack.pop() {
        if x.span != y.span || x.ty != y.ty || !kind_shell_eq(&x.kind, &y.kind) {
            return false;
        }
        x.each_child(&mut |c| left.push(c));
        if left.is_empty() {
            continue;
        }
        y.each_child(&mut |c| right.push(c));
        debug_assert_eq!(left.len(), right.len());
        stack.extend(left.drain(..).zip(right.drain(..)));
    }
    true
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        eq_expr_iter(self, other)
    }
}

impl PartialEq for ExprKind {
    fn eq(&self, other: &Self) -> bool {
        if !kind_shell_eq(self, other) {
            return false;
        }
        let mut left = Vec::new();
        let mut right = Vec::new();
        self.each_child(&mut |c| left.push(c));
        if left.is_empty() {
            return true;
        }
        other.each_child(&mut |c| right.push(c));
        debug_assert_eq!(left.len(), right.len());
        left.into_iter().zip(right).all(|(x, y)| eq_expr_iter(x, y))
    }
}
