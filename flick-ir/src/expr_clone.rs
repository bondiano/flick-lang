//! Iterative `Clone` and `Drop` for [`Expr`] and [`ExprKind`].
//!
//! Derived `Clone` and `Drop` recurse once per expression level, which
//! overflows small host or Wasm stacks on deep release-inlined chains.

use std::mem;

use crate::{Arm, Expr, ExprKind, FileId, Handled, Handler, Lit, OpArm, Span, Stmt, StorageExpr};

fn each_child_of_kind<'a>(kind: &'a ExprKind, f: &mut dyn FnMut(&'a Expr)) {
    kind.each_child(f);
}

fn placeholder() -> Expr {
    Expr::new(ExprKind::Lit(Lit::Unit), Span::new(FileId::new(0), 0, 0))
}

fn clone_stmt_shell(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Let {
            pat, binder_types, ..
        } => Stmt::Let {
            pat: pat.clone(),
            binder_types: binder_types.clone(),
            value: placeholder(),
        },
        Stmt::Var { name, ty, .. } => Stmt::Var {
            name: name.clone(),
            ty: ty.clone(),
            value: placeholder(),
        },
        Stmt::Assign(name, _) => Stmt::Assign(name.clone(), placeholder()),
        Stmt::Fun {
            name,
            rec,
            type_params,
            dicts,
            dict_constraints,
            ty,
            ..
        } => Stmt::Fun {
            name: name.clone(),
            rec: *rec,
            type_params: type_params.clone(),
            dicts: dicts.clone(),
            dict_constraints: dict_constraints.clone(),
            ty: ty.clone(),
            value: placeholder(),
        },
        Stmt::Expr(_) => Stmt::Expr(placeholder()),
    }
}

fn clone_arm_shell(arm: &Arm) -> Arm {
    Arm {
        pat: arm.pat.clone(),
        binder_types: arm.binder_types.clone(),
        guard: arm.guard.as_ref().map(|_| placeholder()),
        body: placeholder(),
    }
}

fn clone_handler_shell(h: &Handler) -> Handler {
    Handler {
        effects: h
            .effects
            .iter()
            .map(|e| Handled {
                effect: e.effect.clone(),
                record: e.record,
                operations: e
                    .operations
                    .iter()
                    .map(|op| OpArm {
                        name: op.name.clone(),
                        class: op.class,
                        dicts: op.dicts,
                        arity: op.arity,
                        covers: op.covers,
                        function: placeholder(),
                    })
                    .collect(),
            })
            .collect(),
        body: placeholder(),
        ret: h.ret.as_ref().map(|_| placeholder()),
        errors: h.errors.iter().map(clone_arm_shell).collect(),
    }
}

#[allow(clippy::too_many_lines, reason = "exhaustive ExprKind shell clone")]
fn clone_kind_shell(kind: &ExprKind) -> ExprKind {
    match kind {
        ExprKind::Lit(x) => ExprKind::Lit(x.clone()),
        ExprKind::Local(x) => ExprKind::Local(x.clone()),
        ExprKind::Var(x) => ExprKind::Var(x.clone()),
        ExprKind::Global {
            module,
            name,
            type_args,
        } => ExprKind::Global {
            module: module.clone(),
            name: name.clone(),
            type_args: type_args.clone(),
        },
        ExprKind::Method {
            dict,
            name,
            type_args,
        } => ExprKind::Method {
            dict: dict.clone(),
            name: name.clone(),
            type_args: type_args.clone(),
        },
        ExprKind::Con(x) => ExprKind::Con(x.clone()),
        ExprKind::Perform { effect, op, stages } => ExprKind::Perform {
            effect: effect.clone(),
            op: op.clone(),
            stages: stages.clone(),
        },
        ExprKind::ServiceTag(x) => ExprKind::ServiceTag(x.clone()),
        ExprKind::Label(x) => ExprKind::Label(x.clone()),
        ExprKind::ReadOwnerEvidence => ExprKind::ReadOwnerEvidence,
        ExprKind::Generate {
            strict,
            sync,
            limit,
            ..
        } => ExprKind::Generate {
            body: Box::new(placeholder()),
            strict: *strict,
            sync: *sync,
            limit: limit.as_ref().map(|_| Box::new(placeholder())),
        },
        ExprKind::Each {
            stop,
            pat,
            binder_types,
            ..
        } => ExprKind::Each {
            stop: stop.as_ref().map(|_| Box::new(placeholder())),
            pat: pat.clone(),
            binder_types: binder_types.clone(),
            source: Box::new(placeholder()),
            body: Box::new(placeholder()),
        },
        ExprKind::Yield(_) => ExprKind::Yield(Box::new(placeholder())),
        ExprKind::Loop { .. } => ExprKind::Loop {
            condition: Box::new(placeholder()),
            body: Box::new(placeholder()),
        },
        ExprKind::ControlLoop {
            id,
            condition,
            iterable,
            ..
        } => ExprKind::ControlLoop {
            id: id.clone(),
            condition: condition.as_ref().map(|_| Box::new(placeholder())),
            body: Box::new(placeholder()),
            iterable: *iterable,
        },
        ExprKind::LoopExit { id, value } => ExprKind::LoopExit {
            id: id.clone(),
            value: value.as_ref().map(|_| Box::new(placeholder())),
        },
        ExprKind::Dicts(_, dicts) => ExprKind::Dicts(Box::new(placeholder()), dicts.clone()),
        ExprKind::Abstract(names, _) => ExprKind::Abstract(names.clone(), Box::new(placeholder())),
        ExprKind::App {
            stage, arg_first, ..
        } => ExprKind::App {
            func: Box::new(placeholder()),
            arg: Box::new(placeholder()),
            stage: *stage,
            arg_first: *arg_first,
        },
        ExprKind::Lambda { params, .. } => ExprKind::Lambda {
            params: params.clone(),
            body: Box::new(placeholder()),
        },
        ExprKind::Block(stmts, _) => ExprKind::Block(
            stmts.iter().map(clone_stmt_shell).collect(),
            Box::new(placeholder()),
        ),
        ExprKind::If(..) => ExprKind::If(
            Box::new(placeholder()),
            Box::new(placeholder()),
            Box::new(placeholder()),
        ),
        ExprKind::Match(_, arms) => ExprKind::Match(
            Box::new(placeholder()),
            arms.iter().map(clone_arm_shell).collect(),
        ),
        ExprKind::Tuple(items) => ExprKind::Tuple(vec![placeholder(); items.len()]),
        ExprKind::List(items) => ExprKind::List(vec![placeholder(); items.len()]),
        ExprKind::Record(fields) => ExprKind::Record(
            fields
                .iter()
                .map(|(k, _)| (k.clone(), placeholder()))
                .collect(),
        ),
        ExprKind::Dictionary(fields) => ExprKind::Dictionary(
            fields
                .iter()
                .map(|(k, _)| (k.clone(), placeholder()))
                .collect(),
        ),
        ExprKind::Update(_, fields) => ExprKind::Update(
            Box::new(placeholder()),
            fields
                .iter()
                .map(|(k, _)| (k.clone(), placeholder()))
                .collect(),
        ),
        ExprKind::RecordOverlay(..) => {
            ExprKind::RecordOverlay(Box::new(placeholder()), Box::new(placeholder()))
        }
        ExprKind::Field(_, rf) => ExprKind::Field(Box::new(placeholder()), rf.clone()),
        ExprKind::Binary(op, ..) => {
            ExprKind::Binary(*op, Box::new(placeholder()), Box::new(placeholder()))
        }
        ExprKind::Not(_) => ExprKind::Not(Box::new(placeholder())),
        ExprKind::Unwrap(_) => ExprKind::Unwrap(Box::new(placeholder())),
        ExprKind::Neg(num, _) => ExprKind::Neg(*num, Box::new(placeholder())),
        ExprKind::Ignore(_) => ExprKind::Ignore(Box::new(placeholder())),
        ExprKind::Await(_) => ExprKind::Await(Box::new(placeholder())),
        ExprKind::Task(_) => ExprKind::Task(Box::new(placeholder())),
        ExprKind::Within(owner, _) => ExprKind::Within(owner.clone(), Box::new(placeholder())),
        ExprKind::WithOwnerEvidence(..) => {
            ExprKind::WithOwnerEvidence(Box::new(placeholder()), Box::new(placeholder()))
        }
        ExprKind::Handle(h) => ExprKind::Handle(Box::new(clone_handler_shell(h))),
        ExprKind::Lift(_, lift) => ExprKind::Lift(Box::new(placeholder()), lift.clone()),
        ExprKind::Storage(s) => ExprKind::Storage(Box::new(StorageExpr {
            evidence: s.evidence.clone(),
            op: s.op.clone(),
            operands: vec![placeholder(); s.operands.len()],
        })),
    }
}

fn clone_expr_iter(root: &Expr) -> Expr {
    let mut children: Vec<&Expr> = Vec::new();
    root.each_child(&mut |c| children.push(c));
    let root_shell = Expr {
        kind: clone_kind_shell(&root.kind),
        span: root.span,
        ty: root.ty.clone(),
    };
    if children.is_empty() {
        return root_shell;
    }
    // `Some(e)` enters `e`; `None` finishes the top entry of `parents`.
    let mut work: Vec<Option<&Expr>> = Vec::with_capacity(children.len() + 1);
    let mut parents: Vec<(Expr, usize)> = vec![(root_shell, children.len())];
    let mut done: Vec<Expr> = Vec::new();
    work.push(None);
    for c in children.drain(..).rev() {
        work.push(Some(c));
    }
    while let Some(step) = work.pop() {
        if let Some(expr) = step {
            expr.each_child(&mut |c| children.push(c));
            let shell = Expr {
                kind: clone_kind_shell(&expr.kind),
                span: expr.span,
                ty: expr.ty.clone(),
            };
            if children.is_empty() {
                done.push(shell);
            } else {
                parents.push((shell, children.len()));
                work.push(None);
                for c in children.drain(..).rev() {
                    work.push(Some(c));
                }
            }
        } else {
            let (mut shell, child_count) = parents.pop().expect("matching parent");
            let start = done.len() - child_count;
            let mut iter = done.drain(start..);
            shell.each_child_mut(&mut |slot| {
                *slot = iter.next().expect("cloned child count matches");
            });
            debug_assert!(iter.next().is_none());
            drop(iter);
            done.push(shell);
        }
    }
    let out = done.pop().expect("cloned root");
    debug_assert!(done.is_empty());
    debug_assert!(parents.is_empty());
    out
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        clone_expr_iter(self)
    }
}

impl Clone for ExprKind {
    fn clone(&self) -> Self {
        let mut children: Vec<&Expr> = Vec::new();
        let dummy_span = Span::new(FileId::new(0), 0, 0);
        // Temporary view without moving `self`: reuse `clone_kind_shell` and
        // clone each direct child iteratively via `Expr::clone`.
        let mut shell = Expr::new(clone_kind_shell(self), dummy_span);
        // Visit direct children of `self` via an `Expr` reference shim is not
        // needed: match direct children via `each_child_of_kind`.
        each_child_of_kind(self, &mut |c| children.push(c));
        let mut iter = children.into_iter().map(clone_expr_iter);
        shell.each_child_mut(&mut |slot| {
            *slot = iter.next().expect("child count matches");
        });
        debug_assert!(iter.next().is_none());
        drop(iter);
        mem::replace(&mut shell.kind, ExprKind::Lit(Lit::Unit))
    }
}

impl Expr {
    /// Consumes `self` and returns its [`ExprKind`] without triggering
    /// recursive destruction of the moved-out expression.
    pub fn into_kind(mut self) -> ExprKind {
        mem::replace(&mut self.kind, ExprKind::Lit(Lit::Unit))
    }

    /// Consumes `self` and returns its `(kind, span, ty)` parts.
    pub fn into_parts(mut self) -> (ExprKind, Span, Option<crate::TypeRef>) {
        let kind = mem::replace(&mut self.kind, ExprKind::Lit(Lit::Unit));
        let span = self.span;
        let ty = self.ty.take();
        (kind, span, ty)
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        if matches!(
            self.kind,
            ExprKind::Lit(_)
                | ExprKind::Local(_)
                | ExprKind::Var(_)
                | ExprKind::Global { .. }
                | ExprKind::Method { .. }
                | ExprKind::Con(_)
                | ExprKind::Perform { .. }
                | ExprKind::ServiceTag(_)
                | ExprKind::Label(_)
                | ExprKind::ReadOwnerEvidence
        ) {
            return;
        }
        let mut stack = Vec::new();
        self.each_child_mut(&mut |c| {
            stack.push(mem::replace(c, placeholder()));
        });
        while let Some(mut cur) = stack.pop() {
            cur.each_child_mut(&mut |c| {
                stack.push(mem::replace(c, placeholder()));
            });
            let _ = mem::replace(&mut cur.kind, ExprKind::Lit(Lit::Unit));
        }
    }
}
