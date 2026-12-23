//! Stage classification for loop iterations and the local-state fixed-point
//! combinator used when a loop inside a pure `mut s` block performs local
//! storage steps without introducing a runtime `Eff` task.

use std::collections::BTreeMap;
use std::rc::Rc;

use flick_core::ir::{self, ExprKind};

use super::super::Tr;
use crate::syntax::{Name, Path, Term};
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

pub(in crate::translate) fn effectful(
    e: &ir::Expr,
    discharge_sync: bool,
    pure_stage: bool,
) -> bool {
    match &e.kind {
        ExprKind::App {
            stage: ir::Stage::Runtime,
            ..
        }
        | ExprKind::Await(_)
        | ExprKind::Handle(_)
        | ExprKind::Generate {
            strict: false,
            sync: true,
            ..
        } => return true,
        ExprKind::App {
            stage: ir::Stage::Sync,
            ..
        } if !discharge_sync => return true,
        ExprKind::Generate {
            strict: false,
            sync: false,
            limit,
            ..
        } => {
            return limit
                .as_deref()
                .is_some_and(|l| effectful(l, discharge_sync, pure_stage));
        }
        ExprKind::Lambda { .. } | ExprKind::Task(_) => return false,
        ExprKind::Storage(storage)
            if pure_stage && matches!(storage.op, flick_ir::StorageOp::Region { .. }) =>
        {
            return storage
                .operands
                .iter()
                .any(|c| effectful(c, true, pure_stage));
        }
        ExprKind::Storage(storage)
            if pure_stage && matches!(storage.op, flick_ir::StorageOp::Borrow { .. }) =>
        {
            if storage
                .operands
                .first()
                .is_some_and(|c| effectful(c, discharge_sync, pure_stage))
            {
                return true;
            }
            if let Some(cb) = storage.operands.get(1) {
                return match &cb.kind {
                    ExprKind::Lambda { body, .. } => effectful(body, true, pure_stage),
                    _ => effectful(cb, discharge_sync, pure_stage),
                };
            }
            return false;
        }
        _ => {}
    }
    let mut found = false;
    e.each_child(&mut |c| found |= effectful(c, discharge_sync, pure_stage));
    found
}

pub(in crate::translate) fn has_local_storage_step(e: &ir::Expr) -> bool {
    match &e.kind {
        ExprKind::App {
            stage: ir::Stage::Sync,
            ..
        } => return true,
        ExprKind::Storage(storage) => {
            if storage.op.is_array()
                || storage.op.is_slot()
                || matches!(
                    storage.op,
                    flick_ir::StorageOp::Alloc {
                        owner: flick_ir::StorageOwner::Local(_),
                        ..
                    } | flick_ir::StorageOp::Load {
                        owner: flick_ir::StorageOwner::Local(_),
                        ..
                    } | flick_ir::StorageOp::Store {
                        owner: flick_ir::StorageOwner::Local(_),
                        ..
                    } | flick_ir::StorageOp::Atomic {
                        owner: flick_ir::StorageOwner::Local(_),
                        ..
                    }
                )
            {
                return true;
            }
            if matches!(storage.op, flick_ir::StorageOp::Region { .. }) {
                return false;
            }
        }
        ExprKind::Lambda { .. } | ExprKind::Task(_) => return false,
        _ => {}
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_local_storage_step(c));
    found
}

fn local_fix_scheme() -> Scheme {
    let s = Type::Var(Var::Named("s".into()));
    // `^c` as written: it admits storage only its owner may use (B')
    let c = Caps::var(Var::Named("c".into())).union(&Caps::owner());
    let a = Type::Var(Var::Named("a".into()));
    let b = Type::Var(Var::Named("b".into()));
    let mut row = Row::none();
    row.elems = BTreeMap::from([(Path::new("$storage", "State"), Rc::from([s]))]);
    let stage = Stage::Runtime(row, Row::none());
    let step = Type::Captured(
        Rc::new(Type::fun(a.clone(), stage.clone(), b.clone())),
        c.clone(),
    );
    let f = Type::Captured(Rc::new(Type::fun(step.clone(), Stage::Pure, step)), c);
    Scheme {
        premises: Vec::new(),
        vars: vec![
            ("s".into(), Kind::Region),
            ("c".into(), Kind::Captures),
            ("a".into(), Kind::Type),
            ("b".into(), Kind::Type),
        ],
        body: Type::fun(f, Stage::Pure, Type::fun(a, stage, b)),
        outlives: Vec::new(),
    }
}

impl Tr<'_> {
    pub(in crate::translate) fn loop_rec(
        &mut self,
        name: Name,
        function: Term,
        initial: Term,
        task: bool,
        local: bool,
    ) -> Term {
        if task {
            Term::LetRec(
                name.clone(),
                None,
                Rc::new(function),
                Rc::new(Term::Await(Rc::new(Term::app(Term::Var(name), initial)))),
            )
        } else if local {
            let fix = self.fresh("local_fix");
            let f = self.fresh("f");
            let x = self.fresh("x");
            let y = self.fresh("y");
            let recur = Term::lam(
                &y,
                Term::apps(
                    Term::Var(fix.clone()),
                    [Term::Var(f.clone()), Term::Var(y.clone())],
                ),
            );
            let fix_lam = Term::lam(
                &f,
                Term::lam(
                    &x,
                    Term::apps(Term::Var(f.clone()), [recur, Term::Var(x.clone())]),
                ),
            );
            let call = Term::apps(
                Term::Var(fix.clone()),
                [Term::lam(&name, function), initial],
            );
            Term::LetRec(
                fix,
                Some(Rc::new(local_fix_scheme())),
                Rc::new(fix_lam),
                Rc::new(call),
            )
        } else {
            Term::LetRec(
                name.clone(),
                None,
                Rc::new(function),
                Rc::new(Term::app(Term::Var(name), initial)),
            )
        }
    }
}
