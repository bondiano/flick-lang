use std::ptr;

use flick_backend_support::perceus::{CandidateShape, LayoutKnowledge};
use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecExprKind as E, SpecPat, SpecStmt};
use flick_ir::memory::{Local, Operation, ValueRep};
use flick_ir::{BinOp, Lit};

use super::{Binding, Env, Graph, Result};

impl Graph {
    pub(super) fn expr(&mut self, e: &SpecExpr, env: &Env) -> Result<Local> {
        match &e.kind {
            E::Local(name) | E::Var(name) => self.read(e, name, env),
            E::Block(statements, result) => {
                let mut scope = env.clone();
                for s in statements {
                    self.statement(s, &mut scope)?;
                }
                self.expr(result, &scope)
            }
            E::If(cond, yes, no) => {
                self.expr(cond, env)?;
                self.choice(env, Some(yes), Some(no))
            }
            E::Match(value, arms) => self.match_arms(value, arms, env),
            E::Loop { condition, body } => {
                let header = self.new_block();
                self.continue_at(header);
                self.expr(condition, env)?;
                let iteration = self.new_block();
                let end = self.new_block();
                self.connect(end);
                self.continue_at(iteration);
                self.expr(body, env)?;
                self.connect(header);
                self.active = end;
                self.emit(Operation::Literal(Lit::Unit))
            }
            E::Binary(op, left, right) => {
                let a = self.expr(left, env)?;
                if matches!(op, BinOp::And | BinOp::Or) {
                    self.choice(env, Some(right), None)
                } else {
                    let b = self.expr(right, env)?;
                    self.consume(vec![a, b])
                }
            }
            E::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (function, argument) = if *arg_first {
                    let argument = self.expr(arg, env)?;
                    (self.expr(func, env)?, argument)
                } else {
                    let function = self.expr(func, env)?;
                    (function, self.expr(arg, env)?)
                };
                self.emit(Operation::Apply { function, argument })
            }
            E::Lambda { .. } => self.emit(Operation::Closure {
                code: 0,
                captures: env.values().map(|binding| binding.local).collect(),
            }),
            E::Tuple(items) | E::List(items) => {
                let values = items
                    .iter()
                    .map(|item| self.expr(item, env))
                    .collect::<Result<_>>()?;
                self.consume(values)
            }
            E::Record { fields, .. } => self.record(fields, env),
            E::FieldByLabel { record, label } | E::FieldOffset { record, label, .. } => {
                let object = self.expr(record, env)?;
                self.emit(Operation::Field {
                    object,
                    field: label.clone(),
                })
            }
            E::UpdateByLabel { record, fields } => {
                self.update(e, record, fields.iter().map(|(n, v)| (n.as_str(), v)), env)
            }
            E::UpdateOffset { record, fields } => self.update(
                e,
                record,
                fields.iter().map(|(n, _, _, v)| (n.as_str(), v)),
                env,
            ),
            E::RecordOverlay(left, right) => self.overlay(e, left, right, env),
            E::Neg(_, inner) | E::Not(inner) | E::Ignore(inner) => {
                let value = self.expr(inner, env)?;
                self.consume(vec![value])
            }
            E::Unbox { expr, .. } | E::Box { expr, .. } => self.expr(expr, env),
            E::Lit(_)
            | E::CallDirect { .. }
            | E::CallFallback { .. }
            | E::CallForeign { .. }
            | E::Construct { .. } => self.consume(vec![]),
            // Preserve the emitter's diagnostic and avoid promising a move
            // across a target expression with an unknown ownership contract.
            _ => self.consume(env.values().map(|b| b.local).collect()),
        }
    }

    fn record(&mut self, fields: &[(String, SpecExpr)], env: &Env) -> Result<Local> {
        let fields = fields
            .iter()
            .map(|(name, value)| Ok((name.clone(), self.expr(value, env)?)))
            .collect::<Result<_>>()?;
        self.emit(Operation::Record {
            fields,
            rep: ValueRep::Cell,
        })
    }

    fn read(&mut self, e: &SpecExpr, name: &str, env: &Env) -> Result<Local> {
        let Some(slot) = env.get(name) else {
            return self.consume(vec![]);
        };
        // Materialize the token exactly when Wasm evaluates its operand.
        // E.g. the first x in (x, f(x)) is read before calling f.
        let value = self.consume(vec![slot.local])?;
        if slot.movable && matches!(e.kind, E::Local(_)) {
            self.reads.insert(value, (slot.local, ptr::from_ref(e)));
        }
        Ok(value)
    }

    fn choice(
        &mut self,
        env: &Env,
        yes: Option<&SpecExpr>,
        no: Option<&SpecExpr>,
    ) -> Result<Local> {
        let then_ = self.new_block();
        let else_ = self.new_block();
        let join = self.new_block();
        self.connect(else_);
        self.continue_at(then_);
        if let Some(yes) = yes {
            self.mark_entry(yes, env);
            self.expr(yes, env)?;
        }
        self.connect(join);
        self.active = else_;
        if let Some(no) = no {
            self.mark_entry(no, env);
            self.expr(no, env)?;
        }
        self.continue_at(join);
        // The Wasm block transfers exactly one result across this join.
        self.consume(vec![])
    }

    fn match_arms(&mut self, value: &SpecExpr, arms: &[SpecArm], env: &Env) -> Result<Local> {
        let object = self.expr(value, env)?;
        let join = self.new_block();
        for arm in arms {
            let mismatch = self.new_block();
            let matched = self.new_block();
            // The pattern borrows its scrutinee on both paths.
            self.emit(Operation::Match {
                object,
                pattern: Box::new(flick_ir::Pat::Wild),
                rep: ValueRep::Cell,
            })?;
            self.connect(mismatch);
            self.continue_at(matched);
            let mut arm_env = env.clone();
            self.pattern(&arm.pat, object, &mut arm_env, false)?;
            if let Some(guard) = &arm.guard {
                self.mark_entry(guard, &arm_env);
                self.expr(guard, &arm_env)?;
                let body = self.new_block();
                self.connect(mismatch);
                self.continue_at(body);
            }
            self.mark_entry(&arm.body, &arm_env);
            self.arm_result(&arm.body, value, object, &arm.pat, &arm_env)?;
            self.connect(join);
            self.active = mismatch;
        }
        // Terminal pattern failure traps. It does not reach the result join.
        self.active = join;
        self.consume(vec![])
    }

    fn arm_result(
        &mut self,
        body: &SpecExpr,
        source: &SpecExpr,
        object: Local,
        pat: &SpecPat,
        env: &Env,
    ) -> Result<Local> {
        if let E::Block(statements, result) = &body.kind {
            let mut env = env.clone();
            for statement in statements {
                self.statement(statement, &mut env)?;
            }
            return self.arm_result(result, source, object, pat, &env);
        }
        let SpecPat::Con { ctor: old, .. } = pat else {
            return self.expr(body, env);
        };
        let Some(call) = super::super::variants::ConstructorCall::decode(body) else {
            return self.expr(body, env);
        };
        if old.dicts != 0
            || old.rep != flick_ir::Rep::Tagged
            || old.module != call.ctor.module
            || old.ty != call.ctor.ty
            || old.arity != call.ctor.arity
            || source.ty.is_none()
            || super::super::aggregate::typed(body).ok() != source.ty.as_ref()
        {
            return self.expr(body, env);
        }
        let mut fields = vec![0; call.args.len()];
        for i in call.order {
            fields[i] = self.expr(call.args[i], env)?;
        }
        // Each successful arm has a distinct typed view of its matched cell.
        // Transfer it after evaluating fields, when borrows from the old payload
        // have been materialized as owned expression results.
        let candidate = self.consume(vec![object])?;
        self.hints.insert(
            candidate,
            CandidateShape::TaggedExact(old.arity, LayoutKnowledge::Unknown),
        );
        let construct = self.new_block();
        self.continue_at(construct);
        self.current().inputs.insert(candidate);
        let result = self.emit(Operation::Construct {
            tag: call.ctor.name.clone(),
            fields,
            rep: ValueRep::Cell,
            layout: None,
        })?;
        self.tagged.insert(
            result,
            (
                candidate,
                ptr::from_ref(body),
                ptr::from_ref(source),
                old.name.clone(),
            ),
        );
        Ok(result)
    }

    fn statement(&mut self, stmt: &SpecStmt, env: &mut Env) -> Result<()> {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                let value = self.expr(value, env)?;
                self.pattern(pat, value, env, true)?;
                if let SpecPat::Bind(name) = pat {
                    self.bindings
                        .insert(value, (ptr::from_ref(stmt), name.clone()));
                }
            }
            SpecStmt::Var { name, value, .. } => {
                let init = self.expr(value, env)?;
                let local = self.emit(Operation::VarMake(init))?;
                self.bindings
                    .insert(local, (ptr::from_ref(stmt), name.clone()));
                env.insert(
                    name.clone(),
                    Binding {
                        local,
                        movable: false,
                    },
                );
            }
            SpecStmt::Assign(name, value) => {
                let value = self.expr(value, env)?;
                if let Some(var) = env.get(name) {
                    self.emit(Operation::VarSet {
                        var: var.local,
                        value,
                    })?;
                }
            }
            SpecStmt::Fun { name, value, .. } => {
                let local = self.expr(value, env)?;
                self.bindings
                    .insert(local, (ptr::from_ref(stmt), name.clone()));
                env.insert(
                    name.clone(),
                    Binding {
                        local,
                        movable: true,
                    },
                );
            }
            SpecStmt::Expr(value) => {
                self.expr(value, env)?;
            }
        }
        Ok(())
    }

    fn pattern(&mut self, pat: &SpecPat, object: Local, env: &mut Env, own: bool) -> Result<()> {
        match pat {
            SpecPat::Bind(name) => {
                env.insert(
                    name.clone(),
                    Binding {
                        local: object,
                        movable: own,
                    },
                );
            }
            SpecPat::Or(alts) => {
                if let Some(first) = alts.first() {
                    self.pattern(first, object, env, false)?;
                }
            }
            SpecPat::As(inner, name) => {
                let mut inner_names = Vec::new();
                super::super::pattern::binders(inner, &mut inner_names);
                self.pattern(inner, object, env, false)?;
                env.insert(
                    name.clone(),
                    Binding {
                        local: object,
                        movable: own && inner_names.is_empty(),
                    },
                );
            }
            SpecPat::Tuple(items) | SpecPat::Con { args: items, .. } => {
                for (field, p) in items.iter().enumerate() {
                    let child = self.emit(Operation::Project {
                        object,
                        field,
                        rep: ValueRep::Cell,
                    })?;
                    self.pattern(p, child, env, false)?;
                }
            }
            SpecPat::Record { fields, .. } => {
                for (field, _, p) in fields {
                    let child = self.emit(Operation::Field {
                        object,
                        field: field.clone(),
                    })?;
                    self.pattern(p, child, env, false)?;
                }
            }
            SpecPat::List(items, tail) => {
                for (field, p) in items.iter().chain(tail.as_deref()).enumerate() {
                    let child = self.emit(Operation::Project {
                        object,
                        field,
                        rep: ValueRep::Cell,
                    })?;
                    self.pattern(p, child, env, false)?;
                }
            }
            SpecPat::Wild | SpecPat::Lit(_) => {}
        }
        Ok(())
    }
}
