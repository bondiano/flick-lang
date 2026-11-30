//! Expressions and patterns of the IR to λFlick, by the reading of
//! `docs/formal/core.md` §1.4: blocks are nested `let`s, `if` is a
//! `match` on `Bool`, operators are constants, a lift is the identity.
//! Single-use unannotated inert value lets are capture-avoiding CBV value
//! substitutions: this erases inert operand staging, not a source execution
//! step, before bidirectional checking supplies a higher-rank task parameter.
//! No calculus rule or runtime term is added; annotated/shared/effectful
//! bindings retain their let and evaluation order.

mod await_call;

use std::mem;
use std::rc::Rc;

use flick_core::ir::{self, BinOp, ExprKind, Stmt};
use flick_core::types::Constructor;
use flick_core::types::lang::{self, Lang};

pub(super) use super::callbacks::layer_run;
use super::{Tr, dict, given, lams};
use crate::handler::{Handled, Handler, Op};
use crate::subst::inline_suspension;
use crate::syntax::{Arm, Con, Const, Lit, Name, Pat, Path, Prim, Term};

/// The model's constructor of an IR one. A constructor of a GADT takes
/// the dictionaries it holds first, as its scheme's arrows do.
pub fn con(c: &Constructor) -> Rc<Con> {
    Rc::new(Con {
        ty: Path::new(&c.module, &c.ty),
        name: c.name.as_str().into(),
        arity: c.arity + c.dicts,
        dicts: c.dicts,
    })
}

pub(super) fn stuck(what: &str) -> Term {
    Term::Stuck(format!("{what} has no λFlick form").into())
}

/// `match c with True → a | False → b`.
pub fn cond(c: Term, then: Term, otherwise: Term) -> Term {
    let arm = |b: bool, body: Term| Arm {
        pat: Pat::Lit(Lit::Bool(b)),
        guard: None,
        body,
    };
    Term::Match(
        Rc::new(c),
        Rc::from([arm(true, then), arm(false, otherwise)]),
    )
}

impl Tr<'_> {
    fn try_value(&mut self, body: &ir::Expr, arms: &[ir::Arm]) -> Term {
        let rc = |t| Rc::new(t);
        if super::mutation::modified(body).is_empty() {
            Term::Try(rc(self.expr(body)), self.arms(arms))
        } else {
            let joined = self.try_state(body, arms, &[]);
            let value = self.fresh("value");
            Term::Match(
                rc(joined),
                Rc::from([Arm {
                    pat: Pat::Tuple(Rc::from([Pat::Var(value.clone())])),
                    guard: None,
                    body: Term::Var(value),
                }]),
            )
        }
    }

    fn delayed_expr(&mut self, body: &ir::Expr) -> Term {
        let versions = mem::take(&mut self.versions);
        let cells = mem::take(&mut self.cells);
        let resumptions = mem::take(&mut self.resumptions);
        let control = self.control.take();
        let error_action = self.error_action.take();
        let body = self.expr(body);
        self.versions = versions;
        self.cells = cells;
        self.resumptions = resumptions;
        self.control = control;
        self.error_action = error_action;
        body
    }

    fn lambda_expr(&mut self, params: &[ir::Param], body: &ir::Expr) -> Term {
        let mut stage_has_runtime = has_runtime_step(body);
        let mut body = self.delayed_expr(body);
        for p in params.iter().rev() {
            if p.stage == ir::Stage::Runtime && !stage_has_runtime {
                body = Term::Let(
                    "_".into(),
                    None,
                    Rc::new(Term::Await(Rc::new(Term::Task(Rc::new(Term::unit()))))),
                    Rc::new(body),
                );
            }
            body = self.param(&p.pat, body);
            // A lambda itself is a value, so any enclosing runtime parameter
            // has no runtime step of its own unless marked.
            stage_has_runtime = false;
        }
        body
    }

    fn control_expr(&mut self, e: &ir::Expr) -> Term {
        let rc = |t| Rc::new(t);
        match &e.kind {
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable: false,
            } => {
                let joined = self.source_loop(id, condition.as_deref(), body, &[]);
                let value = self.fresh("loopvalue");
                Term::Match(
                    rc(joined),
                    Rc::from([Arm {
                        pat: Pat::Tuple(Rc::from([Pat::Var(value.clone())])),
                        guard: None,
                        body: Term::Var(value),
                    }]),
                )
            }
            ExprKind::ControlLoop {
                id,
                body,
                iterable: true,
                ..
            } => {
                let joined = self.source_for(id, body, &[]);
                Term::Let("_".into(), None, rc(joined), rc(Term::unit()))
            }
            ExprKind::LoopExit { .. } => stuck("an iterable control loop outside its translation"),
            ExprKind::Loop { condition, body } => {
                let looped = self.loop_term(condition, body, &[]);
                Term::Let("_".into(), None, rc(looped), rc(Term::unit()))
            }
            _ => unreachable!("loop"),
        }
    }
    #[allow(clippy::too_many_lines)]
    pub(super) fn expr(&mut self, e: &ir::Expr) -> Term {
        let rc = |t: Term| Rc::new(t);
        match &e.kind {
            ExprKind::Lit(l) => {
                lit(l).map_or_else(|| stuck("an invalid `BigInt` literal"), Term::Lit)
            }
            ExprKind::Local(x) => Term::Var(x.as_str().into()),
            ExprKind::Var(x) => self.version(x),
            ExprKind::Global { module, name, .. } => Term::Global(Path::new(module, name)),
            ExprKind::Method { dict: d, name, .. } => {
                Term::Field(rc(dict(d)), name.as_str().into())
            }
            ExprKind::Con(c) => Term::konst_con(con(c)),
            ExprKind::Perform {
                effect: service,
                op: name,
                stages,
            } => self.operation(service, name, stages, &[]),
            ExprKind::ServiceTag(s) => Term::Tag(Path::parse(s)),
            ExprKind::Dicts(inner, dicts) => {
                let dicts: Vec<Term> = dicts.iter().map(dict).collect();
                match &inner.kind {
                    // the dictionaries go to the implementation, after the lookup
                    ExprKind::Perform {
                        effect: service,
                        op: name,
                        stages,
                    } => self.operation(service, name, stages, &dicts),
                    _ => Term::apps(self.expr(inner), dicts),
                }
            }
            ExprKind::Abstract(names, body) => {
                lams(names.iter().map(|n| given(n)), self.expr(body))
            }
            ExprKind::App { func, arg, .. } if layer_run(func).is_some() => self.provide(func, arg),
            ExprKind::App { func, arg, .. } if is_lang(func, Lang::ScopeRun) => self.scope(arg),
            ExprKind::App { func, .. } if is_lang(func, Lang::ScopeCurrent) => Term::DefaultOwner,
            ExprKind::App { func, arg, .. } if is_lang(func, Lang::AwaitEff) => {
                Term::Await(rc(self.expr(arg)))
            }
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let (f, a) = (self.expr(func), self.expr(arg));
                if *arg_first {
                    let x = self.fresh("arg");
                    self.value_let(x.clone(), a, Term::app(f, Term::Var(x)))
                } else {
                    Term::app(f, a)
                }
            }
            ExprKind::Lambda { params, body } => self.lambda_expr(params, body),
            ExprKind::ControlLoop { .. } | ExprKind::LoopExit { .. } | ExprKind::Loop { .. } => {
                self.control_expr(e)
            }
            ExprKind::Block(stmts, tail) => self
                .owner_await(stmts, tail)
                .unwrap_or_else(|| self.block(stmts, tail, None)),
            ExprKind::If(c, a, b) => cond(self.expr(c), self.expr(a), self.expr(b)),
            ExprKind::Match(e, arms) => Term::Match(rc(self.expr(e)), self.arms(arms)),
            ExprKind::Handle(h) if h.is_try() => self.try_value(&h.body, &h.errors),
            ExprKind::Tuple(xs) if xs.is_empty() => Term::unit(),
            ExprKind::Tuple(xs) => Term::Tuple(xs.iter().map(|x| self.expr(x)).collect()),
            ExprKind::List(xs) => Term::List(xs.iter().map(|x| self.expr(x)).collect()),
            ExprKind::Record(fs) | ExprKind::Dictionary(fs) => Term::Record(
                fs.iter()
                    .map(|(l, x)| (Name::from(l.as_str()), self.expr(x)))
                    .collect(),
            ),
            ExprKind::Update(base, fs) => fs.iter().fold(self.expr(base), |r, (l, x)| {
                Term::Update(rc(r), l.as_str().into(), rc(self.expr(x)))
            }),
            // `x._tag` compares constructors of types without fields
            ExprKind::Field(x, l) if l.label == "_tag" => {
                Term::app(Term::prim(Prim::TagOf), self.expr(x))
            }
            ExprKind::Field(x, l) => Term::Field(rc(self.expr(x)), l.label.as_str().into()),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.expr(a), self.expr(b));
                binary(*op, a, b)
            }
            ExprKind::Not(x) => Term::app(Term::prim(Prim::Not), self.expr(x)),
            ExprKind::Neg(num, x) => Term::app(Term::prim(Prim::Neg(*num)), self.expr(x)),
            ExprKind::Ignore(x) => Term::Let("_".into(), None, rc(self.expr(x)), rc(Term::unit())),
            ExprKind::Await(x) => Term::Await(rc(self.expr(x))),
            ExprKind::Task(x) => Term::Task(rc(self.delayed_expr(x))),
            ExprKind::Generate {
                body,
                strict,
                sync,
                limit,
            } => self.generate(body, *strict, *sync, limit.as_deref()),
            ExprKind::Handle(h) => Term::Handler(Rc::new(self.handler(h))),
            // a lift does nothing in the model (§3.4); its correctness is G2
            ExprKind::Lift(x, _) => self.expr(x),
            ExprKind::Label(_) => stuck("`Record.label`"),
            ExprKind::Each { .. } | ExprKind::Yield(_) => {
                stuck("a `for` clause outside its `for` expression")
            }
            ExprKind::Unwrap(_) => stuck("`?` on an `Option`, a return from the function,"),
            ExprKind::ReadOwnerEvidence => Term::ReadOwnerEvidence,
            ExprKind::WithOwnerEvidence(owner, inner) => {
                Term::WithOwnerEvidence(rc(self.expr(owner)), rc(self.expr(inner)))
            }
            ExprKind::Within(owner, inner) => {
                Term::ActivateOwner(rc(Term::Var(owner.as_str().into())), rc(self.expr(inner)))
            }
        }
    }

    /// `S.op` with `op : τ₁ →R⟨r;ε⟩ τ₂` is `λx. (ask_S ()).op x` (§1.4):
    /// it looks the service up at its first runtime stage.
    fn operation(
        &mut self,
        service: &str,
        name: &str,
        stages: &[ir::Stage],
        dicts: &[Term],
    ) -> Term {
        let n = ir::operation_arity(stages);
        let xs: Vec<Name> = (0..n).map(|_| self.fresh("op")).collect();
        let ask = Term::app(Term::konst(Const::Ask(Path::parse(service))), Term::unit());
        let op = Term::Field(Rc::new(ask), name.into());
        let call = Term::apps(
            Term::apps(op, dicts.iter().cloned()),
            xs.iter().cloned().map(Term::Var),
        );
        lams(xs, call)
    }

    /// `λp. body`, with a pattern that is not a variable matched inside.
    pub(super) fn param(&mut self, p: &ir::Pat, body: Term) -> Term {
        if let ir::Pat::Bind(x) = p {
            return Term::lam(x, body);
        }
        let x = self.fresh("p");
        let arm = Arm {
            pat: pat(p),
            guard: None,
            body,
        };
        Term::lam(
            &x,
            Term::Match(Rc::new(Term::Var(x.clone())), Rc::from([arm])),
        )
    }

    /// Administrative inert value lets do not commit a suspension, including
    /// a record field, to a monotype before its sole use supplies a rank-two
    /// expectation. Effectful aggregate fields keep their original let.
    pub(super) fn value_let(&mut self, name: Name, value: Term, rest: Term) -> Term {
        inline_suspension(&name, &value, &rest, &mut || self.fresh("value"))
            .unwrap_or_else(|| Term::Let(name, None, Rc::new(value), Rc::new(rest)))
    }

    pub(super) fn stmt(&mut self, s: &Stmt, rest: Term) -> Term {
        let rc = |t: Term| Rc::new(t);
        match s {
            Stmt::Let {
                pat: ir::Pat::Bind(x),
                value: e,
                ..
            } => {
                let value = self.expr(e);
                if let Some(sig) = self.local_scheme(x) {
                    Term::Let(x.as_str().into(), Some(sig), rc(value), rc(rest))
                } else {
                    self.value_let(x.as_str().into(), value, rest)
                }
            }
            Stmt::Var { .. } | Stmt::Assign(..) => stuck("a variable outside a block"),
            Stmt::Let {
                pat: ir::Pat::Wild,
                value: e,
                ..
            }
            | Stmt::Expr(e) => Term::Let("_".into(), None, rc(self.expr(e)), rc(rest)),
            Stmt::Let {
                pat: p, value: e, ..
            } => {
                let arm = Arm {
                    pat: pat(p),
                    guard: None,
                    body: rest,
                };
                Term::Match(rc(self.expr(e)), Rc::from([arm]))
            }
            Stmt::Fun {
                name,
                rec,
                dicts,
                value,
                ..
            } => {
                let value = lams(dicts.iter().map(|d| given(d)), self.expr(value));
                let sig = self.local_scheme(name);
                let name: Name = name.as_str().into();
                if !rec {
                    Term::Let(name, sig, rc(value), rc(rest))
                } else if matches!(value, Term::Lam(..)) {
                    Term::LetRec(name, sig, rc(value), rc(rest))
                } else {
                    stuck("a recursive local that is not a function")
                }
            }
        }
    }

    fn arms(&mut self, arms: &[ir::Arm]) -> Rc<[Arm]> {
        arms.iter()
            .map(|a| Arm {
                pat: pat(&a.pat),
                guard: a.guard.as_ref().map(|g| self.expr(g)),
                body: self.expr(&a.body),
            })
            .collect()
    }

    /// A handler of effects: the function of each operation as it is.
    pub(super) fn handler(&mut self, h: &ir::Handler) -> Handler {
        let effects = self.handled_effects(h);
        Handler {
            effects,
            body: self.expr(&h.body),
            ret: h.ret.as_ref().map(|r| self.handler_return(r)),
            errors: self.arms(&h.errors),
        }
    }
    pub(super) fn handled_effects(&mut self, h: &ir::Handler) -> Vec<Handled> {
        h.effects
            .iter()
            .map(|e| Handled {
                effect: Path::parse(&e.effect),
                ops: e
                    .operations
                    .iter()
                    .map(|o| Op {
                        name: o.name.as_str().into(),
                        class: o.class,
                        dicts: o.dicts,
                        arity: o.arity,
                        covers: o.covers,
                        function: self.expr(&o.function),
                    })
                    .collect(),
            })
            .collect()
    }
}

pub fn pat(p: &ir::Pat) -> Pat {
    match p {
        ir::Pat::Wild => Pat::Wild,
        ir::Pat::Bind(x) => Pat::Var(x.as_str().into()),
        ir::Pat::Lit(l) => lit(l).map_or(Pat::Or(Rc::from([])), Pat::Lit),
        ir::Pat::Tuple(ps) if ps.is_empty() => Pat::Lit(Lit::Unit),
        ir::Pat::Tuple(ps) => Pat::Tuple(ps.iter().map(pat).collect()),
        ir::Pat::List(ps, rest) => Pat::List(
            ps.iter().map(pat).collect(),
            rest.as_ref().map(|r| Rc::new(pat(r))),
        ),
        ir::Pat::Record(fs) => Pat::Record(
            fs.iter()
                .map(|(l, p)| (Name::from(l.as_str()), pat(p)))
                .collect(),
        ),
        // the IR binds a value's dictionaries after its fields; the model
        // holds them first
        ir::Pat::Con(c, ps) => {
            let (fields, dicts) = ps.split_at(ps.len() - c.dicts.min(ps.len()));
            Pat::Con(con(c), dicts.iter().chain(fields).map(pat).collect())
        }
        ir::Pat::Or(ps) => Pat::Or(ps.iter().map(pat).collect()),
    }
}

fn lit(l: &ir::Lit) -> Option<Lit> {
    Some(match l {
        ir::Lit::Int(i) => Lit::Int(*i),
        ir::Lit::Int8(i) => Lit::Int8(*i),
        ir::Lit::Int16(i) => Lit::Int16(*i),
        ir::Lit::Int64(i) => Lit::Int64(*i),
        ir::Lit::UInt8(i) => Lit::UInt8(*i),
        ir::Lit::UInt16(i) => Lit::UInt16(*i),
        ir::Lit::UInt32(i) => Lit::UInt32(*i),
        ir::Lit::UInt64(i) => Lit::UInt64(*i),
        ir::Lit::Float(x) => Lit::Float(*x),
        ir::Lit::Float32(x) => Lit::Float32(*x),
        ir::Lit::String(s) => Lit::String(s.as_str().into()),
        ir::Lit::Bool(b) => Lit::Bool(*b),
        ir::Lit::Unit => Lit::Unit,
        ir::Lit::BigInt(text) => Lit::BigInt(big_literal(text)?),
    })
}

fn big_literal(text: &str) -> Option<num_bigint::BigInt> {
    let (negative, digits) = text.strip_prefix('-').map_or((false, text), |s| (true, s));
    let (radix, digits) = match digits.get(..2).map(str::to_ascii_lowercase).as_deref() {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, digits),
    };
    num_bigint::BigInt::parse_bytes(digits.as_bytes(), radix).map(|n| if negative { -n } else { n })
}

fn binary(op: BinOp, a: Term, b: Term) -> Term {
    let prim = match op {
        // short-circuit
        BinOp::And => return cond(a, b, Term::bool(false)),
        BinOp::Or => return cond(a, Term::bool(true), b),
        BinOp::Eq => Prim::Eq,
        BinOp::NotEq => Prim::NotEq,
        BinOp::Same => Prim::Same,
        BinOp::NotSame => Prim::NotSame,
        BinOp::Lt => Prim::Lt,
        BinOp::Le => Prim::Le,
        BinOp::Gt => Prim::Gt,
        BinOp::Ge => Prim::Ge,
        BinOp::Concat => Prim::Concat,
        BinOp::ListConcat => Prim::ListConcat,
        BinOp::Arith(op, num) => Prim::Arith(op, num),
    };
    Term::apps(Term::prim(prim), [a, b])
}

/// Whether evaluating `e` directly at the current stage performs a runtime step
/// (not counting delayed bodies inside nested lambdas or tasks).
fn has_runtime_step(e: &ir::Expr) -> bool {
    match &e.kind {
        ExprKind::Lambda { .. } | ExprKind::Task(_) => false,
        ExprKind::Generate {
            strict: false,
            sync: false,
            limit,
            ..
        } => limit.as_deref().is_some_and(has_runtime_step),
        ExprKind::Generate {
            strict: false,
            sync: true,
            ..
        }
        | ExprKind::Await(_)
        | ExprKind::Handle(_)
        | ExprKind::Within(..)
        | ExprKind::Loop { .. }
        | ExprKind::ControlLoop { .. } => true,
        ExprKind::App { stage, .. } if *stage != ir::Stage::Pure => true,
        _ => {
            let mut found = false;
            e.each_child(&mut |child| found |= has_runtime_step(child));
            found
        }
    }
}

pub(super) fn is_lang(func: &ir::Expr, item: Lang) -> bool {
    matches!(&func.kind, ExprKind::Global { module, name, .. } if lang::is(item, module, name))
}
