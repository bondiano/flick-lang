//! A law read at a named dictionary: each method and superclass the law
//! names is the field the dictionary actually holds. The dictionary is
//! followed through its definition (an alias of another value, a builder
//! applied to its arguments, a `let`) to the `dictionary { … }` that builds
//! it, and a field is read with the builder's arguments in place. So a
//! lemma about `constant_hash` proves a law of `mk equality constant_hash`
//! and of nothing else. A dictionary with no such definition, as one a
//! parameter or a module argument supplies at run time, is refused.

use std::rc::Rc;

use flick_ir::{Dict, Expr, ExprKind, ItemKind, Lit, Pat as IrPat, Stage, Stmt};

use super::Lower;
use crate::logic::{self, Arm, Def, Equation, Goal, Pat, Refused, Statement, Term};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::types::{Ref, named_subject};

/// The steps a reading may take, each an unfolding, a `let` or an
/// application: a chain of builders ends well within it, a cycle does not.
const STEPS: u32 = 4096;

impl Lower<'_> {
    /// The dictionary a bundle is about: the top-level value it names, or the
    /// instance its constraint resolved to.
    pub(super) fn subject(&self, goal: &Node) -> Option<Dict> {
        let Some(from) = named_subject(goal) else {
            return self.dictionaries(goal.range()).into_iter().next();
        };
        match self.typing.names.get(&from.range()) {
            Some(Ref::Value { module, name }) => Some(Dict::Value {
                module: module.clone(),
                name: name.clone(),
            }),
            _ => None,
        }
    }
}

/// Whether `dict` is a named dictionary or a superclass field of one.
pub(super) fn named(dict: &Dict) -> bool {
    match dict {
        Dict::Value { .. } => true,
        Dict::Super { dict, .. } => named(dict),
        _ => false,
    }
}

/// An expression with the scope it is read in. A function some of whose
/// parameters are bound already has `applied` of them in its scope.
#[derive(Clone)]
struct Closure<'p> {
    expr: &'p Expr,
    scope: Scope<'p>,
    applied: usize,
}

/// The bindings in scope, innermost first.
type Scope<'p> = Option<Rc<Bound<'p>>>;

struct Bound<'p> {
    name: &'p str,
    value: Closure<'p>,
    outer: Scope<'p>,
}

fn lookup<'p>(scope: &Scope<'p>, name: &str) -> Option<Closure<'p>> {
    let mut at = scope.as_deref();
    while let Some(bound) = at {
        if bound.name == name {
            return Some(bound.value.clone());
        }
        at = bound.outer.as_deref();
    }
    None
}

fn bind<'p>(scope: &Scope<'p>, name: &'p str, value: Closure<'p>) -> Rc<Bound<'p>> {
    Rc::new(Bound {
        name,
        value,
        outer: scope.clone(),
    })
}

fn closed(expr: &Expr) -> Closure<'_> {
    Closure {
        expr,
        scope: None,
        applied: 0,
    }
}

/// How a message names a dictionary.
fn shown(dict: &Dict) -> String {
    match dict {
        Dict::Value { module, name } => format!("`{module}.{name}`"),
        Dict::Super { dict, class } => format!("the `{class}` of {}", shown(dict)),
        _ => "the dictionary".into(),
    }
}

/// Reads the methods of named dictionaries in the statements of laws.
pub(super) struct Reading<'p> {
    program: &'p dyn logic::Program,
    span: Span,
    steps: u32,
}

impl<'p> Reading<'p> {
    pub(super) fn new(program: &'p dyn logic::Program, span: Span) -> Self {
        Reading {
            program,
            span,
            steps: STEPS,
        }
    }

    /// `statement` with each method of a named dictionary the field the
    /// dictionary holds for it.
    pub(super) fn statement(&mut self, mut statement: Statement) -> Result<Statement, Refused> {
        for (_, equation) in &mut statement.premises {
            self.equation(equation)?;
        }
        if let Goal::Equal(equation) = &mut statement.goal {
            self.equation(equation)?;
        }
        Ok(statement)
    }

    fn equation(&mut self, equation: &mut Equation) -> Result<(), Refused> {
        equation.left = self.read(&equation.left)?;
        equation.right = self.read(&equation.right)?;
        Ok(())
    }

    fn read(&mut self, t: &Term) -> Result<Term, Refused> {
        let both = |r: &mut Self, a: &Term, b: &Term| -> Result<_, Refused> {
            Ok((Rc::new(r.read(a)?), Rc::new(r.read(b)?)))
        };
        Ok(match t {
            Term::Def(d) => match &**d {
                Def::Method { dict, name } if named(dict) => self.method(dict, name)?,
                _ => t.clone(),
            },
            Term::Lam(x, body) => Term::Lam(x.clone(), Rc::new(self.read(body)?)),
            Term::App(f, a) => {
                let (f, a) = both(self, f, a)?;
                Term::App(f, a)
            }
            Term::Let(x, value, body) => {
                let (value, body) = both(self, value, body)?;
                Term::Let(x.clone(), value, body)
            }
            Term::Match(scrutinee, arms) => {
                let arms = (arms.iter())
                    .map(|arm| {
                        Ok(Arm {
                            pat: arm.pat.clone(),
                            body: self.read(&arm.body)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Refused>>()?;
                Term::Match(Rc::new(self.read(scrutinee)?), arms.into())
            }
            Term::Var(_) | Term::Lit(_) | Term::Con(_) => t.clone(),
        })
    }

    fn refuse<T>(&self, why: String) -> Result<T, Refused> {
        Err(Refused {
            span: self.span,
            why,
        })
    }

    fn step(&mut self) -> Result<(), Refused> {
        if self.steps == 0 {
            return self.refuse(format!(
                "reading the dictionary takes more than {STEPS} steps; a dictionary \
                 that is built from itself is outside the domain"
            ));
        }
        self.steps -= 1;
        Ok(())
    }

    /// The method `name` of `dict`: the term of the field that holds it.
    fn method(&mut self, dict: &Dict, name: &str) -> Result<Term, Refused> {
        let field = self.field(dict, name)?;
        self.term(&field, &mut Vec::new())
    }

    /// The field `name` of the dictionary `dict` is.
    fn field(&mut self, dict: &Dict, name: &str) -> Result<Closure<'p>, Refused> {
        let built = match dict {
            Dict::Value { module, name } => closed(self.definition(module, name)?),
            Dict::Super { dict: inner, class } => self.field(inner, &format!("${class}"))?,
            _ => return self.refuse(format!("{} has no definition to read", shown(dict))),
        };
        let built = self.whnf(built)?;
        let ExprKind::Dictionary(fields) = &built.expr.kind else {
            return self.refuse(format!(
                "{} is built by no `dictionary {{ … }}` a proof reads",
                shown(dict)
            ));
        };
        match fields.iter().find(|(field, _)| field == name) {
            Some((_, expr)) => Ok(Closure {
                expr,
                scope: built.scope,
                applied: 0,
            }),
            None => self.refuse(format!(
                "{} holds no field `{}`; a default method is not read yet",
                shown(dict),
                name.trim_start_matches('$')
            )),
        }
    }

    /// The body of the top-level value `module.name`.
    fn definition(&mut self, module: &str, name: &str) -> Result<&'p Expr, Refused> {
        self.step()?;
        match self.program.item(module, name).map(|item| &item.kind) {
            Some(ItemKind::Value { body, dicts, .. }) if dicts.is_empty() => Ok(body),
            Some(ItemKind::Value { .. }) => self.refuse(format!(
                "`{module}.{name}` takes dictionaries, which a proof does not pass yet"
            )),
            Some(ItemKind::Foreign(_)) => self.refuse(format!(
                "`{module}.{name}` is foreign code, which the domain does not admit"
            )),
            Some(_) => self.refuse(format!(
                "`{module}.{name}` is no definition a proof unfolds"
            )),
            None => self.refuse(format!(
                "the definition of `{module}.{name}` is not available to this proof: a \
                 dictionary supplied at run time has no definition to read"
            )),
        }
    }

    /// `c` with its head unfolded, its `let`s bound and its applications
    /// done, down to a value: a dictionary or a function.
    fn whnf(&mut self, c: Closure<'p>) -> Result<Closure<'p>, Refused> {
        self.step()?;
        match &c.expr.kind {
            ExprKind::Local(x) => match lookup(&c.scope, x) {
                Some(value) => self.whnf(value),
                None => self.refuse(format!("`{x}` is a parameter, which has no definition")),
            },
            ExprKind::Global { module, name, .. } => {
                let body = self.definition(module, name)?;
                self.whnf(closed(body))
            }
            ExprKind::Block(stmts, result) => {
                let mut scope = c.scope;
                for stmt in stmts {
                    let Stmt::Let {
                        pat: IrPat::Bind(name),
                        value,
                        ..
                    } = stmt
                    else {
                        return self.refuse(
                            "only `let name = value` is read on the way to a dictionary".into(),
                        );
                    };
                    let value = Closure {
                        expr: value,
                        scope: scope.clone(),
                        applied: 0,
                    };
                    scope = Some(bind(&scope, name, value));
                }
                self.whnf(Closure {
                    expr: result,
                    scope,
                    applied: 0,
                })
            }
            ExprKind::App {
                func,
                arg,
                stage: Stage::Pure,
                ..
            } => {
                let arg = Closure {
                    expr: arg,
                    scope: c.scope.clone(),
                    applied: 0,
                };
                let f = self.whnf(Closure {
                    expr: func,
                    scope: c.scope,
                    applied: 0,
                })?;
                self.apply(f, arg)
            }
            ExprKind::App { .. } => self.refuse("a call with effects is outside the domain".into()),
            _ => Ok(c),
        }
    }

    /// The function `f` applied to `arg`.
    fn apply(&mut self, f: Closure<'p>, arg: Closure<'p>) -> Result<Closure<'p>, Refused> {
        let ExprKind::Lambda { params, body } = &f.expr.kind else {
            return self.refuse("a dictionary is built by applying what is no function".into());
        };
        let Some(param) = params.get(f.applied) else {
            return self.refuse("a function is applied to more arguments than it takes".into());
        };
        if param.stage != Stage::Pure {
            return self.refuse("a function with effects is outside the domain".into());
        }
        let scope = match &param.pat {
            IrPat::Bind(name) => Some(bind(&f.scope, name, arg)),
            // `()` has one value: matching it binds nothing and never fails
            IrPat::Wild | IrPat::Lit(Lit::Unit) => f.scope,
            _ => return self.refuse("a parameter pattern is not supported in a proof".into()),
        };
        if f.applied + 1 < params.len() {
            return Ok(Closure {
                expr: f.expr,
                scope,
                applied: f.applied + 1,
            });
        }
        self.whnf(Closure {
            expr: body,
            scope,
            applied: 0,
        })
    }

    /// The term of `c`, each variable of its scope replaced by the term
    /// of its value; `bound` are those its own binders shadow.
    fn term(&mut self, c: &Closure<'p>, bound: &mut Vec<Rc<str>>) -> Result<Term, Refused> {
        self.step()?;
        let t = logic::term(c.expr)?;
        self.close(&t, &c.scope, bound)
    }

    fn close(
        &mut self,
        t: &Term,
        scope: &Scope<'p>,
        bound: &mut Vec<Rc<str>>,
    ) -> Result<Term, Refused> {
        Ok(match t {
            Term::Var(x) if !bound.contains(x) => match lookup(scope, x) {
                Some(value) => self.term(&value, &mut Vec::new())?,
                None => t.clone(),
            },
            Term::Lam(x, body) => {
                bound.push(x.clone());
                let body = self.close(body, scope, bound);
                bound.pop();
                Term::Lam(x.clone(), Rc::new(body?))
            }
            Term::App(f, a) => Term::App(
                Rc::new(self.close(f, scope, bound)?),
                Rc::new(self.close(a, scope, bound)?),
            ),
            Term::Let(x, value, body) => {
                let value = self.close(value, scope, bound)?;
                bound.push(x.clone());
                let body = self.close(body, scope, bound);
                bound.pop();
                Term::Let(x.clone(), Rc::new(value), Rc::new(body?))
            }
            Term::Match(scrutinee, arms) => {
                let scrutinee = self.close(scrutinee, scope, bound)?;
                let mut out = Vec::with_capacity(arms.len());
                for arm in arms.iter() {
                    let before = bound.len();
                    binders(&arm.pat, bound);
                    let body = self.close(&arm.body, scope, bound);
                    bound.truncate(before);
                    out.push(Arm {
                        pat: arm.pat.clone(),
                        body: body?,
                    });
                }
                Term::Match(Rc::new(scrutinee), out.into())
            }
            Term::Var(_) | Term::Lit(_) | Term::Con(_) | Term::Def(_) => t.clone(),
        })
    }
}

fn binders(pat: &Pat, out: &mut Vec<Rc<str>>) {
    match pat {
        Pat::Bind(x) => out.push(x.clone()),
        Pat::Con(_, fields) => fields.iter().for_each(|f| binders(f, out)),
        Pat::Wild | Pat::Lit(_) => {}
    }
}
