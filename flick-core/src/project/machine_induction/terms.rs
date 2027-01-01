//! The terms of a description as terms of the prover. A description tells what
//! a value is made of by its parts, and the prover by its cases.

use std::rc::Rc;

use flick_ir::{Arith, BinOp, Lit, Num};
use flick_spec::{Con, Given, Place, Term, Unsupported};

use super::shape::{Shape, Shapes};
use crate::logic::contract::{Arm, IntBinOp, IntCmpOp, Pat, Term as Goal, TermKind};
use crate::logic::{Ctor, TUPLES};
use crate::source::Span;

/// What the state of a description stands for in a proof: one of these parts.
pub const BEFORE: usize = 0;
pub const AFTER: usize = 1;
pub const COMMANDS: usize = 2;
/// The one state that a condition of a state is about.
pub const STATE: usize = 3;

/// The state before a step, the one after it, or its commands.
pub fn known(part: usize) -> Term {
    Term::Given(Given::State).item(part)
}

/// What a proof knows nothing of, and so takes to be anything: each is one more
/// parameter.
pub type Free = Vec<(Term, Shape)>;

pub struct Terms<'s, 'm> {
    pub shapes: &'s Shapes<'m>,
    /// Of the state.
    pub state: Shape,
    pub input: Shape,
    pub commands: Shape,
    pub free: Free,
    /// What is read now.
    pub span: Span,
    /// Whether it is a condition, which computes over the whole numbers. The
    /// program wraps around, so the prover has to show that it never does.
    pub clause: bool,
}

type Read<T> = Result<T, Unsupported>;

pub fn refused(what: impl Into<String>) -> Unsupported {
    Unsupported {
        what: what.into(),
        at: Place::default(),
    }
}

pub fn parameter(at: usize) -> Rc<str> {
    format!("free{at}").into()
}

impl Terms<'_, '_> {
    pub fn at(&self, kind: TermKind) -> Goal {
        Goal::new(kind, self.span)
    }

    pub fn var(&self, name: &str) -> Goal {
        self.at(TermKind::Var(name.into()))
    }

    pub fn constant(&self, value: bool) -> Goal {
        self.at(TermKind::BoolLit(value))
    }

    /// The constructor of a type over `fields`.
    pub fn made(&self, ctor: Ctor, fields: impl IntoIterator<Item = Goal>) -> Goal {
        let con = self.at(TermKind::Con(Rc::new(ctor)));
        fields.into_iter().fold(con, |func, arg| {
            self.at(TermKind::App {
                func: Rc::new(func),
                arg: Rc::new(arg),
                arg_first: false,
            })
        })
    }

    pub fn case(&self, of: Goal, arms: Vec<(Pat, Goal)>) -> Goal {
        let arms = arms.into_iter().map(|(pat, body)| Arm { pat, body });
        self.at(TermKind::Match(Rc::new(of), arms.collect()))
    }

    pub fn choose(&self, test: Goal, yes: Goal, no: Goal) -> Goal {
        self.at(TermKind::If(Rc::new(test), Rc::new(yes), Rc::new(no)))
    }

    /// `body` with a value for a name.
    pub fn bind(&self, name: &str, value: Goal, body: &Goal) -> Goal {
        self.at(TermKind::Let(
            name.into(),
            Rc::new(value),
            Rc::new(body.clone()),
        ))
    }

    fn and(&self, left: Goal, right: Goal) -> Goal {
        self.at(TermKind::And(Rc::new(left), Rc::new(right)))
    }

    /// The field `at` of a value of this constructor.
    fn part(&self, of: Goal, ctor: Ctor, at: usize) -> Goal {
        let mut fields = vec![Pat::Wild; ctor.arity];
        fields[at] = Pat::Bind("part".into());
        self.case(
            of,
            vec![(Pat::Con(Rc::new(ctor), fields), self.var("part"))],
        )
    }

    /// A value that the proof is given, or a part of one.
    pub fn path(&self, term: &Term) -> Read<Option<(Goal, Shape)>> {
        let lost = || refused(format!("`{term}`, a part of a type that it does not know"));
        Ok(Some(match term {
            Term::Item(of, part) if **of == Term::Given(Given::State) => match *part {
                BEFORE => (self.var("before"), self.state.clone()),
                AFTER => (self.var("after"), self.state.clone()),
                STATE => (self.var("state"), self.state.clone()),
                _ => (self.var("commands"), self.commands.clone()),
            },
            Term::Given(Given::Input) => (self.var("input"), self.input.clone()),
            Term::Field(of, label) => {
                let Some((of, shape)) = self.path(of)? else {
                    return Ok(None);
                };
                let Shape::Record(mut fields) = shape else {
                    return Err(lost());
                };
                let at = fields.iter().position(|(name, _)| name == label);
                let at = at.ok_or_else(lost)?;
                let part = self.part(of, tuple(fields.len()), at);
                (part, fields.swap_remove(at).1)
            }
            Term::Item(of, at) => {
                let Some((of, shape)) = self.path(of)? else {
                    return Ok(None);
                };
                match shape {
                    Shape::Tuple(mut items) if *at < items.len() => {
                        let part = self.part(of, tuple(items.len()), *at);
                        (part, items.swap_remove(*at))
                    }
                    _ => return Err(lost()),
                }
            }
            Term::Part(of, con, at) => {
                let Some((of, shape)) = self.path(of)? else {
                    return Ok(None);
                };
                let mut fields = self.fields(con, &shape).ok_or_else(lost)?;
                if *at >= fields.len() {
                    return Err(lost());
                }
                let part = self.part(of, ctor(con, fields.len()), *at);
                (part, fields.swap_remove(*at))
            }
            _ => return Ok(None),
        }))
    }

    fn fields(&self, con: &Con, shape: &Shape) -> Option<Vec<Shape>> {
        let Shape::Data(key, args) = shape else {
            return None;
        };
        let made = self.shapes.constructors(key, args).into_iter();
        let mut made = made.filter(|(name, _)| *name == con.name);
        made.next().map(|(_, fields)| fields)
    }

    /// Anything of this type, and the same for the same term. Code that is not
    /// read has the same words for other arguments, so each place of it is anew.
    /// A condition of a state has none: it is asked of two states, which may
    /// differ there.
    fn anything(&mut self, term: &Term, shape: &Shape) -> Read<Goal> {
        if holds(term, &known(STATE)) {
            return Err(refused(format!(
                "`{term}`, of values that it does not look into"
            )));
        }
        let mut known = self.free.iter();
        let at = (term.unknown().is_none())
            .then(|| known.position(|(of, as_)| of == term && as_ == shape))
            .flatten();
        let at = at.unwrap_or_else(|| {
            self.free.push((term.clone(), shape.clone()));
            self.free.len() - 1
        });
        Ok(self.var(&parameter(at)))
    }

    pub fn value(&mut self, term: &Term, shape: &Shape) -> Read<Goal> {
        match shape {
            Shape::Int => return self.int(term),
            Shape::Bool => return self.bool(term),
            _ => {}
        }
        if let Some((value, _)) = self.path(term)? {
            return Ok(value);
        }
        match (term, shape) {
            (Term::If(test, yes, no), _) => {
                let test = self.bool(test)?;
                let (yes, no) = (self.value(yes, shape)?, self.value(no, shape)?);
                Ok(self.choose(test, yes, no))
            }
            (Term::Unsupported(why), _) => Err(why.clone()),
            (_, Shape::Opaque(_) | Shape::Of(_)) => self.anything(term, shape),
            (Term::Con(con, parts), Shape::Data(..)) => {
                let fields = self.fields(con, shape).unwrap_or_default();
                if fields.len() != parts.len() {
                    return Err(refused(format!("`{term}`")));
                }
                let parts = parts.iter().zip(&fields);
                let parts: Vec<Goal> = parts
                    .map(|(part, shape)| self.value(part, shape))
                    .collect::<Read<_>>()?;
                Ok(self.made(ctor(con, parts.len()), parts))
            }
            (Term::Record(parts), Shape::Record(fields)) => {
                let parts: Option<Vec<_>> = (fields.iter())
                    .map(|(label, shape)| {
                        let (_, part) = parts.iter().find(|(name, _)| name == label)?;
                        Some((part, shape))
                    })
                    .collect();
                let parts = parts.ok_or_else(|| refused(format!("`{term}`")))?;
                self.tuple(&parts)
            }
            (Term::Tuple(parts), Shape::Tuple(items)) => {
                let parts: Vec<_> = parts.iter().zip(items).collect();
                self.tuple(&parts)
            }
            _ => Err(refused(format!("`{term}`"))),
        }
    }

    fn tuple(&mut self, parts: &[(&Term, &Shape)]) -> Read<Goal> {
        let values = parts.iter().map(|(part, shape)| self.value(part, shape));
        let values: Vec<Goal> = values.collect::<Read<_>>()?;
        Ok(self.made(tuple(values.len()), values))
    }

    fn int(&mut self, term: &Term) -> Read<Goal> {
        let num = if self.clause { Num::BigInt } else { Num::Int };
        Ok(match term {
            Term::Lit(Lit::Int(n)) => self.at(TermKind::IntLit(i128::from(*n))),
            Term::Lit(Lit::BigInt(digits)) if self.clause => {
                let n = digits.parse();
                self.at(TermKind::IntLit(
                    n.map_err(|_| refused(format!("{term}, a number this large")))?,
                ))
            }
            Term::Binary(BinOp::Arith(op @ (Arith::Add | Arith::Sub), of), left, right)
                if *of == num =>
            {
                let op = if *op == Arith::Add {
                    IntBinOp::Add
                } else {
                    IntBinOp::Sub
                };
                let (left, right) = (self.int(left)?, self.int(right)?);
                self.at(TermKind::IntBin(op, Rc::new(left), Rc::new(right)))
            }
            Term::Neg(of, value) if *of == num => {
                let value = self.int(value)?;
                self.at(TermKind::IntNeg(Rc::new(value)))
            }
            Term::If(test, yes, no) => {
                let test = self.bool(test)?;
                let (yes, no) = (self.int(yes)?, self.int(no)?);
                self.choose(test, yes, no)
            }
            Term::Unsupported(why) => return Err(why.clone()),
            _ => match self.path(term)? {
                Some((value, Shape::Int)) => value,
                _ => return Err(refused(format!("`{term}`"))),
            },
        })
    }

    pub fn bool(&mut self, term: &Term) -> Read<Goal> {
        Ok(match term {
            Term::Lit(Lit::Bool(value)) => self.constant(*value),
            Term::Not(value) => {
                let value = self.bool(value)?;
                self.at(TermKind::Not(Rc::new(value)))
            }
            Term::Is(of, con) => {
                let Some((of, shape)) = self.path(of)? else {
                    return Err(refused(format!("`{term}`")));
                };
                let fields = self.fields(con, &shape);
                let arity = fields.ok_or_else(|| refused(format!("`{term}`")))?.len();
                let is = Pat::Con(Rc::new(ctor(con, arity)), vec![Pat::Wild; arity]);
                let arms = vec![(is, self.constant(true)), (Pat::Wild, self.constant(false))];
                self.case(of, arms)
            }
            Term::If(test, yes, no) => {
                let test = self.bool(test)?;
                let (yes, no) = (self.bool(yes)?, self.bool(no)?);
                self.choose(test, yes, no)
            }
            Term::Binary(BinOp::And, left, right) => {
                let (left, right) = (self.bool(left)?, self.bool(right)?);
                self.and(left, right)
            }
            Term::Binary(BinOp::Or, left, right) => {
                let (left, right) = (self.bool(left)?, self.bool(right)?);
                self.at(TermKind::Or(Rc::new(left), Rc::new(right)))
            }
            Term::Binary(BinOp::Eq | BinOp::Same, left, right) => self.same(term, left, right)?,
            Term::Binary(BinOp::NotEq | BinOp::NotSame, left, right) => {
                let same = self.same(term, left, right)?;
                self.at(TermKind::Not(Rc::new(same)))
            }
            Term::Binary(op, left, right) => {
                let op = match op {
                    BinOp::Lt => IntCmpOp::Lt,
                    BinOp::Le => IntCmpOp::Le,
                    BinOp::Gt => IntCmpOp::Gt,
                    BinOp::Ge => IntCmpOp::Ge,
                    _ => return Err(refused(format!("`{term}`"))),
                };
                let (left, right) = (self.int(left)?, self.int(right)?);
                self.at(TermKind::IntCmp(op, Rc::new(left), Rc::new(right)))
            }
            Term::Unsupported(why) => return Err(why.clone()),
            _ => match self.path(term)? {
                Some((value, Shape::Bool)) => value,
                _ => return Err(refused(format!("`{term}`"))),
            },
        })
    }

    fn same(&mut self, term: &Term, left: &Term, right: &Term) -> Read<Goal> {
        let shape = match (self.path(left)?, self.path(right)?) {
            (Some((_, shape)), _) | (_, Some((_, shape))) => shape,
            _ => Shape::Int,
        };
        // what it is for two texts, nobody knows, but it is one of the two
        if matches!(shape, Shape::Opaque(_) | Shape::Of(_)) {
            return self.anything(term, &Shape::Bool);
        }
        let (left, right) = (self.value(left, &shape)?, self.value(right, &shape)?);
        self.equal(left, right, &shape)
            .ok_or_else(|| refused(format!("`{term}`, of values that it does not look into")))
    }

    /// Whether two values are equal, part by part.
    fn equal(&self, left: Goal, right: Goal, shape: &Shape) -> Option<Goal> {
        let (left, right) = (Rc::new(left), Rc::new(right));
        let made = match shape {
            Shape::Int => return Some(self.at(TermKind::IntCmp(IntCmpOp::Eq, left, right))),
            Shape::Bool => {
                return Some(self.at(TermKind::BoolEq {
                    eq: true,
                    lhs: left,
                    rhs: right,
                }));
            }
            Shape::Opaque(_) | Shape::Of(_) => return None,
            Shape::Record(fields) => {
                let fields: Vec<Shape> = fields.iter().map(|(_, one)| one.clone()).collect();
                vec![(tuple(fields.len()), fields)]
            }
            Shape::Tuple(items) => vec![(tuple(items.len()), items.clone())],
            Shape::Data(key, args) => {
                let made = self.shapes.constructors(key, args).into_iter();
                made.map(|(name, fields)| (of_key(key, name, fields.len()), fields))
                    .collect()
            }
        };
        let arms = made.iter().map(|(ctor, fields)| {
            let names = |side: &str| -> Vec<String> {
                (0..fields.len()).map(|i| format!("{side}{i}")).collect()
            };
            let (lefts, rights) = (names("left"), names("right"));
            let bound = |names: &[String]| {
                let fields = names.iter().map(|name| Pat::Bind(name.as_str().into()));
                Pat::Con(Rc::new(ctor.clone()), fields.collect())
            };
            let mut each = self.constant(true);
            for ((l, r), shape) in lefts.iter().zip(&rights).zip(fields) {
                let same = self.equal(self.var(l), self.var(r), shape)?;
                each = self.and(each, same);
            }
            let mut inner = vec![(bound(&rights), each)];
            if made.len() > 1 {
                inner.push((Pat::Wild, self.constant(false)));
            }
            Some((bound(&lefts), self.case((*right).clone(), inner)))
        });
        let arms: Option<Vec<_>> = arms.collect();
        Some(self.case((*left).clone(), arms?))
    }
}

fn holds(term: &Term, part: &Term) -> bool {
    term == part || term.children().into_iter().any(|child| holds(child, part))
}

pub fn tuple(arity: usize) -> Ctor {
    Ctor {
        module: TUPLES.into(),
        ty: "Tuple".into(),
        name: "(,)".into(),
        arity,
    }
}

pub fn of_key(key: &(String, String), name: String, arity: usize) -> Ctor {
    Ctor {
        module: key.0.clone(),
        ty: key.1.clone(),
        name,
        arity,
    }
}

fn ctor(con: &Con, arity: usize) -> Ctor {
    Ctor {
        module: con.module.clone(),
        ty: con.ty.clone(),
        name: con.name.clone(),
        arity,
    }
}
