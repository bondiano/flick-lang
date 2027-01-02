//! Whether a term that no checker has seen gives a value in every run.
//!
//! The terms of a program went through the type checker, and a replacement did
//! not. The kernel compares values, so it does not look at what a term computes
//! and drops: `let x = match b with | true -> 1` before `y` equals `y` there, and
//! fails in a program where `b` is `false`. A term with a type, whose matches are
//! exhaustive, ends with a value: `terminates` in
//! `formal/Formal/Proofs/Fundamental.lean`.
//!
//! A `let` has one type here, so a term that uses one name at two types is
//! refused.

use std::rc::Rc;

use flick_ir::Lit;

use crate::logic::contract::{LangTypes, declare_v1};
use crate::logic::term::{Ctor, Pat, Refused, Term};
use crate::logic::{Admitted, Data, DataDecl, Def, Literal, Program, TUPLES, Ty};
use crate::source::Span;

/// What one term may cost: a match can ask for a number of cases that is
/// exponential in its size.
const STEPS: u64 = 100_000;

const WILD: &Pat = &Pat::Wild;
/// The constructor of a tuple.
const TUPLE: &str = "(,)";

type Locals = Vec<(Rc<str>, Ty)>;

/// Whether `t` has the type `ty` where `locals` are bound, and covers every case
/// of its matches. `defs` are the definitions it reaches. The data types it
/// names are added to `data`. Gives back how much work that took.
pub(super) fn check(
    (t, ty): (&Term, &Ty),
    locals: &[(Rc<str>, Ty)],
    defs: &Admitted,
    data: &mut Data,
    (program, lang): (&dyn Program, &LangTypes),
    span: Span,
) -> Result<u64, Refused> {
    let mut typing = Typing::new(data, (program, lang), STEPS);
    (typing.define(defs))
        .and_then(|()| typing.holds((t, ty), locals))
        .map(|()| STEPS - typing.left())
        .map_err(|why| Refused { span, why })
}

pub(super) struct Typing<'a> {
    program: &'a dyn Program,
    lang: &'a LangTypes,
    data: &'a mut Data,
    /// The innermost last.
    locals: Locals,
    /// The types of the definitions, in the order admitted.
    defs: Vec<(Rc<Def>, Ty)>,
    /// The types not known at first. Number `n` is written as the variable
    /// `?n`, a name that no source spells.
    solved: Vec<Option<Ty>>,
    steps: u64,
}

/// One case of a type.
enum Case {
    Lit(Literal),
    Con(String),
}

impl<'a> Typing<'a> {
    pub(super) fn new(
        data: &'a mut Data,
        (program, lang): (&'a dyn Program, &'a LangTypes),
        steps: u64,
    ) -> Self {
        Typing {
            program,
            lang,
            data,
            locals: Vec::new(),
            defs: Vec::new(),
            solved: Vec::new(),
            steps,
        }
    }

    /// Finds the types of `defs`, which the terms to check may name.
    pub(super) fn define(&mut self, defs: &Admitted) -> Result<(), String> {
        for (def, body) in defs.defs() {
            let ty = self.infer(body)?;
            let ty = self.known(&ty)?;
            self.defs.push((def.clone(), ty));
        }
        Ok(())
    }

    /// Whether `t` has the type `ty` where `locals` are bound.
    pub(super) fn holds(
        &mut self,
        (t, ty): (&Term, &Ty),
        locals: &[(Rc<str>, Ty)],
    ) -> Result<(), String> {
        self.locals = locals.to_vec();
        let found = self.infer(t)?;
        self.same(&found, ty)
    }

    /// A type for each of `open`, for which each term has the type beside it and
    /// the two types of `ends` are one.
    pub(super) fn choose(
        &mut self,
        open: &[String],
        terms: &[(&Term, &Ty)],
        ends: (&Ty, &Ty),
        locals: &[(Rc<str>, Ty)],
    ) -> Result<Vec<Ty>, String> {
        let chosen: Vec<_> = open.iter().map(|_| self.unknown()).collect();
        self.same(&ends.0.instantiate(open, &chosen), ends.1)?;
        for (t, ty) in terms {
            self.holds((t, &ty.instantiate(open, &chosen)), locals)?;
        }
        let chosen = chosen.iter().map(|ty| self.known(ty));
        let chosen = chosen.collect::<Result<Vec<_>, _>>()?;
        let left = |ty: &Ty| ty.to_string().contains('?');
        if chosen.iter().any(left) {
            return Err("any type will do".into());
        }
        Ok(chosen)
    }

    /// How much more it may cost. Nothing is known once this is zero.
    pub(super) fn left(&self) -> u64 {
        self.steps
    }

    fn step(&mut self) -> Result<(), String> {
        self.steps = (self.steps.checked_sub(1)).ok_or("its types and matches take too long")?;
        Ok(())
    }

    fn unknown(&mut self) -> Ty {
        self.solved.push(None);
        Ty::Rigid(format!("?{}", self.solved.len() - 1))
    }

    /// `ty`, or what it was found to be.
    fn head(&self, ty: &Ty) -> Ty {
        let mut ty = ty;
        while let Some(Some(found)) = number(ty).map(|n| &self.solved[n]) {
            ty = found;
        }
        ty.clone()
    }

    /// `ty` with everything found out put in.
    fn known(&mut self, ty: &Ty) -> Result<Ty, String> {
        self.step()?;
        Ok(match self.head(ty) {
            Ty::Fun(a, b) => Ty::Fun(Box::new(self.known(&a)?), Box::new(self.known(&b)?)),
            Ty::Data { module, name, args } => Ty::Data {
                module,
                name,
                args: (args.iter())
                    .map(|arg| self.known(arg))
                    .collect::<Result<_, _>>()?,
            },
            ty => ty,
        })
    }

    /// `ty` of a definition at a use: what is open in it is chosen anew.
    fn fresh(&mut self, ty: &Ty, chosen: &mut Vec<(usize, Ty)>) -> Ty {
        match ty {
            Ty::Fun(a, b) => Ty::Fun(
                Box::new(self.fresh(a, chosen)),
                Box::new(self.fresh(b, chosen)),
            ),
            Ty::Data { module, name, args } => Ty::Data {
                module: module.clone(),
                name: name.clone(),
                args: args.iter().map(|arg| self.fresh(arg, chosen)).collect(),
            },
            _ => {
                let Some(open) = number(ty) else {
                    return ty.clone();
                };
                if let Some((_, ty)) = chosen.iter().find(|(n, _)| *n == open) {
                    return ty.clone();
                }
                let ty = self.unknown();
                chosen.push((open, ty.clone()));
                ty
            }
        }
    }

    fn same(&mut self, a: &Ty, b: &Ty) -> Result<(), String> {
        self.step()?;
        let (a, b) = (self.head(a), self.head(b));
        match (number(&a), number(&b)) {
            (Some(n), Some(m)) if n == m => return Ok(()),
            (Some(n), _) => return self.solve(n, b),
            (_, Some(m)) => return self.solve(m, a),
            _ => {}
        }
        match (&a, &b) {
            (Ty::Bool, Ty::Bool) | (Ty::Int, Ty::Int) => Ok(()),
            (Ty::Rigid(x), Ty::Rigid(y)) if x == y => Ok(()),
            (Ty::Fun(a, b), Ty::Fun(c, d)) => {
                self.same(a, c)?;
                self.same(b, d)
            }
            (
                Ty::Data { module, name, args },
                Ty::Data {
                    module: m,
                    name: n,
                    args: others,
                },
            ) if (module, name, args.len()) == (m, n, others.len()) => {
                (args.iter().zip(others)).try_for_each(|(a, b)| self.same(a, b))
            }
            _ => Err(format!("it has a part of type `{a}` in place of `{b}`")),
        }
    }

    fn solve(&mut self, n: usize, ty: Ty) -> Result<(), String> {
        if self.mentions(&ty, n)? {
            return Err("it has a part with an infinite type".into());
        }
        self.solved[n] = Some(ty);
        Ok(())
    }

    fn mentions(&mut self, ty: &Ty, n: usize) -> Result<bool, String> {
        self.step()?;
        match self.head(ty) {
            Ty::Fun(a, b) => Ok(self.mentions(&a, n)? || self.mentions(&b, n)?),
            Ty::Data { args, .. } => {
                for arg in &args {
                    if self.mentions(arg, n)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ty => Ok(number(&ty) == Some(n)),
        }
    }

    fn infer(&mut self, t: &Term) -> Result<Ty, String> {
        match t {
            Term::Var(x) => {
                let found = self.locals.iter().rfind(|(name, _)| name == x);
                let (_, ty) = found.ok_or_else(|| format!("`{x}` is not bound"))?;
                Ok(ty.clone())
            }
            Term::Lit(literal) => self.literal(literal),
            Term::Con(constructor) => {
                let (fields, built) = self.constructor(constructor)?;
                Ok(fields.into_iter().rfold(built, |result, field| {
                    Ty::Fun(Box::new(field), Box::new(result))
                }))
            }
            Term::Def(def) => {
                let found = self.defs.iter().find(|(d, _)| d == def);
                let (_, ty) = found.ok_or("it names a definition that is not admitted")?;
                let ty = ty.clone();
                Ok(self.fresh(&ty, &mut Vec::new()))
            }
            Term::Lam(x, body) => {
                let param = self.unknown();
                let result = self.under(x, param.clone(), body)?;
                Ok(Ty::Fun(Box::new(param), Box::new(result)))
            }
            Term::App(f, a) => {
                let (f, a) = (self.infer(f)?, self.infer(a)?);
                let result = self.unknown();
                self.same(&f, &Ty::Fun(Box::new(a), Box::new(result.clone())))?;
                Ok(result)
            }
            Term::Let(x, value, body) => {
                let value = self.infer(value)?;
                self.under(x, value, body)
            }
            Term::Match(scrutinee, arms) => {
                let scrutinee = self.infer(scrutinee)?;
                let result = self.unknown();
                let mark = self.locals.len();
                for arm in arms.iter() {
                    self.pattern(&arm.pat, &scrutinee, mark)?;
                    let body = self.infer(&arm.body)?;
                    self.locals.truncate(mark);
                    self.same(&body, &result)?;
                }
                let rows = arms.iter().map(|arm| vec![&arm.pat]).collect();
                if self.covers(rows, &[scrutinee])? {
                    Ok(result)
                } else {
                    Err("it has a `match` that does not cover every value".into())
                }
            }
        }
    }

    fn under(&mut self, x: &Rc<str>, ty: Ty, body: &Term) -> Result<Ty, String> {
        self.locals.push((x.clone(), ty));
        let found = self.infer(body);
        self.locals.pop();
        found
    }

    fn literal(&mut self, literal: &Literal) -> Result<Ty, String> {
        let (module, name) = match &literal.0 {
            Lit::Int(_) => return Ok(Ty::Int),
            Lit::Bool(_) => return Ok(Ty::Bool),
            Lit::Float(_) => &self.lang.float,
            Lit::BigInt(_) => &self.lang.bigint,
            Lit::String(_) => &self.lang.string,
            Lit::Unit => &self.lang.unit,
            _ => return Err("it has a literal of a fixed width".into()),
        };
        let key = (module.clone(), name.clone());
        if self.data.get(&key).is_none() {
            let base = DataDecl {
                params: Vec::new(),
                constructors: Vec::new(),
                recursive: false,
            };
            self.data.insert(key, base);
        }
        Ok(Ty::Data {
            module: module.clone(),
            name: name.clone(),
            args: Vec::new(),
        })
    }

    /// The types of the fields of `constructor`, and of what it builds.
    fn constructor(&mut self, constructor: &Ctor) -> Result<(Vec<Ty>, Ty), String> {
        let Ctor {
            module,
            ty,
            name,
            arity,
        } = constructor;
        let built = |args| Ty::Data {
            module: module.clone(),
            name: ty.clone(),
            args,
        };
        if module == TUPLES {
            let args: Vec<Ty> = (0..*arity).map(|_| self.unknown()).collect();
            return Ok((args.clone(), built(args)));
        }
        declare_v1(module, ty, self.data, self.program, self.lang)?;
        let decl = self.data.get(&(module.clone(), ty.clone())).cloned();
        let found = decl.as_ref().and_then(|decl| {
            let found = decl.constructors.iter().find(|(n, _)| n == name);
            found.map(|(_, fields)| (decl, fields))
        });
        let Some((decl, fields)) = found.filter(|(_, fields)| fields.len() == *arity) else {
            return Err(format!("`{ty}` has no such constructor `{name}`"));
        };
        let args: Vec<Ty> = decl.params.iter().map(|_| self.unknown()).collect();
        let fields = fields.iter().map(|f| f.instantiate(&decl.params, &args));
        Ok((fields.collect(), built(args)))
    }

    /// Binds the names of `p`, which matches a value of `ty`. The names from
    /// `mark` on are those that the whole pattern has bound.
    fn pattern(&mut self, p: &Pat, ty: &Ty, mark: usize) -> Result<(), String> {
        match p {
            Pat::Wild => Ok(()),
            Pat::Bind(x) => {
                if self.locals[mark..].iter().any(|(name, _)| name == x) {
                    return Err(format!("a pattern binds `{x}` twice"));
                }
                self.locals.push((x.clone(), ty.clone()));
                Ok(())
            }
            Pat::Lit(literal) => {
                let found = self.literal(literal)?;
                self.same(&found, ty)
            }
            Pat::Con(constructor, fields) => {
                let (types, built) = self.constructor(constructor)?;
                self.same(&built, ty)?;
                if types.len() != fields.len() {
                    return Err(format!(
                        "a pattern gives `{}` too few fields",
                        constructor.name
                    ));
                }
                (fields.iter().zip(&types)).try_for_each(|(p, ty)| self.pattern(p, ty, mark))
            }
        }
    }

    /// Whether each tuple of values of `types` is matched by one of `rows`.
    fn covers(&mut self, rows: Vec<Vec<&Pat>>, types: &[Ty]) -> Result<bool, String> {
        self.step()?;
        let any = |p: &Pat| matches!(p, Pat::Wild | Pat::Bind(_));
        if rows.iter().any(|row| row.iter().all(|p| any(p))) {
            return Ok(true);
        }
        let Some((ty, rest)) = types.split_first() else {
            return Ok(false);
        };
        let open = |row: &Vec<&Pat>| any(row[0]);
        let cases = match self.cases(ty) {
            Some(cases) if !rows.iter().all(open) => cases,
            // no case is told from the others: what is left is what any value takes
            _ => {
                let rows = rows.into_iter().filter(open);
                return self.covers(rows.map(|row| row[1..].to_vec()).collect(), rest);
            }
        };
        for (case, fields) in cases {
            let rows = (rows.iter())
                .filter_map(|row| {
                    let mut own = match (row[0], &case) {
                        (Pat::Wild | Pat::Bind(_), _) => vec![WILD; fields.len()],
                        (Pat::Lit(found), Case::Lit(literal)) if found == literal => Vec::new(),
                        (Pat::Con(c, own), Case::Con(name)) if c.name == *name => {
                            own.iter().collect()
                        }
                        _ => return None,
                    };
                    own.extend(&row[1..]);
                    Some(own)
                })
                .collect();
            let types: Vec<Ty> = fields.into_iter().chain(rest.iter().cloned()).collect();
            if !self.covers(rows, &types)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The cases of `ty` with the types of their fields, where they are known
    /// and few.
    fn cases(&self, ty: &Ty) -> Option<Vec<(Case, Vec<Ty>)>> {
        let literal = |literal| (Case::Lit(Literal(literal)), Vec::new());
        match self.head(ty) {
            Ty::Bool => Some(vec![literal(Lit::Bool(true)), literal(Lit::Bool(false))]),
            Ty::Data { module, args, .. } if module == TUPLES => {
                Some(vec![(Case::Con(TUPLE.into()), args)])
            }
            Ty::Data { module, name, .. }
                if (&module, &name) == (&self.lang.unit.0, &self.lang.unit.1) =>
            {
                Some(vec![literal(Lit::Unit)])
            }
            Ty::Data { module, name, args } => {
                let decl = self.data.get(&(module, name))?;
                let cases = decl.constructors.iter().map(|(name, fields)| {
                    let fields = fields.iter().map(|f| f.instantiate(&decl.params, &args));
                    (Case::Con(name.clone()), fields.collect())
                });
                Some(cases.collect()).filter(|cases: &Vec<_>| !cases.is_empty())
            }
            _ => None,
        }
    }
}

fn number(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::Rigid(name) => name.strip_prefix('?')?.parse().ok(),
        _ => None,
    }
}
