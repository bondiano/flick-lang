//! The proofs of a module as a program and statements of `λPT`, the calculus
//! `formal/Formal/Proofs` mechanizes, written as Lean source for Lean to
//! check again (`just formal-proofs`). Only that test builds it: the
//! compiler ships none of it.
//!
//! A data type is the sum of its constructors, each the product of its
//! fields: `Option a` is `unit + a`, and `Bool` is `unit + unit`. The
//! annotations `λPT`'s checker reads (a binder's type, the other side of an
//! injection, the instance of a global) are inferred here by unification;
//! Lean checks every one again, so a wrong one only fails the replay. A
//! `match` becomes a tree of `case` and `split`, first arm first.

mod emit;
mod lists;
mod types;

pub use emit::lean_replay;

use std::rc::Rc;

use flick_ir::Lit;

use super::term::{Arm, CONS, Ctor, Def, LISTS, Pat, Term, nil};
use super::{Data, TUPLES, Ty};
use lists::{Known, Own, Recursion, cell};
use types::{
    Branch, Ctors, Global, N, T, arrow, collect_metas, fields_of, inject, instantiate, product, sum,
};

struct Tx<'a> {
    data: &'a Data,
    metas: Vec<Option<T>>,
    names: usize,
    globals: Vec<Global>,
    /// The type variables of the statement being read, by name.
    rigid: Vec<String>,
    /// The definition being read, when it calls itself.
    recursion: Option<Recursion>,
    /// The proof being read, and the type of the equation it is of.
    own: Option<Own>,
    goal: Option<T>,
}

impl<'a> Tx<'a> {
    fn new(data: &'a Data) -> Self {
        Tx {
            data,
            metas: Vec::new(),
            names: 0,
            globals: Vec::new(),
            rigid: Vec::new(),
            recursion: None,
            own: None,
            goal: None,
        }
    }

    fn meta(&mut self) -> T {
        self.metas.push(None);
        T::Meta(self.metas.len() - 1)
    }

    fn fresh(&mut self) -> Rc<str> {
        self.names += 1;
        format!("%{}", self.names).into()
    }

    fn zonk(&self, t: &T) -> T {
        match t {
            T::Meta(m) => match &self.metas[*m] {
                Some(t) => self.zonk(t),
                None => t.clone(),
            },
            T::Var(_) | T::Unit => t.clone(),
            T::Prod(a, b) => T::Prod(Box::new(self.zonk(a)), Box::new(self.zonk(b))),
            T::Sum(a, b) => T::Sum(Box::new(self.zonk(a)), Box::new(self.zonk(b))),
            T::Arrow(a, b) => arrow(self.zonk(a), self.zonk(b)),
            T::List(a) => T::List(Box::new(self.zonk(a))),
        }
    }

    fn occurs(&self, m: usize, t: &T) -> bool {
        match self.zonk(t) {
            T::Meta(n) => n == m,
            T::Var(_) | T::Unit => false,
            T::Prod(a, b) | T::Sum(a, b) | T::Arrow(a, b) => {
                self.occurs(m, &a) || self.occurs(m, &b)
            }
            T::List(a) => self.occurs(m, &a),
        }
    }

    fn unify(&mut self, a: &T, b: &T) -> Result<(), String> {
        match (self.zonk(a), self.zonk(b)) {
            (T::Meta(m), T::Meta(n)) if m == n => Ok(()),
            (T::Meta(m), t) | (t, T::Meta(m)) => {
                if self.occurs(m, &t) {
                    return Err("a type would contain itself".into());
                }
                self.metas[m] = Some(t);
                Ok(())
            }
            (T::Var(x), T::Var(y)) if x == y => Ok(()),
            (T::Unit, T::Unit) => Ok(()),
            (T::Prod(a, b), T::Prod(c, d))
            | (T::Sum(a, b), T::Sum(c, d))
            | (T::Arrow(a, b), T::Arrow(c, d)) => {
                self.unify(&a, &c)?;
                self.unify(&b, &d)
            }
            (T::List(a), T::List(b)) => self.unify(&a, &b),
            (a, b) => Err(format!("{a:?} is not {b:?}")),
        }
    }

    /// A type of the logic, its variables `params` read as `args`.
    fn ty_in(&mut self, t: &Ty, params: &[String], args: &[T]) -> Result<T, String> {
        Ok(match t {
            Ty::Rigid(x) => match params.iter().position(|p| p == x) {
                Some(i) => args[i].clone(),
                None => T::Var(self.rigid_index(x)),
            },
            Ty::Bool => T::Sum(Box::new(T::Unit), Box::new(T::Unit)),
            Ty::Int => T::Unit,
            Ty::Fun(a, b) => arrow(self.ty_in(a, params, args)?, self.ty_in(b, params, args)?),
            Ty::Data {
                module,
                name,
                args: own,
            } => {
                let own: Vec<T> = (own.iter())
                    .map(|a| self.ty_in(a, params, args))
                    .collect::<Result<_, _>>()?;
                let ctors = self.ctors(module, name, &own)?;
                data_type(module, &ctors)
            }
            Ty::Refused(why) => return Err(why.clone()),
        })
    }

    fn ty(&mut self, t: &Ty) -> Result<T, String> {
        self.ty_in(t, &[], &[])
    }

    fn rigid_index(&mut self, x: &str) -> usize {
        if let Some(i) = self.rigid.iter().position(|r| r == x) {
            return i;
        }
        self.rigid.push(x.to_owned());
        self.rigid.len() - 1
    }

    /// The constructors of `module.name` at `args`, in declaration order.
    fn ctors(&mut self, module: &str, name: &str, args: &[T]) -> Result<Ctors, String> {
        if module == TUPLES {
            return Ok(vec![("(,)".into(), args.to_vec())]);
        }
        if let (LISTS, [elem]) = (module, args) {
            let list = T::List(Box::new(elem.clone()));
            return Ok(vec![
                (nil().name.clone(), Vec::new()),
                (CONS.into(), vec![elem.clone(), list]),
            ]);
        }
        let key = (module.to_owned(), name.to_owned());
        let decl = (self.data.get(&key))
            .ok_or_else(|| format!("the data type `{name}` is not among the proof's"))?
            .clone();
        let mut out = Vec::new();
        for (ctor, fields) in &decl.constructors {
            let fields = (fields.iter())
                .map(|f| self.ty_in(f, &decl.params, args))
                .collect::<Result<_, _>>()?;
            out.push((ctor.clone(), fields));
        }
        Ok(out)
    }

    /// Constructor `c`: its index, every constructor of its type with its
    /// fields at new unknowns, and the type.
    fn ctor(&mut self, c: &Ctor) -> Result<(usize, Ctors, T), String> {
        let params = if c.module == TUPLES {
            c.arity
        } else if c.module == LISTS {
            1
        } else {
            let key = (c.module.clone(), c.ty.clone());
            (self.data.get(&key))
                .ok_or_else(|| format!("the data type `{}` is not among the proof's", c.ty))?
                .params
                .len()
        };
        let args: Vec<T> = (0..params).map(|_| self.meta()).collect();
        let ctors = self.ctors(&c.module, &c.ty, &args)?;
        let index = (ctors.iter())
            .position(|(n, _)| *n == c.name)
            .ok_or_else(|| format!("`{}` has no constructor `{}`", c.ty, c.name))?;
        let ty = data_type(&c.module, &ctors);
        Ok((index, ctors, ty))
    }

    /// The term `t` with its type, the names of `env` in scope.
    fn term(&mut self, t: &Term, env: &mut Vec<(Rc<str>, T)>) -> Result<(N, T), String> {
        match t {
            Term::Var(x) => {
                let (_, ty) = (env.iter().rev())
                    .find(|(n, _)| n == x)
                    .ok_or_else(|| format!("`{x}` is not bound"))?;
                Ok((N::Var(x.clone()), ty.clone()))
            }
            Term::Lit(l) => match &l.0 {
                Lit::Bool(b) => Ok((
                    inject(usize::from(*b), Vec::new(), &[Vec::new(), Vec::new()]),
                    sum(&[Vec::new(), Vec::new()]),
                )),
                Lit::Unit => Ok((N::Unit, T::Unit)),
                _ => Err("a literal other than a `Bool` is outside the domain".into()),
            },
            Term::Lam(x, b) => {
                let a = self.meta();
                env.push((x.clone(), a.clone()));
                let body = self.term(b, env);
                env.pop();
                let (nb, tb) = body?;
                Ok((N::Lam(x.clone(), a.clone(), Box::new(nb)), arrow(a, tb)))
            }
            Term::App(..) | Term::Con(_) => self.application(t, env),
            Term::Match(s, arms) => self.matching(s, arms, env),
            Term::Let(x, e, b) => {
                let (ne, te) = self.term(e, env)?;
                env.push((x.clone(), te));
                let body = self.term(b, env);
                env.pop();
                let (nb, tb) = body?;
                Ok((N::Let(x.clone(), Box::new(ne), Box::new(nb)), tb))
            }
            Term::Def(d) => {
                let g = (self.globals.iter())
                    .position(|g| *g.def == **d)
                    .ok_or_else(|| format!("`{}` is not a global of the program", d.shown()))?;
                let args: Vec<T> = (0..self.globals[g].vars).map(|_| self.meta()).collect();
                let ty = instantiate(&self.globals[g].scheme, &args);
                Ok((N::Glob(g, args), ty))
            }
        }
    }

    /// An application, or a constructor: saturated, or each missing field a
    /// parameter of a function.
    fn application(
        &mut self,
        applied: &Term,
        env: &mut Vec<(Rc<str>, T)>,
    ) -> Result<(N, T), String> {
        let mut args = Vec::new();
        let mut head = applied;
        while let Term::App(f, x) = head {
            args.push(x.as_ref());
            head = f;
        }
        args.reverse();
        if self.is_itself(head) {
            return self.shorter(&args, env);
        }
        let Term::Con(c) = head else {
            let Term::App(f, x) = applied else {
                unreachable!("a constructor is the other head")
            };
            let (nf, tf) = self.term(f, env)?;
            let (nx, tx) = self.term(x, env)?;
            let r = self.meta();
            self.unify(&tf, &arrow(tx, r.clone()))?;
            return Ok((N::App(Box::new(nf), Box::new(nx)), r));
        };
        if args.len() > c.arity {
            return Err(format!("`{}` is given more than its fields", c.name));
        }
        let (index, ctors, ty) = self.ctor(c)?;
        let ctors = fields_of(&ctors);
        let mut fields = Vec::new();
        for (x, ft) in args.iter().zip(&ctors[index]) {
            let (nx, tx) = self.term(x, env)?;
            self.unify(&tx, ft)?;
            fields.push(nx);
        }
        // the fields not given are parameters
        let missing: Vec<(Rc<str>, T)> = (ctors[index][args.len()..].iter())
            .map(|ft| (self.fresh(), ft.clone()))
            .collect();
        fields.extend(missing.iter().map(|(n, _)| N::Var(n.clone())));
        let mut out = match (&c.module[..], &mut fields[..]) {
            (LISTS, [first, rest]) => cell(first.clone(), rest.clone()),
            (LISTS, _) => N::Nil(ctors[1][0].clone()),
            _ => inject(index, fields, &ctors),
        };
        let mut out_ty = ty;
        for (n, ft) in missing.into_iter().rev() {
            out = N::Lam(n, ft.clone(), Box::new(out));
            out_ty = arrow(ft, out_ty);
        }
        Ok((out, out_ty))
    }

    fn matching(
        &mut self,
        s: &Term,
        arms: &[Arm],
        env: &mut Vec<(Rc<str>, T)>,
    ) -> Result<(N, T), String> {
        let (ns, ts) = self.term(s, env)?;
        let x = self.fresh();
        let result = self.meta();
        let rows: Vec<Row> = (arms.iter())
            .map(|a| Row {
                pats: vec![a.pat.clone()],
                binds: Vec::new(),
                body: &a.body,
            })
            .collect();
        env.push((x.clone(), ts.clone()));
        self.also_known(&x, &ns);
        let body = self.compile(&[(x.clone(), ts)], &rows, &result, env);
        env.pop();
        Ok((N::Let(x, Box::new(ns), Box::new(body?)), result))
    }

    /// A pattern matrix as a tree of `case` and `split`, first row first.
    fn compile(
        &mut self,
        cols: &[(Rc<str>, T)],
        rows: &[Row],
        result: &T,
        env: &mut Vec<(Rc<str>, T)>,
    ) -> Result<N, String> {
        let Some(first) = rows.first() else {
            return Err("a `match` misses a case".into());
        };
        let Some(j) = first
            .pats
            .iter()
            .position(|p| matches!(p, Pat::Con(..) | Pat::Lit(_)))
        else {
            // every pattern of the first row matches: its names, then its body
            let mut binds = first.binds.clone();
            for (p, (col, _)) in first.pats.iter().zip(cols) {
                if let Pat::Bind(y) = p {
                    binds.push((y.clone(), col.clone()));
                }
            }
            let mark = env.len();
            for (y, col) in &binds {
                let ty = (cols.iter())
                    .find(|(c, _)| c == col)
                    .map(|(_, t)| t.clone());
                let ty = ty.or_else(|| {
                    env.iter()
                        .rev()
                        .find(|(n, _)| n == col)
                        .map(|(_, t)| t.clone())
                });
                env.push((y.clone(), ty.ok_or("a pattern binds an unknown column")?));
            }
            let body = self.term(first.body, env);
            env.truncate(mark);
            let (mut nb, tb) = body?;
            self.unify(&tb, result)?;
            for (y, col) in binds.into_iter().rev() {
                nb = N::Let(y, Box::new(N::Var(col)), Box::new(nb));
            }
            return Ok(nb);
        };
        // a `Bool` is matched by its literals, `false` first
        let ctors: Ctors = if let Pat::Con(c, _) = &first.pats[j] {
            let (_, ctors, ty) = self.ctor(c)?;
            self.unify(&ty, &cols[j].1)?;
            ctors
        } else {
            self.unify(&sum(&[Vec::new(), Vec::new()]), &cols[j].1)?;
            vec![("false".into(), Vec::new()), ("true".into(), Vec::new())]
        };
        let list = matches!(&first.pats[j], Pat::Con(c, _) if c.module == LISTS);
        let known = self.known(&cols[j].0);
        let mut branches = Vec::new();
        for (i, (name, fields)) in ctors.iter().enumerate() {
            // one constructor is there, and the other branch is never run
            if known
                .as_ref()
                .is_some_and(|k| matches!(k, Known::Empty) != (i == 0))
            {
                continue;
            }
            let names: Vec<(Rc<str>, T)> =
                fields.iter().map(|f| (self.fresh(), f.clone())).collect();
            let mut sub = Vec::new();
            for row in rows {
                if let Some(row) = specialize(row, j, (i, name), fields.len(), &cols[j].0) {
                    sub.push(row);
                }
            }
            let mut sub_cols = cols[..j].to_vec();
            sub_cols.extend(names.iter().cloned());
            sub_cols.extend(cols[j + 1..].iter().cloned());
            let mark = env.len();
            env.extend(names.iter().cloned());
            let tree = self.compile(&sub_cols, &sub, result, env);
            env.truncate(mark);
            branches.push((names, tree?));
        }
        if let Some(known) = known {
            let (names, body) = branches.remove(0);
            let parts = match known {
                Known::Empty => Vec::new(),
                Known::Cell(first, rest) => vec![first, rest],
            };
            let parts = names.into_iter().zip(parts).rev();
            return Ok(parts.fold(body, |body, ((x, _), part)| {
                N::Let(x, Box::new(N::Var(part)), Box::new(body))
            }));
        }
        if list {
            return self.cells(N::Var(cols[j].0.clone()), branches, result);
        }
        Ok(self.destruct(N::Var(cols[j].0.clone()), branches))
    }

    /// The branch of each constructor of a value: a `case` for each
    /// constructor but the last, then a `split` of the fields.
    fn destruct(&mut self, value: N, mut branches: Vec<Branch>) -> N {
        if branches.len() == 1 {
            let (names, body) = branches.remove(0);
            return self.fields(value, names, body);
        }
        let (names, body) = branches.remove(0);
        let left = self.fresh();
        let right = self.fresh();
        let left_body = self.fields(N::Var(left.clone()), names, body);
        let right_body = self.destruct(N::Var(right.clone()), branches);
        N::Case(
            Box::new(value),
            left,
            Box::new(left_body),
            right,
            Box::new(right_body),
        )
    }

    /// `body` with `names` bound to the fields of the product `value`.
    fn fields(&mut self, value: N, mut names: Vec<(Rc<str>, T)>, body: N) -> N {
        match names.len() {
            0 => body,
            1 => N::Let(names.remove(0).0, Box::new(value), Box::new(body)),
            _ => {
                let (first, _) = names.remove(0);
                let rest = self.fresh();
                let inner = self.fields(N::Var(rest.clone()), names, body);
                N::Split(Box::new(value), first, rest, Box::new(inner))
            }
        }
    }

    /// A definition as the next global, its scheme its type generalized.
    fn global(&mut self, def: Rc<Def>, body: &Term, by: Option<usize>) -> Result<(), String> {
        self.rigid.clear();
        let (n, t) = match by {
            Some(list) => self.recursive(&def, body, list)?,
            None => self.term(body, &mut Vec::new())?,
        };
        let t = self.zonk(&t);
        let mut vars = Vec::new();
        collect_metas(&t, &mut vars);
        for (i, m) in vars.iter().enumerate() {
            self.metas[*m] = Some(T::Var(i));
        }
        let scheme = self.zonk(&t);
        self.globals.push(Global {
            def,
            body: n,
            scheme,
            vars: vars.len(),
        });
        Ok(())
    }
}

/// The type of the data type of `module` with the constructors `ctors`.
fn data_type(module: &str, ctors: &Ctors) -> T {
    match &ctors[..] {
        [_, (_, cell)] if module == LISTS => cell[1].clone(),
        _ => sum(&fields_of(ctors)),
    }
}

/// A row of a pattern matrix: the patterns left, the names bound so far to
/// columns, and the body.
#[derive(Clone)]
struct Row<'t> {
    pats: Vec<Pat>,
    binds: Vec<(Rc<str>, Rc<str>)>,
    body: &'t Term,
}

/// `row` when column `j` is constructor `(i, name)` with `arity` fields, or
/// `None` when its pattern is another constructor.
fn specialize<'t>(
    row: &Row<'t>,
    j: usize,
    (i, name): (usize, &str),
    arity: usize,
    col: &Rc<str>,
) -> Option<Row<'t>> {
    let mut row = row.clone();
    let fields = match row.pats[j].clone() {
        Pat::Con(c, sub) if c.name == name => sub,
        Pat::Con(..) => return None,
        Pat::Lit(l) => match l.0 {
            Lit::Bool(b) if usize::from(b) == i => Vec::new(),
            _ => return None,
        },
        Pat::Bind(y) => {
            row.binds.push((y, col.clone()));
            vec![Pat::Wild; arity]
        }
        Pat::Wild => vec![Pat::Wild; arity],
    };
    row.pats.splice(j..=j, fields);
    Some(row)
}
