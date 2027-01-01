//! Lists in the `λPT` replay. A `match` of a list is its recursor, a
//! definition that calls itself at the rest of a list takes the result for
//! it from there, and a proof that uses itself is an `induct`.

use std::rc::Rc;

use super::emit::{Entry, names_of};
use super::{Branch, N, T, Tx, arrow};
use crate::logic::cert::{Arg, Cert, Rule};
use crate::logic::term::{CONS, Def, LISTS, Pat, Term};

type Scope = Vec<(Rc<str>, T)>;

/// What is known of a list by its name: that it is empty, or the names of
/// its first element and its rest.
#[derive(Clone)]
pub(super) enum Known {
    Empty,
    Cell(Rc<str>, Rc<str>),
}

/// The definition being read that calls itself, in one case of its list.
pub(super) struct Recursion {
    def: Rc<Def>,
    /// The parameter that every such call makes shorter.
    at: usize,
    /// The result for the rest, a function of the other parameters.
    shorter: Option<(Rc<str>, T)>,
    known: Vec<(Rc<str>, Known)>,
}

/// The statement being proved, for a proof that uses itself.
#[derive(Clone)]
pub(super) struct Own {
    pub name: Rc<str>,
    pub params: Vec<T>,
    pub sides: (String, String),
    pub ty: T,
}

/// An equation with the certificate that proves exactly its sides.
struct Proved {
    sides: (String, String),
    ty: T,
    cert: String,
}

fn lambdas(params: &[(Rc<str>, T)], body: N) -> N {
    (params.iter().rev()).fold(body, |b, (x, t)| N::Lam(x.clone(), t.clone(), Box::new(b)))
}

fn functions(params: &[(Rc<str>, T)], result: T) -> T {
    (params.iter().rev()).fold(result, |r, (_, t)| arrow(t.clone(), r))
}

impl Tx<'_> {
    /// `body` of `def`, which calls itself at the rest of its parameter `at`:
    /// the recursor of that list at the other parameters.
    pub(super) fn recursive(
        &mut self,
        def: &Rc<Def>,
        mut body: &Term,
        at: usize,
    ) -> Result<(N, T), String> {
        let mut params: Scope = Vec::new();
        while let Term::Lam(x, inner) = body {
            params.push((x.clone(), self.meta()));
            body = inner;
        }
        let elem = self.meta();
        let list = T::List(Box::new(elem.clone()));
        let mut others = params.clone();
        let (name, ty) = others.remove(at);
        self.unify(&ty, &list)?;
        let result = self.meta();
        let step = functions(&others, result.clone());
        let case = |tx: &mut Self, known, value, shorter| {
            tx.recursion = Some(Recursion {
                def: def.clone(),
                at,
                shorter,
                known: vec![(name.clone(), known)],
            });
            let read = tx.term(body, &mut params.clone());
            tx.recursion = None;
            let (read, ty) = read?;
            tx.unify(&ty, &result)?;
            let read = N::Let(name.clone(), Box::new(value), Box::new(read));
            Ok::<N, String>(lambdas(&others, read))
        };
        let empty = case(self, Known::Empty, N::Nil(elem.clone()), None)?;
        let [x, rest, shorter] = [self.fresh(), self.fresh(), self.fresh()];
        let value = cell(N::Var(x.clone()), N::Var(rest.clone()));
        let known = Known::Cell(x.clone(), rest.clone());
        let more = case(self, known, value, Some((shorter.clone(), step.clone())))?;
        let more = lambdas(&[(x, elem), (rest, list), (shorter, step)], more);
        let value = N::Rec(
            Box::new(N::Var(name.clone())),
            Box::new(empty),
            Box::new(more),
        );
        let whole = (others.iter()).fold(value, |f, (x, _)| {
            N::App(Box::new(f), Box::new(N::Var(x.clone())))
        });
        Ok((lambdas(&params, whole), functions(&params, result)))
    }

    /// Whether `head` is the definition being read itself.
    pub(super) fn is_itself(&self, head: &Term) -> bool {
        matches!((head, &self.recursion), (Term::Def(d), Some(r)) if *d == r.def)
    }

    /// The definition being read at `args`: admission saw that the list among
    /// them is the rest, so it is the result for the rest at the others.
    pub(super) fn shorter(&mut self, args: &[&Term], env: &mut Scope) -> Result<(N, T), String> {
        let missing = "a definition names itself where its list is not shorter";
        let recursion = self.recursion.as_ref().ok_or(missing)?;
        let at = recursion.at;
        let (name, ty) = recursion.shorter.clone().ok_or(missing)?;
        let mut out = (N::Var(name), ty);
        for (i, arg) in args.iter().enumerate() {
            if i != at {
                let (arg, ty) = self.term(arg, env)?;
                let result = self.meta();
                self.unify(&out.1, &arrow(ty, result.clone()))?;
                out = (N::App(Box::new(out.0), Box::new(arg)), result);
            }
        }
        Ok(out)
    }

    pub(super) fn known(&self, x: &str) -> Option<Known> {
        let known = &self.recursion.as_ref()?.known;
        (known.iter().find(|(y, _)| &**y == x)).map(|(_, k)| k.clone())
    }

    /// `x` is another name of `value`.
    pub(super) fn also_known(&mut self, x: &Rc<str>, value: &N) {
        if let N::Var(y) = value
            && let Some(known) = self.known(y)
            && let Some(recursion) = &mut self.recursion
        {
            recursion.known.push((x.clone(), known));
        }
    }

    /// The branches of `[]` and of a cell, for the list `value`.
    pub(super) fn cells(
        &mut self,
        value: N,
        mut branches: Vec<Branch>,
        result: &T,
    ) -> Result<N, String> {
        let (Some((mut fields, more)), Some((_, empty))) = (branches.pop(), branches.pop()) else {
            return Err("a list has two constructors".into());
        };
        fields.push((self.fresh(), result.clone()));
        let more = lambdas(&fields, more);
        Ok(N::Rec(Box::new(value), Box::new(empty), Box::new(more)))
    }

    /// A proof by `refl` of steps to the sides `cert` proves, and back: what
    /// the goal is there, the checker compares by normal forms.
    pub(super) fn named(
        &mut self,
        cert: &Cert,
        ctx: &[Entry],
        facts: &[Rc<str>],
    ) -> Result<String, String> {
        let goal = self.goal.clone();
        let Proved {
            sides: (a, b),
            cert,
            ..
        } = self.proved(cert, goal.as_ref(), ctx, facts)?;
        Ok(format!("(.trans {a} .refl (.trans {b} {cert} .refl))"))
    }

    fn proved(
        &mut self,
        cert: &Cert,
        goal: Option<&T>,
        ctx: &[Entry],
        facts: &[Rc<str>],
    ) -> Result<Proved, String> {
        let untranslated = "its certificate uses a rule the replay does not translate yet";
        let mut env: Scope = (ctx.iter().rev())
            .filter_map(|e| Some((e.name.clone()?, e.t.clone())))
            .collect();
        match &cert.kind {
            Rule::Symm(p) => {
                let p = self.proved(p, goal, ctx, facts)?;
                Ok(Proved {
                    sides: (p.sides.1, p.sides.0),
                    ty: p.ty,
                    cert: format!("(.symm {})", p.cert),
                })
            }
            Rule::Cong(x, context, p) => {
                let p = self.proved(p, None, ctx, facts)?;
                env.push((x.clone(), p.ty.clone()));
                let (context, ty) = self.term(context, &mut env)?;
                if let Some(goal) = goal {
                    self.unify(&ty, goal)?;
                }
                let mut names = names_of(ctx);
                names.push(x.clone());
                let context = self.db(&context, &mut names)?;
                let (a, b) = p.sides;
                let hole = self.lean_ty(&p.ty);
                Ok(Proved {
                    cert: format!("(.cong {context} {hole} {a} {b} {})", p.cert),
                    sides: (
                        format!("(Tm.inst {context} {a})"),
                        format!("(Tm.inst {context} {b})"),
                    ),
                    ty,
                })
            }
            Rule::Lemma(name, args) => {
                let own = self.own.clone().filter(|own| own.name == *name);
                let own = own.ok_or(untranslated)?;
                let mut types = own.params.iter();
                let (mut values, mut premises) = (Vec::new(), Vec::new());
                for arg in args {
                    match arg {
                        Arg::Value(value) => {
                            let (value, ty) = self.term(value, &mut env)?;
                            self.unify(&ty, types.next().ok_or(untranslated)?)?;
                            values.push(self.db(&value, &mut names_of(ctx))?);
                        }
                        Arg::Proof(Cert {
                            kind: Rule::Fact(h),
                            ..
                        }) => {
                            let at = facts.iter().position(|f| f == h).ok_or(untranslated)?;
                            premises.push(at.to_string());
                        }
                        Arg::Proof(_) => return Err(untranslated.into()),
                    }
                }
                // variable `0` is the last parameter
                values.reverse();
                let values = values.join(", ");
                let at = |side: &str| format!("(Tm.subst (argSubst [{values}]) {side})");
                Ok(Proved {
                    sides: (at(&own.sides.0), at(&own.sides.1)),
                    ty: own.ty.clone(),
                    cert: format!("(.ih [] [{values}] [{}])", premises.join(", ")),
                })
            }
            _ => Err(untranslated.into()),
        }
    }
}

/// The list of `first` before `rest`.
pub(super) fn cell(first: N, rest: N) -> N {
    N::Cons(Box::new(first), Box::new(rest))
}

/// The parameter a proof `name` with the parameters `params` is by induction
/// on: the one each of its uses of itself has a rest of. `None` when it uses
/// itself nowhere.
pub(super) fn induction(
    cert: &Cert,
    name: &str,
    params: &[Rc<str>],
) -> Result<Option<usize>, String> {
    let mut uses = Uses::default();
    uses.read(cert, name);
    if uses.own.is_empty() {
        return Ok(None);
    }
    let shorter = |i: &usize| {
        uses.own.iter().all(|args| {
            let values = args.iter().filter(|a| matches!(a, Arg::Value(_)));
            let rest = match values.clone().nth(*i) {
                Some(Arg::Value(Term::Var(y))) => uses.rests.iter().find(|(r, _)| r == y),
                _ => None,
            };
            rest.is_some_and(|(_, list)| *list == params[*i])
        })
    };
    let at = (0..params.len()).find(shorter);
    at.map(Some)
        .ok_or_else(|| "it uses itself at no shorter list".into())
}

#[derive(Default)]
struct Uses<'c> {
    /// The rest of each list a split gives, with the parameter it is of.
    rests: Vec<(Rc<str>, Rc<str>)>,
    own: Vec<&'c [Arg]>,
}

impl<'c> Uses<'c> {
    fn read(&mut self, cert: &'c Cert, name: &str) {
        match &cert.kind {
            Rule::Case(x, arms) => {
                let list = self.rests.iter().find(|(rest, _)| rest == x);
                let list = list.map_or(x, |(_, list)| list).clone();
                for (pat, arm) in arms {
                    if let Pat::Con(c, fields) = pat
                        && c.module == LISTS
                        && c.name == CONS
                        && let [_, Pat::Bind(rest)] = &fields[..]
                    {
                        self.rests.push((rest.clone(), list.clone()));
                    }
                    self.read(arm, name);
                }
            }
            Rule::Symm(p) | Rule::Cong(_, _, p) | Rule::Funext(_, p) => self.read(p, name),
            Rule::Trans(_, p, q) | Rule::Let(_, p, q) => {
                self.read(p, name);
                self.read(q, name);
            }
            Rule::Lemma(lemma, args) => {
                if **lemma == *name {
                    self.own.push(args);
                }
                for arg in args {
                    if let Arg::Proof(p) = arg {
                        self.read(p, name);
                    }
                }
            }
            #[cfg(not(slim))]
            Rule::Hole(_) => {}
            Rule::Refl | Rule::Fact(_) => {}
        }
    }
}
