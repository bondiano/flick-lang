//! Reads a `match`: which arm a value takes and what its pattern binds.

use flick_ir::{Arm, BinOp, Expr, Lit, Pat, Span};

use super::form::FORM;
use super::{Bound, Env, Reader, with};
use crate::literal;
use crate::term::{Con, Place, Term, Unsupported};

impl<'a> Reader<'a> {
    /// What a `match` on `value` gives.
    pub(super) fn arms(&mut self, value: &Term, arms: &'a [Arm], env: &Env, at: Span) -> Term {
        self.within(1, at, |reader| reader.first(value, arms, env, at))
    }

    fn first(&mut self, value: &Term, arms: &'a [Arm], env: &Env, at: Span) -> Term {
        for (i, arm) in arms.iter().enumerate() {
            let mut bound = Vec::new();
            let test = match self.pattern(&arm.pat, value, &mut bound) {
                Ok(test) => test,
                // the pattern asks about a value that a condition chooses
                Err(condition) => {
                    let test = self.settled(condition.clone());
                    if self.stops(&test) {
                        return test;
                    }
                    if let Some(holds) = test.as_bool() {
                        let value = value.clone().branch(&condition, holds);
                        return self.arms(&value, &arms[i..], env, at);
                    }
                    let [yes, no] = [true, false].map(|holds| {
                        let value = value.clone().branch(&condition, holds);
                        self.branch(at, |reader| reader.arms(&value, &arms[i..], env, at))
                    });
                    return Term::choose(condition, yes, no);
                }
            };
            if test.as_bool() == Some(false) {
                continue;
            }
            let env_of_arm = with(env, bound);
            let rest = &arms[i + 1..];
            let test = match &arm.guard {
                // the arms of a `match` cover its values, and a known value shows
                // itself whether this one does
                None if rest.is_empty() && !value.is_value() => Term::bool(true),
                guard => self.guarded(test, guard.as_ref(), &env_of_arm, at),
            };
            let test = self.settled(test);
            if self.stops(&test) {
                return test;
            }
            match test.as_bool() {
                Some(true) => return self.expr(&arm.body, &env_of_arm),
                Some(false) => {}
                None => {
                    let yes = self.branch(at, |reader| reader.expr(&arm.body, &env_of_arm));
                    let left = value.clone().assume(&test, false);
                    let no = self.branch(at, |reader| reader.arms(&left, rest, env, at));
                    return Term::choose(test, yes, no);
                }
            }
        }
        Term::unsupported("a `match` without an arm for the value", at)
    }

    /// Whether an arm is taken whose pattern matches when `test` holds. Its
    /// guard runs only then.
    pub(super) fn guarded(
        &mut self,
        test: Term,
        guard: Option<&'a Expr>,
        env: &Env,
        at: Span,
    ) -> Term {
        match (guard, test.as_bool()) {
            (None, _) | (_, Some(false)) => test,
            (Some(guard), Some(true)) => self.expr(guard, env),
            (Some(guard), None) => {
                let holds = self.branch(at, |reader| reader.expr(guard, env));
                Term::and(test, holds)
            }
        }
    }

    /// Whether `value` has the form of `pat`, with what the pattern binds. A
    /// condition is an error where it chooses the value the pattern asks about.
    pub(super) fn pattern(&self, pat: &Pat, value: &Term, bound: &mut Bound) -> Result<Term, Term> {
        if let (Term::If(condition, ..), false) = (value, matches!(pat, Pat::Wild | Pat::Bind(_))) {
            return Err((**condition).clone());
        }
        let holds = Term::bool(true);
        match pat {
            Pat::Wild => Ok(holds),
            Pat::Lit(Lit::Unit) if matches!(value, Term::Lit(Lit::Unit)) || !value.is_value() => {
                Ok(holds)
            }
            Pat::Bind(name) => {
                bound.push((name.clone(), value.clone()));
                Ok(holds)
            }
            Pat::As(inner, name) => {
                bound.push((name.clone(), value.clone()));
                self.pattern(inner, value, bound)
            }
            Pat::Lit(lit) => {
                let lit = self.literal(lit);
                if literal::is_nan(&lit) {
                    return Ok(Term::Unsupported(Unsupported {
                        what: "a pattern of what is no number".into(),
                        at: Place::default(),
                    }));
                }
                Ok(Term::binary(BinOp::Eq, value.clone(), lit))
            }
            Pat::Tuple(items) => {
                let items = items.iter().enumerate();
                self.each(holds, items.map(|(i, p)| (p, value.clone().item(i))), bound)
            }
            Pat::Record(fields) => {
                let fields = fields.iter();
                self.each(
                    holds,
                    fields.map(|(l, p)| (p, value.clone().field(l))),
                    bound,
                )
            }
            Pat::Con(con, _) if !self.is_declared(con) => Err(Term::Unsupported(Unsupported {
                what: FORM.into(),
                at: Place::default(),
            })),
            Pat::Con(con, fields) => {
                let of = Con {
                    module: con.module.clone(),
                    ty: con.ty.clone(),
                    name: con.name.clone(),
                    at: Place::default(),
                };
                let sole = match (value, self.declaration(&con.module, &con.ty)) {
                    // an error may be of another type than the pattern
                    (Term::Con(is, _), _) if (&is.module, &is.ty) != (&of.module, &of.ty) => false,
                    (Term::Con(..), Some(ty)) => ty.constructors.len() == 1,
                    (_, Some(ty)) => !ty.error && ty.constructors.len() == 1,
                    (_, None) => false,
                };
                let is = if sole { holds } else { value.clone().is(&of) };
                let fields = fields.iter().enumerate();
                self.each(
                    is,
                    fields.map(|(i, p)| (p, value.clone().part(&of, i))),
                    bound,
                )
            }
            Pat::List(items, rest) => self.list((items, rest.as_deref()), value, bound),
            Pat::Or(pats) => {
                let mut any = Term::bool(false);
                for pat in pats {
                    let mut here = Vec::new();
                    let test = self.pattern(pat, value, &mut here)?;
                    match test.as_bool() {
                        Some(false) => continue,
                        Some(true) if any.as_bool() == Some(false) => {
                            bound.extend(here);
                            return Ok(test);
                        }
                        _ => {}
                    }
                    // each alternative binds the same names
                    for (name, term) in here {
                        match bound.iter_mut().find(|(n, _)| *n == name) {
                            Some((_, known)) => {
                                *known = Term::choose(any.clone(), known.clone(), term);
                            }
                            None => bound.push((name, term)),
                        }
                    }
                    any = Term::binary(BinOp::Or, any, test);
                }
                Ok(any)
            }
        }
    }

    /// The same of the pattern of a list, with one for the items after these.
    fn list(
        &self,
        (items, rest): (&[Pat], Option<&Pat>),
        value: &Term,
        bound: &mut Bound,
    ) -> Result<Term, Term> {
        let count = items.len();
        match value {
            Term::List(values)
                if values.len() == count || (rest.is_some() && values.len() > count) =>
            {
                let others = Term::List(values[count..].to_vec());
                let items = items.iter().zip(values.iter().cloned());
                let others = rest.map(|rest| (rest, others));
                self.each(Term::bool(true), items.chain(others), bound)
            }
            Term::List(_) => Ok(Term::bool(false)),
            unknown @ Term::Unsupported(_) => Ok(unknown.clone()),
            _ if self.longest.is_none() => Ok(Term::Unsupported(Unsupported {
                what: "a list of unknown length taken apart".into(),
                at: Place::default(),
            })),
            list => {
                let long = match count {
                    0 => Term::bool(true),
                    _ => list.clone().has_most(count - 1).negated(),
                };
                let test = match rest {
                    Some(_) => long,
                    None => Term::and(long, list.clone().has_most(count)),
                };
                let items = items.iter().enumerate();
                let items = items.map(|(i, pat)| (pat, list.clone().item(i)));
                let others = rest.map(|rest| (rest, list.clone().rest(count)));
                self.each(test, items.chain(others), bound)
            }
        }
    }

    /// Whether each value has the form of its pattern, as far as one has not.
    fn each<'p>(
        &self,
        mut test: Term,
        parts: impl Iterator<Item = (&'p Pat, Term)>,
        bound: &mut Bound,
    ) -> Result<Term, Term> {
        for (pat, value) in parts {
            if test.as_bool() == Some(false) {
                break;
            }
            test = Term::and(test, self.pattern(pat, &value, bound)?);
        }
        Ok(test)
    }
}
