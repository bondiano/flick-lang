//! Induction on a list: what a proof may assume of itself. A proof that uses
//! itself holds of every list when each use is at a shorter one, the rest of
//! a list parameter that the proof split, and always of the same parameter.

use std::rc::Rc;

use super::{Checker, invalid};
use crate::logic::term::Term;
use crate::logic::{Arg, Failure, Lemma};
use crate::source::Span;

#[derive(Default)]
pub(super) struct Induction {
    /// The rest of each list split so far, with the parameter it is of.
    pub rests: Vec<(Rc<str>, Rc<str>)>,
    /// The parameters that every use so far makes shorter: `None` before the
    /// first one.
    shorter: Option<Vec<Rc<str>>>,
}

impl Checker<'_> {
    /// The parameter of the statement that `v` is, or is the rest of.
    pub(super) fn list_parameter(&self, v: &str) -> Option<Rc<str>> {
        let rest = (self.induction.rests.iter().rev()).find(|(n, _)| &**n == v);
        rest.map(|(_, x)| x.clone()).or_else(|| {
            let params = self.vars.iter().take(self.params);
            params.map(|(x, _)| x).find(|x| &***x == v).cloned()
        })
    }

    /// Whether the proof `own` may use itself at `args`.
    pub(super) fn hypothesis(
        &mut self,
        own: &Lemma,
        args: &[Arg],
        span: Span,
    ) -> Result<(), Failure> {
        let name = &own.statement.name;
        let rest_of = |x: &Rc<str>, a: &Arg| {
            matches!(a, Arg::Value(Term::Var(y))
                if self.induction.rests.iter().rev().find(|(n, _)| n == y).is_some_and(|(_, p)| p == x))
        };
        let here: Vec<Rc<str>> = (own.order.iter().zip(args))
            .filter(|((x, _), a)| rest_of(x, a))
            .map(|((x, _), _)| x.clone())
            .collect();
        // a candidate of an editor has other parameters than the proof
        #[cfg(not(slim))]
        let here = if self.probing && !self.observing {
            Vec::new()
        } else {
            here
        };
        if here.is_empty() {
            return invalid(
                span,
                format!(
                    "`{name}` uses itself at no shorter list: one of its arguments is `rest`, where \
                     the proof split that parameter as `[x, ...rest]`"
                ),
            );
        }
        let shorter: Vec<Rc<str>> = match &self.induction.shorter {
            Some(before) => here.into_iter().filter(|x| before.contains(x)).collect(),
            None => here,
        };
        if shorter.is_empty() {
            return invalid(
                span,
                format!(
                    "`{name}` uses itself at a shorter list of another parameter than before: \
                     every use is by induction on the same one"
                ),
            );
        }
        self.induction.shorter = Some(shorter);
        Ok(())
    }
}
