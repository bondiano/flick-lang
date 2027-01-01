//! What a rule asks of the terms that it is applied to.
//!
//! A theorem says that two sides have one value. A rule asks for more, such as
//! that a term can be left out, and an application says only which term stands
//! for which variable. Whether the term is so is found out here, in the scope of
//! the step.

use super::proof::{Application, Graph, Scope};
use super::{binders, free, may_hold_function};
use crate::logic::{Data, Lemma, Term};

/// A rule of the catalog, as the checker knows it.
#[derive(Debug, Clone, Copy)]
pub struct Theorem<'a> {
    pub lemma: &'a Lemma,
    pub premises: &'a [Premise],
}

/// A premise of a rule that no equation states, of one of its variables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Premise {
    /// To read it runs no code: a literal, a function, a local, or a constructor
    /// of such.
    Value(&'static str),
    /// It ends with a value whenever the program runs it. So it can be left out,
    /// which is `DropSafe` in the catalog, and also be repeated and moved, which
    /// is `TotalPure`: a term of the domain has no effect.
    Total(&'static str),
    /// It is one definition, or the method of one instance, whatever else has
    /// its type.
    Exact(&'static str),
}

impl Premise {
    /// # Errors
    ///
    /// What `rule` lacks where it is applied, which is in `scope` of `graph`.
    pub(super) fn check(
        self,
        rule: &Application,
        (graph, scope): (&Graph, usize),
        data: &Data,
    ) -> Result<(), String> {
        let (Self::Value(variable) | Self::Total(variable) | Self::Exact(variable)) = self;
        let value = rule.values.iter().find(|(name, _)| name == variable);
        let (_, value) = value.ok_or_else(|| format!("`{variable}` is not given"))?;
        let (holds, what) = match self {
            Self::Value(_) => (is_value(value), "a value"),
            Self::Exact(_) => (matches!(value, Term::Def(_)), "a definition"),
            Self::Total(_) => {
                // the replay has found its definitions and its matches total
                let mut locals = Vec::new();
                free(value, &mut Vec::new(), &mut locals);
                let unknown = |local: &_| from_outside(local, graph, scope, data);
                (!locals.iter().any(|x| unknown(x)), "known to end")
            }
        };
        if holds {
            Ok(())
        } else {
            let rule = &rule.rule;
            Err(format!(
                "what stands for `{variable}` of `{rule}` is not {what}"
            ))
        }
    }
}

fn is_value(t: &Term) -> bool {
    match t {
        Term::Var(_) | Term::Lit(_) | Term::Con(_) | Term::Def(_) | Term::Lam(..) => true,
        Term::App(f, a) => {
            matches!(&**f, Term::Con(_) | Term::App(..)) && is_value(f) && is_value(a)
        }
        Term::Let(..) | Term::Match(..) => false,
    }
}

/// Whether `local` may hold a function that no definition of the domain gives.
fn from_outside(local: &str, graph: &Graph, scope: usize, data: &Data) -> bool {
    let (mut local, mut scope) = (local, scope);
    loop {
        scope = match &graph.scopes[scope] {
            Scope::Given { locals, .. } => {
                let found = locals.iter().find(|(name, _)| **name == *local);
                return found.is_none_or(|(_, ty)| may_hold_function(ty, data, &mut Vec::new()));
            }
            Scope::Local { name, ty, .. } if **name == *local => {
                return may_hold_function(ty, data, &mut Vec::new());
            }
            Scope::Local { outer, .. } => *outer,
            Scope::Case {
                outer,
                local: opened,
                case,
            } => {
                // a field holds no more than the value it is a part of
                if binders(case).iter().any(|field| **field == *local) {
                    local = opened;
                }
                *outer
            }
        }
    }
}
