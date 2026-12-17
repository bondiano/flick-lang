//! Class constraints whose dictionaries the IR passes or stores, plain or
//! quantified.

use std::fmt;

use serde::{Deserialize, Serialize};

use super::{TypeInterner, TypeRef, write_atom};

/// A class constraint whose dictionary is passed or stored at runtime.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Constraint {
    pub module: String,
    pub class: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<TypeRef>,
    /// The binders and premises of a quantified constraint
    /// `forall vars. premises => module.class args`, whose dictionary is a
    /// function of the dictionaries of its premises; `args` may name `vars`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quantified: Option<Box<Quantified>>,
}

/// What makes a [`Constraint`] quantified: its binders and its premises,
/// which may be quantified once more (a rank-2 premise).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Quantified {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub vars: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub premises: Vec<Constraint>,
}

impl Constraint {
    /// Calls `f` on each type argument, those of its premises included.
    pub fn each_arg<'a>(&'a self, f: &mut dyn FnMut(&'a TypeRef)) {
        for a in &self.args {
            f(a);
        }
        for p in self.quantified.iter().flat_map(|q| &q.premises) {
            p.each_arg(f);
        }
    }

    /// The constraint with `subst` applied to the variables it does not bind.
    #[must_use]
    pub fn substitute(&self, subst: &[(&str, &TypeRef)], interner: &mut TypeInterner) -> Self {
        let bound = self.quantified.as_ref().map_or(&[][..], |q| &q.vars[..]);
        let filtered: Vec<(&str, &TypeRef)> = subst
            .iter()
            .copied()
            .filter(|&(k, _)| !bound.iter().any(|v| v == k))
            .collect();
        Constraint {
            module: self.module.clone(),
            class: self.class.clone(),
            args: (self.args.iter())
                .map(|a| a.substitute(&filtered, interner))
                .collect(),
            quantified: self.quantified.as_ref().map(|q| {
                Box::new(Quantified {
                    vars: q.vars.clone(),
                    premises: (q.premises.iter())
                        .map(|p| p.substitute(&filtered, interner))
                        .collect(),
                })
            }),
        }
    }
}

impl fmt::Display for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(q) = &self.quantified {
            write!(f, "(forall")?;
            for v in &q.vars {
                write!(f, " {v}")?;
            }
            write!(f, ". ")?;
            if !q.premises.is_empty() {
                write!(f, "(")?;
                for (i, p) in q.premises.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{p}")?;
                }
                write!(f, ") => ")?;
            }
        }
        write!(f, "{}.{}", self.module, self.class)?;
        for arg in &self.args {
            write!(f, " ")?;
            write_atom(f, arg)?;
        }
        if self.quantified.is_some() {
            write!(f, ")")?;
        }
        Ok(())
    }
}
