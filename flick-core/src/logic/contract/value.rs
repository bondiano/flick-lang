//! Concrete values of the domain: what a solver's assignment gives a
//! parameter, and the term that says the same to the evaluator.

use std::fmt;
use std::rc::Rc;

use crate::logic::term::tuple;
use crate::logic::{Ctor, Data, TUPLES, Ty};
use crate::source::Span;

use super::term::{LangTypes, Term, TermKind};

/// It is `Send + Sync`, as the verdicts that carry it are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Unit,
    Con(Ctor, Vec<Value>),
    /// Any value of its type: nothing depends on it.
    Any,
}

impl Value {
    /// The value of type `ty` with a simplest one for each [`Self::Any`], or
    /// `None` when there is none.
    pub(crate) fn complete(&self, ty: &Ty, data: &Data, lang: &LangTypes) -> Option<Self> {
        let all = |values: &[Self], types: &[Ty]| -> Option<Vec<Self>> {
            let each = values.iter().zip(types);
            each.map(|(value, ty)| value.complete(ty, data, lang))
                .collect()
        };
        let (ctor, fields) = match (self, ty) {
            (Self::Any, Ty::Int) => return Some(Self::Int(0)),
            (Self::Any, Ty::Bool) => return Some(Self::Bool(false)),
            // a type parameter is any type
            (Self::Any, Ty::Rigid(_)) => return Some(Self::Unit),
            (Self::Any, Ty::Fun(..) | Ty::Refused(_)) => return None,
            (Self::Any, Ty::Data { module, name, .. }) if lang.is_unit(module, name) => {
                return Some(Self::Unit);
            }
            (Self::Any, Ty::Data { module, args, .. }) if module == TUPLES => {
                ((*tuple(args.len())).clone(), vec![Self::Any; args.len()])
            }
            (Self::Any, Ty::Data { module, name, .. }) => {
                let declared = data.get(&(module.clone(), name.clone()))?;
                let mut simplest = declared.constructors.iter().map(|(constructor, fields)| {
                    let ctor = Ctor {
                        module: module.clone(),
                        ty: name.clone(),
                        name: constructor.clone(),
                        arity: fields.len(),
                    };
                    Self::Con(ctor, vec![Self::Any; fields.len()])
                });
                return simplest.find_map(|value| value.complete(ty, data, lang));
            }
            (Self::Con(ctor, fields), _) => (ctor.clone(), fields.clone()),
            (known, _) => return Some(known.clone()),
        };
        let Ty::Data { module, name, args } = ty else {
            return None;
        };
        let types = if module == TUPLES {
            args.clone()
        } else {
            let declared = data.get(&(module.clone(), name.clone()))?;
            let (_, fields) =
                (declared.constructors.iter()).find(|(name, _)| *name == ctor.name)?;
            (fields.iter())
                .map(|field| field.instantiate(&declared.params, args))
                .collect()
        };
        Some(Self::Con(ctor, all(&fields, &types)?))
    }

    /// `None` for one that is not [complete](Self::complete).
    pub(super) fn term(&self, span: Span) -> Option<Term> {
        let at = |kind| Term::new(kind, span);
        Some(at(match self {
            Self::Int(n) => TermKind::IntLit(*n),
            Self::Bool(b) => TermKind::BoolLit(*b),
            Self::Unit => TermKind::UnitLit,
            Self::Con(ctor, fields) => {
                let mut built = at(TermKind::Con(Rc::new(ctor.clone())));
                for field in fields {
                    built = at(TermKind::App {
                        func: Rc::new(built),
                        arg: Rc::new(field.term(span)?),
                        arg_first: false,
                    });
                }
                return Some(built);
            }
            Self::Any => return None,
        }))
    }
}

/// As the source would write it, with `_` for any value.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(n) => n.fmt(f),
            Self::Bool(b) => b.fmt(f),
            Self::Unit => f.write_str("()"),
            Self::Con(ctor, fields) if ctor.module == TUPLES => {
                let fields: Vec<String> = fields.iter().map(Self::to_string).collect();
                write!(f, "({})", fields.join(", "))
            }
            Self::Con(ctor, fields) => {
                f.write_str(&ctor.name)?;
                fields.iter().try_for_each(|field| match field {
                    Self::Con(inner, own) if inner.module != TUPLES && !own.is_empty() => {
                        write!(f, " ({field})")
                    }
                    _ => write!(f, " {field}"),
                })
            }
            Self::Any => f.write_str("_"),
        }
    }
}
