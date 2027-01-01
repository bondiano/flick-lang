//! What each scope of a proof gives to the terms in it.

use std::rc::Rc;

use flick_ir::Lit;

use super::shape::fields;
use super::{Graph, Scope};
use crate::logic::contract::{LangTypes, declare_v1};
use crate::logic::{Data, Equation, Literal, Pat, Program, TUPLES, Term, Ty};

/// What a scope gives.
#[derive(Clone)]
pub(super) struct Env {
    pub(super) locals: Vec<(Rc<str>, Ty)>,
    /// The locals of known form, the outermost first.
    forms: Vec<(Rc<str>, Term)>,
}

impl Env {
    /// `t` with the form of each local in its place.
    pub(super) fn view(&self, t: &Term) -> Term {
        (self.forms.iter()).fold(t.clone(), |body, (local, form)| {
            Term::Let(local.clone(), Rc::new(form.clone()), Rc::new(body))
        })
    }

    pub(super) fn equation(&self, equation: &Equation) -> Equation {
        Equation {
            ty: equation.ty.clone(),
            left: self.view(&equation.left),
            right: self.view(&equation.right),
        }
    }
}

/// What each scope gives. The types of the fields are those of the declaration.
///
/// # Errors
///
/// The first scope whose case is no form of its local.
pub(super) fn environments(
    graph: &Graph,
    data: &mut Data,
    (program, lang): (&dyn Program, &LangTypes),
) -> Result<Vec<Env>, usize> {
    let mut envs: Vec<Env> = Vec::with_capacity(graph.scopes.len());
    for (at, scope) in graph.scopes.iter().enumerate() {
        envs.push(match scope {
            Scope::Given { locals, .. } => Env {
                locals: locals.clone(),
                forms: Vec::new(),
            },
            Scope::Local { outer, name, ty } => {
                let mut env = envs[*outer].clone();
                env.locals.push((name.clone(), ty.clone()));
                env
            }
            Scope::Case { outer, local, case } => {
                let mut env = envs[*outer].clone();
                let found = env.locals.iter().find(|(name, _)| name == local);
                let found = found.and_then(|(_, ty)| {
                    if let Ty::Data { module, name, .. } = ty
                        && module != TUPLES
                    {
                        declare_v1(module, name, data, program, lang).ok()?;
                    }
                    Some(fields(case).ok()?.into_iter().zip(opened(ty, case, data)?))
                });
                env.locals.extend(found.ok_or(at)?);
                env.forms.push((local.clone(), value(case)));
                env
            }
        });
    }
    Ok(envs)
}

/// The types of the fields of a value of `ty` that has the form of `case`.
fn opened(ty: &Ty, case: &Pat, data: &Data) -> Option<Vec<Ty>> {
    match (ty, case) {
        (Ty::Bool, Pat::Lit(Literal(Lit::Bool(_)))) => Some(Vec::new()),
        (Ty::Data { module, name, args }, Pat::Con(c, _))
            if (module, name) == (&c.module, &c.ty) =>
        {
            let fields = if module == TUPLES {
                args.clone()
            } else {
                let decl = data.get(&(module.clone(), name.clone()))?;
                let (_, fields) = decl.constructors.iter().find(|(name, _)| *name == c.name)?;
                (fields
                    .iter()
                    .map(|field| field.instantiate(&decl.params, args)))
                .collect()
            };
            Some(fields).filter(|fields: &Vec<_>| fields.len() == c.arity)
        }
        _ => None,
    }
}

/// The value that a case is the form of.
fn value(case: &Pat) -> Term {
    match case {
        Pat::Lit(literal) => Term::Lit(literal.clone()),
        Pat::Bind(name) => Term::Var(name.clone()),
        Pat::Con(c, fields) => fields.iter().fold(Term::Con(c.clone()), |built, field| {
            Term::App(Rc::new(built), Rc::new(value(field)))
        }),
        Pat::Wild => unreachable!("a case names each field"),
    }
}
