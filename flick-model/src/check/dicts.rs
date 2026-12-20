//! Dictionaries before elaboration (`docs/formal/core.md` §1.6): the
//! fields of `S.Impl` and `C.Dict τ̄` that (Field-Impl) instantiates, and
//! records checked as either.

use std::collections::BTreeSet;
use std::collections::HashMap;
use std::rc::Rc;

use super::expr::mono;
use super::generalize::{Inst, rigid_inst, substitute, substitute_caps};
use super::{Check, Checker, error};
use crate::syntax::{GETTER, Name, Path, Term};
use crate::types::{Fields, Kind, Row, Scheme, Stage, Type, Var};
use crate::variance::occurs;

/// Capture-avoiding substitution of class parameters into a quantified
/// superclass scheme `∀ᾱ. D_{P̄} →P D_H`.
fn substitute_scheme(s: &Scheme, map: &HashMap<Name, Inst>, args: &[Type]) -> Scheme {
    let inner: HashMap<Name, Inst> = map
        .iter()
        .filter(|(n, _)| !s.vars.iter().any(|(v, _)| v == *n))
        .map(|(n, i)| (n.clone(), i.clone()))
        .collect();
    let mut vars = s.vars.clone();
    let mut rename: HashMap<Name, Inst> = HashMap::new();
    let mut fresh_idx = 0usize;
    for (v, k) in &mut vars {
        if args.iter().any(|a| occurs(v, a)) {
            let fresh = loop {
                let cand: Name = format!("{v}$s{fresh_idx}").into();
                fresh_idx += 1;
                if !s.vars.iter().any(|(b, _)| b == &cand)
                    && !inner.contains_key(&cand)
                    && !args.iter().any(|a| occurs(&cand, a))
                    && !occurs(&cand, &s.body)
                {
                    break cand;
                }
            };
            rename.insert(v.clone(), rigid_inst(&fresh, k));
            *v = fresh;
        }
    }
    let body = if rename.is_empty() {
        s.body.clone()
    } else {
        substitute(&s.body, &rename)
    };
    let overlays = if rename.is_empty() {
        s.overlays.clone()
    } else {
        s.map_overlays(|t| substitute(t, &rename))
    };
    let outlives: Vec<_> = if rename.is_empty() {
        s.outlives.clone()
    } else {
        s.outlives
            .iter()
            .map(|(c, r)| (substitute_caps(c, &rename), substitute(r, &rename)))
            .collect()
    };
    Scheme {
        overlays: overlays
            .into_iter()
            .map(|[a, b, c]| {
                [
                    substitute(&a, &inner),
                    substitute(&b, &inner),
                    substitute(&c, &inner),
                ]
            })
            .collect(),
        vars,
        body: substitute(&body, &inner),
        outlives: outlives
            .into_iter()
            .map(|(c, r)| (substitute_caps(&c, &inner), substitute(&r, &inner)))
            .collect(),
    }
}

/// An operation of `S τ̄`: the first variables of its scheme are the
/// service's parameters, here `τ̄`; a row argument is `Errors ρ`, as
/// instantiating gives it.
/// An argument of a type as what it instantiates: a row written there is
/// `Errors ρ`.
pub(super) fn arg(a: &Type) -> Inst {
    match a {
        Type::Errors(r) => Inst::Row(r.clone()),
        Type::Caps(c) => Inst::Caps(c.clone()),
        t => Inst::Type(t.clone()),
    }
}

pub(super) fn at_args(op: &Scheme, args: &[Type]) -> Scheme {
    let n = args.len().min(op.vars.len());
    if n == 0 {
        return op.clone();
    }
    let map: HashMap<Name, Inst> = op.vars[..n]
        .iter()
        .map(|(v, _)| v.clone())
        .zip(args.iter().map(arg))
        .collect();
    Scheme {
        overlays: op.map_overlays(|t| substitute(t, &map)),
        vars: op.vars[n..].to_vec(),
        body: substitute(&op.body, &map),
        outlives: op
            .outlives
            .iter()
            .map(|(c, r)| (substitute_caps(c, &map), substitute(r, &map)))
            .collect(),
    }
}

impl Checker<'_> {
    /// `∀p̄. S p̄`: service `s` at its parameters, of the kinds its first
    /// operation gives them.
    pub(super) fn service_row(&self, s: &Path) -> (Vec<(Name, Kind)>, Row) {
        let n = self.decls.service_params.get(s).copied().unwrap_or(0);
        let first = self.decls.services.get(s).and_then(|ops| ops.first());
        let vars: Vec<(Name, Kind)> = (0..n)
            .map(|i| match first.and_then(|(_, op)| op.vars.get(i)) {
                Some(v) => v.clone(),
                None => (Name::from(format!("p{i}").as_str()), Kind::Type),
            })
            .collect();
        let args: Rc<[Type]> = vars
            .iter()
            .map(|(v, _)| Type::Var(Var::Named(v.clone())))
            .collect();
        let row = Row {
            elems: [(s.clone(), args)].into(),
            ..Row::default()
        };
        (vars, row)
    }

    /// The one service of `S.Impl`.
    pub(super) fn service(&self, r: &Row) -> Check<Path> {
        let r = self.zonk_row(r);
        let services: Vec<_> = r.elems.keys().collect();
        match (services.as_slice(), r.vars.is_empty()) {
            ([s], true) => Ok((*s).clone()),
            _ => error(
                "Field",
                format!("`ServiceImpl {r}` is not the implementation of one service"),
            ),
        }
    }

    /// The type of field `l` of `C.Dict τ̄`: a method with the class's
    /// parameters as `τ̄`, or `$S`, the dictionary of superclass `S`.
    pub(super) fn method(&mut self, c: &Path, args: &[Type], l: &str) -> Check<Scheme> {
        let Some(class) = self.decls.classes.get(c).cloned() else {
            return error("Field", format!("no class `{c}`"));
        };
        let map = class
            .params
            .iter()
            .cloned()
            .zip(args.iter().map(arg))
            .collect();
        if let Some(sup) = l.strip_prefix('$') {
            return match (0..class.supers.len())
                .find(|&i| class.super_slot(i).as_deref() == Some(sup))
            {
                Some(i) => Ok(match &class.supers[i] {
                    Type::Forall(s) => substitute_scheme(s, &map, args),
                    other => mono(substitute(other, &map)),
                }),
                None => error("Field", format!("`{}` has no superclass `{sup}`", c.name)),
            };
        }
        match self.decls.method(c, l) {
            Some((_, s)) => Ok(Scheme {
                overlays: s.map_overlays(|t| substitute(t, &map)),
                vars: s.vars.clone(),
                body: substitute(&s.body, &map),
                outlives: Vec::new(),
            }),
            None => error("Field", format!("`{}` has no method `{l}`", c.name)),
        }
    }

    /// `ServiceImplIn ri r` as the closed record of the operations of `S`,
    /// with ambient effects `ri` added to each operation's final arrow.
    pub(super) fn implementation_in(&self, ri: &Row, r: &Row) -> Check<Fields> {
        let s = self.service(r)?;
        let args = self.zonk_row(r).elems[&s].clone();
        let ri = self.zonk_row(ri);
        let ops = self.decls.services.get(&s).map_or_default(Vec::as_slice);
        let fields = ops
            .iter()
            .map(|(l, op)| {
                let mut op = at_args(op, &args);
                if !ri.is_none() {
                    op.body = add_ambient_to_last_arrow(&op.body, &ri);
                }
                let t = if op.vars.is_empty() {
                    op.body.clone()
                } else {
                    Type::Forall(Rc::new(op.clone()))
                };
                (l.clone(), t)
            })
            .collect();
        Ok(Fields {
            excluded: BTreeSet::new(),
            fields,
            tail: None,
        })
    }
}

pub(super) fn add_ambient_to_last_arrow(ty: &Type, ri: &Row) -> Type {
    match ty {
        Type::Fun(p, s, r) => match &**r {
            Type::Fun(..) | Type::Captured(..) | Type::Bounded(..) => Type::Fun(
                p.clone(),
                s.clone(),
                Rc::new(add_ambient_to_last_arrow(r, ri)),
            ),
            _ => {
                let stage = match s {
                    Stage::Pure => Stage::Runtime(ri.clone(), Row::none()),
                    Stage::Runtime(svcs, errs) => {
                        let merged = svcs.sum(ri).unwrap_or_else(|| svcs.clone());
                        Stage::Runtime(merged, errs.clone())
                    }
                };
                Type::Fun(p.clone(), stage, r.clone())
            }
        },
        Type::Captured(inner, c) => {
            Type::Captured(Rc::new(add_ambient_to_last_arrow(inner, ri)), c.clone())
        }
        Type::Bounded(inner, c) => {
            Type::Bounded(Rc::new(add_ambient_to_last_arrow(inner, ri)), c.clone())
        }
        other => other.clone(),
    }
}

impl Checker<'_> {
    /// A record checked as `C.Dict τ̄`: each method and superclass.
    pub(super) fn dictionary(
        &mut self,
        fields: &[(Name, Term)],
        c: &Path,
        args: &[Type],
    ) -> Check<()> {
        let methods = self
            .decls
            .classes
            .get(c)
            .map_or_default(|k| k.methods.clone());
        if let Some(m) = methods
            .iter()
            .find(|m| !fields.iter().any(|(l, _)| l == *m))
        {
            return error(
                "Rec",
                format!("the dictionary of `{}` has no `{m}`", c.name),
            );
        }
        for (l, x) in fields {
            let s = self.method(c, args, l)?;
            match x {
                // the field of a default is its getter's body
                Term::Lam(get, body) if &**get == GETTER => self.check_forall(body, &s)?,
                _ => self.check_forall(x, &s)?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decls::{Class, Decls};
    use crate::types::Stage;

    #[test]
    fn dictionary_method_uses_its_service_and_error_arguments() {
        let class = Path::new("Test", "UsesRows");
        let r = Name::from("r");
        let e = Name::from("e");
        let unit = Type::con("Prelude", "Unit");
        let mut decls = Decls::default();
        decls.classes.insert(
            class.clone(),
            Class {
                params: vec![r.clone(), e.clone()],
                ..Class::default()
            },
        );
        let services = Row::var(Var::Named(r.clone()));
        let errors = Row::var(Var::Named(e.clone()));
        let dict = Type::Dict(
            class.clone(),
            Rc::from([Type::Errors(services.clone()), Type::Errors(errors.clone())]),
        );
        let method = Type::fun(unit.clone(), Stage::Runtime(services, errors), unit.clone());
        decls.values.insert(
            Path::new("Test", "call"),
            Scheme::new(
                vec![(r, Kind::Services), (e, Kind::Errors)],
                Type::fun(dict, Stage::Pure, method),
            ),
        );
        let services = Row::var(Var::Named("services".into()));
        let errors = Row::var(Var::Named("errors".into()));
        let actual = Checker::new(&decls)
            .method(
                &class,
                &[Type::Errors(services.clone()), Type::Errors(errors.clone())],
                "call",
            )
            .expect("dictionary method");
        assert_eq!(
            actual.body,
            Type::fun(unit.clone(), Stage::Runtime(services, errors), unit)
        );
    }
}
