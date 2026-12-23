//! The hidden row of data with hidden storage written bare in a signature
//! (`docs/formal/regions.md` §1.4): in a parameter it is a fresh capture-row
//! variable the scheme quantifies, in the result what the parameters before
//! it reach, and a parameter that is a function is read the same way, as
//! `Ty.fresh` and `Ty.elide` read it. A written qualifier, a constant and
//! data inside a type argument keep the row empty of regions and capture
//! rows; a bare result or constant admits storage only its owner may use.

use super::live::merge;
use super::owner_entry;
use super::unfold::{Unfold, leave_alias};
use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::ConName;
use crate::types::env::{Form, TypeDef};
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::{Binder, Elided, Index, Norm, Type};

impl Checker<'_> {
    /// Whether `t` is data with hidden storage as Lean and the model read
    /// it (#217): an ADT with a field that is a function or a computation,
    /// through the fields of the data it holds, or an opaque type exported
    /// with one. A foreign nominal type hides what G4 bounds, not a row.
    pub fn stores_hidden(&self, t: &Type) -> bool {
        self.data_hides(t, &mut Vec::new(), false)
    }

    /// Whether an opaque ADT exported without constructors may hold hidden
    /// captures under some instantiation, including through a waiting type-level
    /// computation or higher-kinded parameter in a constructor field.
    pub(in crate::types) fn opaque_stores_hidden(&self, t: &Type) -> bool {
        self.data_hides(t, &mut Vec::new(), true)
    }

    /// Whether `t`, data, has hidden storage.
    fn data_hides(&self, t: &Type, seen: &mut Vec<(ConName, ConName)>, opaque: bool) -> bool {
        let t = self.whnf(t);
        let (head, args) = t.spine();
        let Type::Con { module, name } = head else {
            return false;
        };
        if seen.iter().any(|(m, n)| m == module && n == name) {
            return false;
        }
        match self.env.type_def(module, name).map(TypeDef::typing) {
            Some(Form::Nominal { hidden, .. }) => *hidden,
            Some(Form::Adt { constructors, .. }) => {
                seen.push((*module, *name));
                let fields = self.constructor_fields_at(module, constructors, &args);
                fields.iter().any(|f| self.field_hides(f, seen, opaque))
            }
            _ => false,
        }
    }

    /// Whether a field of type `t` is a function or a computation, or holds
    /// one in the data it is.
    fn field_hides(&self, t: &Type, seen: &mut Vec<(ConName, ConName)>, opaque: bool) -> bool {
        let unfold = self.enter_alias(t, seen);
        if matches!(unfold, Unfold::Again) {
            // The recursive field contributes only what its arguments hide.
            let (_, args) = self.store.spine(t);
            return args.iter().any(|arg| self.field_hides(arg, seen, opaque));
        }
        let hidden = self.field_hides_unfolded(t, seen, opaque);
        leave_alias(seen, unfold);
        hidden
    }

    fn field_hides_unfolded(
        &self,
        t: &Type,
        seen: &mut Vec<(ConName, ConName)>,
        opaque: bool,
    ) -> bool {
        let t = self.borrowed_head(t);
        match t.as_ref() {
            Type::Fun { .. } => true,
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.field_hides(ty, seen, opaque)
            }
            Type::Tuple(items) => items.iter().any(|t| self.field_hides(t, seen, opaque)),
            Type::Record(row) => row
                .entries
                .iter()
                .any(|(_, t)| self.field_hides(t, seen, opaque)),
            Type::Forall { body, .. } => self.field_hides(body, seen, opaque),
            Type::Con { .. } | Type::App { .. } => {
                let (head, args) = t.spine();
                if head.is_lang(Lang::Eff) && args.len() == 3 {
                    true
                } else if head.is_lang(Lang::List) {
                    args.iter().any(|a| self.field_hides(a, seen, opaque))
                } else if opaque && !matches!(head, Type::Con { .. }) {
                    true
                } else {
                    self.data_hides(&t, seen, opaque)
                }
            }
            Type::Index(index) if opaque => match &**index {
                Index::Apply { .. } => true,
                Index::List(items) => items
                    .iter()
                    .any(|item| self.field_hides(item, seen, opaque)),
                Index::Cons(head, tail) => {
                    self.field_hides(head, seen, opaque) || self.field_hides(tail, seen, opaque)
                }
                Index::Int(_) | Index::Char(_) | Index::Succ(_) => false,
            },
            _ => false,
        }
    }

    /// The fields of the constructors of a type at its arguments `args`.
    fn constructor_fields_at(
        &self,
        module: &str,
        constructors: &[String],
        args: &[&Type],
    ) -> Vec<Type> {
        let mut out = Vec::new();
        for name in constructors {
            let entity = Entity {
                module: module.to_owned(),
                namespace: Namespace::Constructor,
                name: name.clone(),
            };
            let Some(scheme) = self.env.value(&entity) else {
                continue;
            };
            let mut current = match scheme {
                Type::Forall { vars, body, .. } => {
                    let subst: Vec<_> = (vars.iter())
                        .zip(args)
                        .map(|(var, arg)| (var.name.clone(), (*arg).clone()))
                        .collect();
                    body.substitute(&subst)
                }
                other => other.clone(),
            };
            while let Type::Fun { param, result, .. } = current {
                out.push(*param);
                current = *result;
            }
        }
        out
    }

    /// `scheme` with the hidden rows of the data it writes bare at the outer
    /// level of a parameter or of a result, of its own stages and of the
    /// stages of a parameter that is a function.
    pub fn hidden_rows(&self, scheme: &Type) -> Type {
        let (vars, constraints, body) = match scheme {
            Type::Forall {
                vars,
                constraints,
                body,
            } => (vars.clone(), constraints.clone(), (**body).clone()),
            other => (Vec::new(), Vec::new(), other.clone()),
        };
        let mut kinds: Vec<(String, Kind)> = vars
            .iter()
            .map(|v| (v.name.clone(), v.kind.clone()))
            .collect();
        let mut fresh = Vec::new();
        let body = self.rows_of_stages(&body, &Norm::default(), &mut kinds, &mut fresh, 0, true);
        if fresh.is_empty() && vars.is_empty() && constraints.is_empty() {
            return body;
        }
        let mut vars = vars;
        vars.extend(fresh);
        Type::Forall {
            vars,
            constraints,
            body: Box::new(body),
        }
    }

    /// A parameter's elided storage row supplements what its arguments show;
    /// it does not bound them (`Ty.reach` of an elided `Captured` in the model).
    pub(in crate::types) fn parameter_captures(&self, param: &Type) -> Norm {
        let mut reached = self.captures_of(param);
        if let Type::Captured {
            ty,
            elided: Elided(true),
            ..
        } = param
        {
            merge(&mut reached, self.captures_of(ty));
        }
        reached
    }

    /// `quantify` is off under a `∀` of the signature: `Ty.fresh` does not
    /// enter it, so a parameter there keeps its row empty, while its results
    /// still hold what the parameters before them reach of the atoms outside
    /// it (`Ty.elide` of `.all`, `Caps.under`).
    fn rows_of_stages(
        &self,
        t: &Type,
        held: &Norm,
        kinds: &mut Vec<(String, Kind)>,
        fresh: &mut Vec<Binder>,
        depth: usize,
        quantify: bool,
    ) -> Type {
        match t {
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => {
                if effects.is_none() && stage.is_pure() && matches!(param.as_ref(), Type::Erased(_))
                {
                    return Type::Fun {
                        param_name: param_name.clone(),
                        param: param.clone(),
                        effects: None,
                        stage: *stage,
                        result: Box::new(
                            self.rows_of_stages(result, held, kinds, fresh, depth, quantify),
                        ),
                    };
                }
                let param = self.rows_of_param(param, kinds, fresh, quantify);
                let mut held = held.clone();
                let mut reached = self.parameter_captures(&param);
                reached.entries.retain(|(_, atom)| {
                    matches!(
                        self.atom_kind(atom, kinds),
                        Some(Kind::Region | Kind::CaptureRow)
                    )
                });
                merge(&mut held, reached);
                Type::Fun {
                    param_name: param_name.clone(),
                    param: Box::new(param),
                    effects: effects.clone(),
                    stage: *stage,
                    result: Box::new(self.rows_of_stages(
                        result,
                        &held,
                        kinds,
                        fresh,
                        depth + 1,
                        quantify,
                    )),
                }
            }
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                // a binder named as a name the row carries is renamed, so the
                // row keeps its meaning under it
                let carried = held.clone().into_type();
                let renamed: Vec<(String, Type)> = (vars.iter())
                    .filter(|v| {
                        carried.contains(&mut |t| matches!(t, Type::Var(n) if *n == v.name))
                    })
                    .map(|v| {
                        (
                            v.name.clone(),
                            Type::Var(format!("{}${}", v.name, kinds.len())),
                        )
                    })
                    .collect();
                let vars: Vec<Binder> = (vars.iter())
                    .map(|v| match renamed.iter().find(|(n, _)| *n == v.name) {
                        Some((_, Type::Var(name))) => {
                            Binder::with_ownership(name.clone(), v.kind.clone(), v.ownership)
                        }
                        _ => v.clone(),
                    })
                    .collect();
                // its binders count for nothing a row holds (`Caps.under`)
                let outer = kinds.len();
                kinds.extend(vars.iter().map(|v| (v.name.clone(), Kind::Type)));
                let body = self.rows_of_stages(
                    &body.substitute(&renamed),
                    held,
                    kinds,
                    fresh,
                    depth,
                    false,
                );
                kinds.truncate(outer);
                Type::Forall {
                    vars,
                    constraints: constraints.iter().map(|c| c.substitute(&renamed)).collect(),
                    body: Box::new(body),
                }
            }
            // a written qualifier is a field of the arrow (`Ty.elide`, `Ty.fresh`)
            Type::Captured { ty, .. } | Type::Bounded { ty, .. }
                if matches!(**ty, Type::Fun { .. }) =>
            {
                let mut out = t.clone();
                if let Type::Captured { ty, .. } | Type::Bounded { ty, .. } = &mut out {
                    **ty = self.rows_of_stages(ty, held, kinds, fresh, depth, quantify);
                }
                out
            }
            result if depth > 0 && self.bare_hidden(result) => self.bare_result(result, held),
            other => other.clone(),
        }
    }

    /// A parameter read as `Ty.fresh` and `Ty.elide` read it (#295): bare
    /// data is a fresh row, and a parameter that is a function is read
    /// as a signature of its own, its results reaching what its own
    /// parameters reach.
    fn rows_of_param(
        &self,
        param: &Type,
        kinds: &mut Vec<(String, Kind)>,
        fresh: &mut Vec<Binder>,
        quantify: bool,
    ) -> Type {
        match param {
            Type::Fun { .. } | Type::Forall { .. } => {
                self.rows_of_stages(param, &Norm::default(), kinds, fresh, 0, quantify)
            }
            Type::Captured { ty, .. } | Type::Bounded { ty, .. }
                if matches!(**ty, Type::Fun { .. } | Type::Forall { .. }) =>
            {
                let mut param = param.clone();
                if let Type::Captured { ty, .. } | Type::Bounded { ty, .. } = &mut param {
                    **ty = self.rows_of_stages(ty, &Norm::default(), kinds, fresh, 0, quantify);
                }
                param
            }
            _ if quantify && self.bare_hidden(param) => {
                let name = format!("{FRESH}{}", fresh.len());
                kinds.push((name.clone(), Kind::CaptureRow));
                fresh.push(Binder::new(name.clone(), Kind::CaptureRow));
                elided(param.clone(), Type::Var(name))
            }
            _ => param.clone(),
        }
    }

    /// Data with hidden storage written without a qualifier.
    fn bare_hidden(&self, t: &Type) -> bool {
        !matches!(t, Type::Captured { .. } | Type::Bounded { .. }) && self.stores_hidden(t)
    }
}

/// `t` as its signature writes it: without the hidden rows the checker read
/// and the variables it quantified for them, as messages show a signature.
pub fn strip_elided(t: &Type) -> Type {
    match t {
        Type::Captured {
            ty,
            elided: Elided(true),
            ..
        } => strip_elided(ty),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let vars: Vec<Binder> = (vars.iter())
                .filter(|v| !is_elided_row(v))
                .cloned()
                .collect();
            let body = strip_elided(body);
            if vars.is_empty() && constraints.is_empty() {
                return body;
            }
            Type::Forall {
                vars,
                constraints: constraints.clone(),
                body: Box::new(body),
            }
        }
        _ => t.map_children(&mut |c| strip_elided(c)),
    }
}

/// The prefix of a variable quantified for a hidden row: no source can
/// write it, and as `captures` it is a hidden capture (`is_hidden_captures`).
pub(super) const FRESH: &str = "captures$";

/// Whether `v` is a variable quantified for a hidden row the checker read.
pub fn is_elided_row(v: &Binder) -> bool {
    v.name.starts_with(FRESH)
}

impl Checker<'_> {
    /// A bare result holds what the parameters before it reach. It says
    /// nothing of storage only its owner may use, so it also admits that
    /// storage wherever its type can hold it.
    fn bare_result(&self, result: &Type, held: &Norm) -> Type {
        let mut row = held.clone();
        if !self.reach_holds(result, false) {
            row.entries.push(owner_entry());
        }
        elided(result.clone(), row.into_type())
    }
}

fn elided(ty: Type, captures: Type) -> Type {
    Type::Captured {
        ty: Box::new(ty),
        captures: Box::new(captures),
        value: false,
        elided: Elided(true),
    }
}
