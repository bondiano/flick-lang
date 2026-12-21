//! Service operation stage promotion and `ServiceImplIn` record projection.

use crate::types::Elem;

use super::super::env::{Form, TypeDef};
use super::super::kinds::Kind;
use super::super::ty::{ArrowStage, Effects, Row, Type};
use super::{has_arrow, has_runtime_arrow};

/// The definition of `S.Impl` for the service definition `def`.
pub fn impl_def(def: &TypeDef) -> Option<TypeDef> {
    let Form::Service {
        params, operations, ..
    } = &def.form
    else {
        return None;
    };
    let fields = operations
        .iter()
        .map(|op| (Elem::named(&op.name), own_type(&op.ty, params.len())))
        .collect();
    Some(TypeDef::of(
        with_result(&def.kind, Kind::Type),
        Form::Alias {
            params: params.clone(),
            body: Type::Record(Row::closed(fields)),
            opaque: false,
        },
    ))
}

/// An operation's scheme without the service's own parameters, which come
/// first among its variables.
fn own_type(scheme: &Type, params: usize) -> Type {
    match scheme {
        Type::Forall {
            vars,
            constraints,
            body,
        } if params > 0 => {
            if vars.len() <= params && constraints.is_empty() {
                return (**body).clone();
            }
            Type::Forall {
                vars: vars.iter().skip(params).cloned().collect(),
                constraints: constraints.clone(),
                body: body.clone(),
            }
        }
        other => other.clone(),
    }
}

fn with_result(kind: &Kind, result: Kind) -> Kind {
    match kind {
        Kind::Arrow(param, rest) => Kind::arrow((**param).clone(), with_result(rest, result)),
        _ => result,
    }
}

/// Promotes the final arrow of a service/effect operation declared with pure
/// arrows (`a -> b`) to an empty-row runtime stage (`a ->{} b`), keeping the
/// service implementation ABI uniform while allowing `->` in `service` decls.
pub fn promote_operation_stage(ty: Type) -> Type {
    if has_runtime_arrow(&ty) {
        return ty;
    }
    promote_last_arrow(ty)
}

fn promote_last_arrow(ty: Type) -> Type {
    match ty {
        Type::Captured {
            ty,
            captures,
            value,
            elided,
        } => Type::Captured {
            ty: Box::new(promote_last_arrow(*ty)),
            captures,
            value,
            elided,
        },
        Type::Bounded { ty, captures } => Type::Bounded {
            ty: Box::new(promote_last_arrow(*ty)),
            captures,
        },
        Type::Forall {
            vars,
            constraints,
            body,
        } => Type::Forall {
            vars,
            constraints,
            body: Box::new(promote_last_arrow(*body)),
        },
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => {
            if has_arrow(&result) {
                Type::Fun {
                    param_name,
                    param,
                    effects,
                    stage,
                    result: Box::new(promote_last_arrow(*result)),
                }
            } else {
                Type::Fun {
                    param_name,
                    param,
                    effects: None,
                    stage: ArrowStage::Runtime,
                    result,
                }
            }
        }
        other => other,
    }
}

/// Record type of `ServiceImplIn ambient {S args}`: each operation of `S`
/// instantiated with `args`, with `ambient` unioned into its runtime arrow(s).
pub fn impl_fields_in(
    def: &TypeDef,
    args: &[&Type],
    ambient: &Type,
    sync: &[super::super::lang::Sync],
) -> Option<Type> {
    let Form::Service {
        params, operations, ..
    } = &def.form
    else {
        return None;
    };
    if params.len() != args.len() {
        return None;
    }
    let subst: Vec<(String, Type)> = params
        .iter()
        .zip(args)
        .map(|(p, a)| (p.clone(), (*a).clone()))
        .collect();
    let fields = operations
        .iter()
        .map(|op| {
            let own = own_type(&op.ty, params.len());
            let inst = if subst.is_empty() {
                own
            } else {
                own.substitute(&subst)
            };
            (Elem::named(&op.name), add_ambient(inst, ambient, sync))
        })
        .collect();
    Some(Type::Record(Row::closed(fields)))
}

fn add_ambient(ty: Type, ambient: &Type, sync: &[super::super::lang::Sync]) -> Type {
    match ty {
        Type::Captured {
            ty,
            captures,
            value,
            elided,
        } => Type::Captured {
            ty: Box::new(add_ambient(*ty, ambient, sync)),
            captures,
            value,
            elided,
        },
        Type::Bounded { ty, captures } => Type::Bounded {
            ty: Box::new(add_ambient(*ty, ambient, sync)),
            captures,
        },
        Type::Forall {
            vars,
            constraints,
            body,
        } => Type::Forall {
            vars,
            constraints,
            body: Box::new(add_ambient(*body, ambient, sync)),
        },
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => {
            let (effects, stage) = match (effects, stage) {
                (Some(mut e), _) => {
                    e.services = Type::Union(Box::new(ambient.clone()), Box::new(e.services));
                    e.sync = super::super::ty::sync_rows_with(&e.services, &e.errors, sync);
                    (Some(e), ArrowStage::Pure)
                }
                (None, ArrowStage::Runtime) => {
                    let services =
                        Type::Union(Box::new(ambient.clone()), Box::new(Type::empty_row()));
                    let errors = Type::empty_row();
                    (
                        Some(Box::new(Effects::new_in(services, errors, sync))),
                        ArrowStage::Pure,
                    )
                }
                (None, other) => (None, other),
            };
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result: Box::new(add_ambient(*result, ambient, sync)),
            }
        }
        other => other,
    }
}
