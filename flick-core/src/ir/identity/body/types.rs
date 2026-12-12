use flick_ir::{Constraint, Constructor, Dict, EnumLit, IrType, JsClass, Lift, Rep, TypeRef};

use super::{Encoder, count, list, node, position, position_scoped, stage};
use crate::ir::identity::ValueId;
use crate::ir::identity::cbor::CborValue;

/// Reserved compiler module carrying checked storage layout wrappers.
const STORAGE_MODULE: &str = "$storage";

/// Prefix on lowered existential witness module names (`$exists:<binder>[.<subpath>]`).
const EXISTS_MODULE_PREFIX: &str = "$exists:";

fn js_class(class: JsClass) -> CborValue {
    match class {
        JsClass::Number => CborValue::Unsigned(0),
        JsClass::String => CborValue::Unsigned(1),
        JsClass::Boolean => CborValue::Unsigned(2),
        JsClass::Bigint => CborValue::Unsigned(3),
        JsClass::Array => CborValue::Unsigned(4),
    }
}

fn rep(value: &Rep) -> CborValue {
    match value {
        Rep::Tagged => node(0, []),
        Rep::Unboxed => node(1, []),
        Rep::Typeof(class) => node(2, [js_class(*class)]),
        Rep::Literal(EnumLit::Int(n)) => node(3, [CborValue::Unsigned(0), (*n).into()]),
        Rep::Literal(EnumLit::String(s)) => node(3, [CborValue::Unsigned(1), s.as_str().into()]),
    }
}

pub(super) fn lift(value: &Lift) -> CborValue {
    match value {
        Lift::Stage { from, to, result } => node(
            0,
            [
                stage(*from),
                stage(*to),
                result.as_deref().map_or(CborValue::Null, lift),
            ],
        ),
        Lift::Eff(inner) => node(1, [lift(inner)]),
    }
}

impl Encoder<'_> {
    pub(super) fn constraint(&mut self, constraint: &Constraint) -> Option<CborValue> {
        Some(CborValue::Array(vec![
            self.symbol(&constraint.module, &constraint.class)?,
            list(&constraint.args, |t| self.ty(t))?,
        ]))
    }

    pub(super) fn ty(&mut self, ty: &TypeRef) -> Option<CborValue> {
        Some(match &**ty {
            IrType::Named { module, name, args } if module == STORAGE_MODULE => {
                node(9, [name.as_str().into(), list(args, |t| self.ty(t))?])
            }
            IrType::Named { module, name, args } if module.starts_with(EXISTS_MODULE_PREFIX) => {
                let rest = module.strip_prefix(EXISTS_MODULE_PREFIX)?;
                let (root, suffix) = rest.split_once('.').map_or((rest, ""), |(r, s)| (r, s));
                node(
                    11,
                    [
                        position(&self.existentials, root)?,
                        suffix.into(),
                        name.as_str().into(),
                        list(args, |t| self.ty(t))?,
                    ],
                )
            }
            IrType::Named { module, name, args } => {
                node(0, [self.symbol(module, name)?, list(args, |t| self.ty(t))?])
            }
            IrType::Var(name) => self.ty_var(name)?,
            IrType::App { head, args } => node(2, [self.ty(head)?, list(args, |t| self.ty(t))?]),
            IrType::Fun {
                param,
                stage: s,
                result,
            } => node(3, [self.ty(param)?, stage(*s), self.ty(result)?]),
            IrType::Tuple(fields) => node(4, [list(fields, |t| self.ty(t))?]),
            IrType::Record { fields, tail: None } => node(
                5,
                [list(fields, |(label, t)| {
                    Some(CborValue::Array(vec![label.as_str().into(), self.ty(t)?]))
                })?],
            ),
            IrType::Record {
                fields,
                tail: Some(tail_var),
            } => {
                let (tail_idx, _) = position_scoped(&self.type_vars, tail_var)?;
                node(
                    6,
                    [
                        list(fields, |(label, t)| {
                            Some(CborValue::Array(vec![label.as_str().into(), self.ty(t)?]))
                        })?,
                        CborValue::Unsigned(tail_idx),
                    ],
                )
            }
            IrType::Forall {
                vars,
                constraints,
                body,
            } => self.with_type_vars(vars, |this| {
                Some(node(
                    7,
                    [
                        count(vars.len())?,
                        list(constraints, |c| this.constraint(c))?,
                        this.ty(body)?,
                    ],
                ))
            })?,
            IrType::Exists {
                binder,
                contract,
                body,
            } => {
                let contract = self.ty(contract)?;
                let body = self.with_existential(binder, |this| this.ty(body))?;
                node(10, [contract, body])
            }
        })
    }

    fn ty_var(&self, name: &str) -> Option<CborValue> {
        let type_var = position_scoped(&self.type_vars, name);
        let region = position_scoped(&self.regions, name);
        match (type_var, region) {
            (Some((t_idx, t_seq)), Some((r_idx, r_seq))) => {
                if r_seq > t_seq {
                    Some(node(8, [CborValue::Unsigned(r_idx)]))
                } else {
                    Some(node(1, [CborValue::Unsigned(t_idx)]))
                }
            }
            (Some((t_idx, _)), None) => Some(node(1, [CborValue::Unsigned(t_idx)])),
            (None, Some((r_idx, _))) => Some(node(8, [CborValue::Unsigned(r_idx)])),
            (None, None) => None,
        }
    }

    pub(in super::super) fn optional_type(&mut self, ty: Option<&TypeRef>) -> Option<CborValue> {
        ty.map_or(Some(CborValue::Null), |t| self.ty(t))
    }

    pub(super) fn constructor(&mut self, ctor: &Constructor) -> Option<CborValue> {
        let origin = self.origins.get(&ctor.module)?;
        Some(CborValue::Array(vec![
            CborValue::Array(vec![
                origin.as_str().into(),
                ctor.module.as_str().into(),
                ctor.ty.as_str().into(),
                ctor.name.as_str().into(),
            ]),
            count(ctor.arity)?,
            rep(&ctor.rep),
            count(ctor.dicts)?,
            list(&ctor.fields, |t| self.ty(t))?,
            list(&ctor.type_args, |t| self.ty(t))?,
        ]))
    }

    pub(super) fn dict(&mut self, dict: &Dict) -> Option<CborValue> {
        Some(match dict {
            Dict::Instance { module, name, args } => node(
                0,
                [self.symbol(module, name)?, list(args, |d| self.dict(d))?],
            ),
            Dict::Given(name) => node(1, [position(&self.givens, name)?]),
            Dict::Value { module, name } => {
                let id = ValueId::new(self.origins, module, name)?;
                let symbol = id.wire();
                self.references.insert(id);
                node(2, [symbol])
            }
            Dict::Opened { binder, field } => {
                node(3, [position(&self.locals, binder)?, field.as_str().into()])
            }
            Dict::Field(local) => node(4, [position(&self.locals, local)?]),
            Dict::Super { dict, class } => node(5, [self.dict(dict)?, class.as_str().into()]),
            Dict::Structural { class, fields } => {
                node(6, [class.as_str().into(), list(fields, |d| self.dict(d))?])
            }
            Dict::Primitive { constraint, labels } => node(
                7,
                [
                    constraint.as_str().into(),
                    list(labels, |label| Some(label.as_str().into()))?,
                ],
            ),
            Dict::Site { place, definition } => {
                node(8, [place.as_str().into(), definition.as_str().into()])
            }
            Dict::Error => return None,
        })
    }
}
