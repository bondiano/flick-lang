//! Canonical encoding for [`TypeDef`], [`Form`], [`ModuleSignature`], [`Export`], and [`Instance`].

use flick_ir::{EnumLit, JsClass, OpClass};

use crate::iface::{Entity, Export};
use crate::types::{
    Abi, Binder, Form, Fundep, Instance, Kind, ModuleNominalKind, ModuleRequirement,
    ModuleSignature, Operation, Ownership, Type, TypeDef,
};

use super::NonCanonical;
use super::encoder::{Encoder, count, list, node, ownership_tag, variance_tag};
use crate::ir::identity::cbor::CborValue;
use crate::ir::identity::logical::decl_tag;

fn encode_enum_lit(lit: &EnumLit) -> CborValue {
    match lit {
        EnumLit::Int(n) => node(0, [(*n).into()]),
        EnumLit::String(s) => node(1, [s.as_str().into()]),
    }
}

/// A capability contract: its class and what each argument needs.
fn encode_contract(class: &str, when: &[(usize, String)]) -> CborValue {
    let when = when
        .iter()
        .map(|(index, class)| CborValue::Array(vec![count(*index), class.as_str().into()]))
        .collect();
    CborValue::Array(vec![class.into(), CborValue::Array(when)])
}

const fn js_class_tag(class: JsClass) -> u8 {
    match class {
        JsClass::Number => 0,
        JsClass::String => 1,
        JsClass::Boolean => 2,
        JsClass::Bigint => 3,
        JsClass::Array => 4,
    }
}

fn encode_abi(abi: &Abi) -> CborValue {
    match abi {
        Abi::Tagged => node(0, []),
        Abi::Unboxed => node(1, []),
        Abi::Untagged(classes) => node(
            2,
            [CborValue::Array(
                classes.iter().map(|c| js_class_tag(*c).into()).collect(),
            )],
        ),
        Abi::Literal(lits) => node(
            3,
            [CborValue::Array(lits.iter().map(encode_enum_lit).collect())],
        ),
    }
}

const fn op_class_tag(class: OpClass) -> u8 {
    match class {
        OpClass::Tail => 0,
        OpClass::Abort => 1,
        OpClass::Control => 2,
    }
}

const fn nominal_category_tag(category: ModuleNominalKind) -> u8 {
    match category {
        ModuleNominalKind::Class => 0,
        ModuleNominalKind::Service => 1,
    }
}

fn encode_fundep(fundep: &Fundep) -> CborValue {
    CborValue::Array(vec![
        CborValue::Array(fundep.from.iter().map(|&i| count(i)).collect()),
        CborValue::Array(fundep.to.iter().map(|&i| count(i)).collect()),
    ])
}

fn kind_arity(mut kind: &Kind) -> usize {
    let mut arity = 0;
    while let Kind::Arrow(_, result) = kind {
        arity += 1;
        kind = result;
    }
    arity
}

fn normalized_class_ownership(param_count: usize, ownership: &[Ownership]) -> CborValue {
    let len = param_count.max(ownership.len());
    let items = (0..len)
        .map(|i| {
            let own = ownership.get(i).copied().unwrap_or(Ownership::Unrestricted);
            ownership_tag(own).into()
        })
        .collect();
    CborValue::Array(items)
}

impl Encoder<'_> {
    pub(super) fn encode_type_def(&mut self, def: &TypeDef) -> Result<CborValue, NonCanonical> {
        let TypeDef {
            kind,
            form,
            variance,
            native,
            stores,
            waits,
            ownership,
            capabilities,
        } = def;
        let encoded_kind = self.encode_kind(kind)?;
        let encoded_form = self.encode_form(form)?;
        let encoded_variance =
            CborValue::Array(variance.iter().map(|v| variance_tag(*v).into()).collect());
        let encoded_native = native.as_deref().map_or(CborValue::Null, CborValue::from);
        let arity = kind_arity(kind);
        let encoded_waits = self
            .with_type_binders((0..arity).map(|i| format!("${i}")), |this| {
                list(waits, |w| this.encode_type(w))
            })?;
        let mut encoded = vec![
            encoded_kind,
            encoded_form,
            encoded_variance,
            encoded_native,
            CborValue::Bool(*stores),
            encoded_waits,
            ownership_tag(*ownership).into(),
        ];
        // a type without a contract keeps the identity it had before contracts
        if !capabilities.is_empty() {
            encoded.push(list(capabilities, |c| {
                Ok(encode_contract(&c.class, &c.when))
            })?);
        }
        Ok(CborValue::Array(encoded))
    }

    fn encode_form(&mut self, form: &Form) -> Result<CborValue, NonCanonical> {
        Ok(match form {
            Form::Nominal { literals, hidden } => node(
                0,
                [
                    CborValue::Array(literals.iter().map(encode_enum_lit).collect()),
                    CborValue::Bool(*hidden),
                ],
            ),
            Form::Adt { constructors, abi } => node(
                1,
                [
                    CborValue::Array(constructors.iter().map(|c| c.as_str().into()).collect()),
                    encode_abi(abi),
                ],
            ),
            Form::Error => node(2, []),
            Form::Alias {
                params,
                body,
                opaque,
            } => {
                let encoded_body =
                    self.with_type_binders(params.iter().cloned(), |this| this.encode_type(body))?;
                node(
                    3,
                    [count(params.len()), encoded_body, CborValue::Bool(*opaque)],
                )
            }
            Form::ModuleContract { requirements } => {
                node(4, [self.encode_requirements(requirements)?])
            }
            Form::ModuleSignature { signature } => {
                node(5, [self.encode_module_signature(signature)?])
            }
            Form::Service {
                params,
                operations,
                effect,
            } => {
                let encoded_ops = self.with_type_binders(params.iter().cloned(), |this| {
                    list(operations, |op| this.encode_operation(op))
                })?;
                node(
                    6,
                    [count(params.len()), encoded_ops, CborValue::Bool(*effect)],
                )
            }
            Form::Class { .. } => self.encode_class_form(form)?,
            Form::Kind {
                params,
                members,
                member,
            } => self.encode_kind_form(params, members, member.as_ref())?,
            Form::KindMember => node(9, []),
            Form::TypeLet {
                params,
                body,
                recursive,
            } => {
                let encoded_body = match body {
                    None => CborValue::Null,
                    Some(body) => self.encode_body(body)?,
                };
                node(
                    10,
                    [
                        count(params.len()),
                        encoded_body,
                        CborValue::Bool(*recursive),
                    ],
                )
            }
        })
    }

    fn encode_class_form(&mut self, form: &Form) -> Result<CborValue, NonCanonical> {
        let Form::Class {
            params,
            param_ownership,
            supers,
            fundeps,
            methods,
            defaults,
            default_sigs,
            derive,
        } = form
        else {
            unreachable!("encode_class_form only receives Form::Class");
        };
        let (encoded_supers, encoded_default_sigs) =
            self.with_type_binders(params.iter().cloned(), |this| {
                let supers = list(supers, |s| this.encode_type(s))?;
                let default_sigs = list(default_sigs, |(name, ty)| {
                    Ok(CborValue::Array(vec![
                        name.as_str().into(),
                        this.encode_type(ty)?,
                    ]))
                })?;
                Ok((supers, default_sigs))
            })?;
        Ok(node(
            7,
            [
                count(params.len()),
                normalized_class_ownership(params.len(), param_ownership),
                encoded_supers,
                CborValue::Array(fundeps.iter().map(encode_fundep).collect()),
                CborValue::Array(methods.iter().map(|m| m.as_str().into()).collect()),
                CborValue::Array(defaults.iter().map(|d| d.as_str().into()).collect()),
                encoded_default_sigs,
                CborValue::Bool(*derive),
            ],
        ))
    }

    fn encode_kind_form(
        &mut self,
        params: &[(String, bool)],
        members: &[String],
        member: Option<&Kind>,
    ) -> Result<CborValue, NonCanonical> {
        let positivity = CborValue::Array(
            params
                .iter()
                .map(|(_, pos)| CborValue::Bool(*pos))
                .collect(),
        );
        let encoded_member = self.with_bound_kind_vars(
            params.iter().map(|(n, _)| n.clone()),
            |this| match member {
                None => Ok(CborValue::Null),
                Some(kind) => this.encode_kind(kind),
            },
        )?;
        Ok(node(
            8,
            [
                positivity,
                CborValue::Array(members.iter().map(|m| m.as_str().into()).collect()),
                encoded_member,
            ],
        ))
    }

    fn encode_operation(&mut self, operation: &Operation) -> Result<CborValue, NonCanonical> {
        Ok(CborValue::Array(vec![
            operation.name.as_str().into(),
            self.encode_type(&operation.ty)?,
            op_class_tag(operation.class).into(),
        ]))
    }

    pub(super) fn encode_module_signature(
        &mut self,
        signature: &ModuleSignature,
    ) -> Result<CborValue, NonCanonical> {
        Ok(match signature {
            ModuleSignature::Structure { requirements } => {
                node(0, [self.encode_requirements(requirements)?])
            }
            ModuleSignature::Parameterized {
                group_size,
                binder,
                parameter,
                result,
            } => {
                let encoded_param = self.encode_module_signature(parameter)?;
                let encoded_result = self.with_module_binders([binder.clone()], |this| {
                    this.encode_module_signature(result)
                })?;
                node(1, [count(*group_size), encoded_param, encoded_result])
            }
        })
    }

    fn encode_requirements(
        &mut self,
        requirements: &[ModuleRequirement],
    ) -> Result<CborValue, NonCanonical> {
        let binders: Vec<String> = requirements
            .iter()
            .filter_map(|req| match req {
                ModuleRequirement::Module { binder, .. } if !binder.is_empty() => {
                    Some(binder.clone())
                }
                _ => None,
            })
            .collect();
        self.with_module_binders(binders, |this| {
            list(requirements, |req| this.encode_requirement(req))
        })
    }

    fn encode_requirement(&mut self, req: &ModuleRequirement) -> Result<CborValue, NonCanonical> {
        Ok(match req {
            ModuleRequirement::Kind {
                name,
                identity,
                definition,
            } => node(
                0,
                [
                    name.as_str().into(),
                    match identity {
                        None => CborValue::Null,
                        Some(entity) => self.encode_entity(entity)?,
                    },
                    self.encode_type_def(definition)?,
                ],
            ),
            ModuleRequirement::Module {
                name,
                binder,
                signature,
            } => node(
                1,
                [
                    name.as_str().into(),
                    CborValue::Bool(!binder.is_empty()),
                    self.encode_module_signature(signature)?,
                ],
            ),
            ModuleRequirement::Type {
                name,
                params,
                manifest,
                ownership,
            } => self.encode_type_requirement(name, params, manifest.as_ref(), *ownership)?,
            ModuleRequirement::Value { name, ty } => {
                node(3, [name.as_str().into(), self.encode_type(ty)?])
            }
            ModuleRequirement::Nominal {
                name,
                category,
                identity,
                definition,
                methods,
            } => self.encode_nominal_requirement(
                name,
                *category,
                identity.as_ref(),
                definition.as_deref(),
                methods,
            )?,
            ModuleRequirement::Dictionary { head, from } => {
                node(5, [self.encode_type(head)?, from.as_str().into()])
            }
            ModuleRequirement::Proof { name, head, from } => node(
                6,
                [
                    name.as_str().into(),
                    self.encode_type(head)?,
                    from.as_str().into(),
                ],
            ),
        })
    }

    fn encode_type_requirement(
        &mut self,
        name: &str,
        params: &[Binder],
        manifest: Option<&Type>,
        ownership: Ownership,
    ) -> Result<CborValue, NonCanonical> {
        let encoded_params = list(params, |b| {
            Ok(CborValue::Array(vec![
                self.encode_kind(&b.kind)?,
                ownership_tag(b.ownership).into(),
            ]))
        })?;
        let encoded_manifest = self.with_type_binders(
            params.iter().map(|b| b.name.clone()),
            |this| match manifest {
                None => Ok(CborValue::Null),
                Some(ty) => this.encode_type(ty),
            },
        )?;
        Ok(node(
            2,
            [
                name.into(),
                encoded_params,
                encoded_manifest,
                ownership_tag(ownership).into(),
            ],
        ))
    }

    fn encode_nominal_requirement(
        &mut self,
        name: &str,
        category: ModuleNominalKind,
        identity: Option<&Entity>,
        definition: Option<&TypeDef>,
        methods: &[(String, Type)],
    ) -> Result<CborValue, NonCanonical> {
        let encoded_identity = match identity {
            None => CborValue::Null,
            Some(entity) => self.encode_entity(entity)?,
        };
        let encoded_def = match definition {
            None => CborValue::Null,
            Some(def) => self.encode_type_def(def)?,
        };
        let nominal_params: Vec<String> = definition
            .and_then(|def| match &def.form {
                Form::Class { params, .. } | Form::Service { params, .. } => Some(params.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let encoded_methods = self.with_type_binders(nominal_params, |this| {
            list(methods, |(m_name, ty)| {
                Ok(CborValue::Array(vec![
                    m_name.as_str().into(),
                    this.encode_type(ty)?,
                ]))
            })
        })?;
        Ok(node(
            4,
            [
                name.into(),
                nominal_category_tag(category).into(),
                encoded_identity,
                encoded_def,
                encoded_methods,
            ],
        ))
    }

    pub(super) fn encode_export(&mut self, export: &Export) -> Result<CborValue, NonCanonical> {
        let Export {
            entity,
            decl,
            parent,
            scheme,
            definition,
            blocked,
            // Presentation/re-export path metadata, excluded from semantic contract.
            at: _,
            #[cfg(not(target_arch = "wasm32"))]
                via: _,
        } = export;
        Ok(CborValue::Array(vec![
            self.encode_entity(entity)?,
            CborValue::Unsigned(decl_tag(*decl)),
            parent.as_deref().map_or(CborValue::Null, CborValue::from),
            match scheme {
                None => CborValue::Null,
                Some(ty) => self.encode_type(ty)?,
            },
            match definition {
                None => CborValue::Null,
                Some(def) => self.encode_type_def(def)?,
            },
            blocked.as_deref().map_or(CborValue::Null, CborValue::from),
        ]))
    }

    pub(super) fn encode_instance(
        &mut self,
        instance: &Instance,
    ) -> Result<CborValue, NonCanonical> {
        let Instance {
            implicit,
            module,
            // Display text for diagnostics, excluded from semantic contract.
            name: _,
            vars,
            context,
            head,
        } = instance;
        let encoded_module = self.encode_module(module)?;
        let encoded_vars = list(vars, |b| {
            Ok(CborValue::Array(vec![
                self.encode_kind(&b.kind)?,
                ownership_tag(b.ownership).into(),
            ]))
        })?;
        let (encoded_context, encoded_head) =
            self.with_type_binders(vars.iter().map(|b| b.name.clone()), |this| {
                let ctx = list(context, |c| this.encode_type(c))?;
                let head = this.encode_type(head)?;
                Ok((ctx, head))
            })?;
        Ok(CborValue::Array(vec![
            CborValue::Bool(*implicit),
            encoded_module,
            encoded_vars,
            encoded_context,
            encoded_head,
        ]))
    }
}
