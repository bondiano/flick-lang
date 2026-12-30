//! Flat `Deserialize` implementations for [`TypeDef`], [`ModuleRequirement`],
//! and [`ModuleSignature`] without `#[serde(flatten)]` or `#[serde(tag = "...")]`,
//! keeping the wire JSON schema identical while avoiding instantiating
//! `serde::private::de::content::ContentDeserializer` across the type graph on
//! `wasm32`.

use std::fmt;

use serde::de::{self, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};

use super::super::kinds::Kind;
use super::super::services::Operation;
use super::super::ty::{Binder, Ownership, Type, body_option};
use super::super::variance::Variance;
use super::{
    Abi, CapabilityContract, EnumLit, Form, Fundep, ModuleNominalKind, ModuleRequirement,
    ModuleSignature, TypeDef,
};
use crate::iface::Entity;

enum RawParam {
    Name(String),
    Kind((String, bool)),
}

impl<'de> Deserialize<'de> for RawParam {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct ParamVisitor;

        impl<'de> Visitor<'de> for ParamVisitor {
            type Value = RawParam;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a parameter name string or [name, strict_positive] pair")
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> {
                Ok(RawParam::Name(v.to_owned()))
            }

            fn visit_string<E: de::Error>(self, v: String) -> Result<Self::Value, E> {
                Ok(RawParam::Name(v))
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let name: String = seq
                    .next_element()?
                    .ok_or_else(|| de::Error::invalid_length(0, &self))?;
                let pos: bool = seq
                    .next_element()?
                    .ok_or_else(|| de::Error::invalid_length(1, &self))?;
                Ok(RawParam::Kind((name, pos)))
            }
        }

        deserializer.deserialize_any(ParamVisitor)
    }
}

fn into_names<E: de::Error>(items: Vec<RawParam>) -> Result<Vec<String>, E> {
    items
        .into_iter()
        .map(|p| match p {
            RawParam::Name(s) => Ok(s),
            RawParam::Kind(_) => Err(E::custom("expected string type parameter name")),
        })
        .collect()
}

fn into_kind_params<E: de::Error>(items: Vec<RawParam>) -> Result<Vec<(String, bool)>, E> {
    items
        .into_iter()
        .map(|p| match p {
            RawParam::Kind(pair) => Ok(pair),
            RawParam::Name(_) => Err(E::custom("expected [name, bool] kind parameter")),
        })
        .collect()
}

fn take_names<E: de::Error>(items: Option<Vec<RawParam>>) -> Result<Vec<String>, E> {
    into_names(items.ok_or_else(|| de::Error::missing_field("params"))?)
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "flat JSON wire DTO mirroring TypeDef and Form boolean fields"
)]
#[derive(Deserialize)]
struct RawTypeDef {
    kind: Kind,
    form: String,
    #[serde(default)]
    variance: Vec<Variance>,
    #[serde(default)]
    native: Option<String>,
    #[serde(default)]
    stores: bool,
    #[serde(default)]
    waits: Vec<Type>,
    #[serde(default)]
    ownership: Ownership,
    #[serde(default)]
    capabilities: Vec<CapabilityContract>,
    // Form variant fields:
    #[serde(default)]
    literals: Vec<EnumLit>,
    #[serde(default)]
    hidden: bool,
    #[serde(default)]
    constructors: Option<Vec<String>>,
    #[serde(default)]
    abi: Abi,
    #[serde(default)]
    params: Option<Vec<RawParam>>,
    #[serde(default)]
    body: Option<Type>,
    #[serde(default)]
    opaque: bool,
    #[serde(default)]
    requirements: Option<Vec<ModuleRequirement>>,
    #[serde(default)]
    signature: Option<Box<ModuleSignature>>,
    #[serde(default)]
    operations: Option<Vec<Operation>>,
    #[serde(default)]
    effect: bool,
    #[serde(default)]
    param_ownership: Vec<Ownership>,
    #[serde(default)]
    supers: Vec<Type>,
    #[serde(default)]
    fundeps: Vec<Fundep>,
    #[serde(default)]
    methods: Option<Vec<String>>,
    #[serde(default)]
    defaults: Vec<String>,
    #[serde(default)]
    default_sigs: Vec<(String, Type)>,
    #[serde(default)]
    derive: bool,
    #[serde(default)]
    members: Vec<String>,
    #[serde(default)]
    member: Option<Kind>,
    #[serde(default)]
    recursive: bool,
}

const FORM_VARIANTS: &[&str] = &[
    "nominal",
    "adt",
    "error",
    "alias",
    "module-contract",
    "module-signature",
    "service",
    "class",
    "kind",
    "kind-member",
    "type-let",
];

impl<'de> Deserialize<'de> for TypeDef {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = RawTypeDef::deserialize(deserializer)?;
        let form = match raw.form.as_str() {
            "nominal" => Form::Nominal {
                literals: raw.literals,
                hidden: raw.hidden,
            },
            "adt" => Form::Adt {
                constructors: raw
                    .constructors
                    .ok_or_else(|| de::Error::missing_field("constructors"))?,
                abi: raw.abi,
            },
            "error" => Form::Error,
            "alias" => Form::Alias {
                params: take_names(raw.params)?,
                body: raw.body.ok_or_else(|| de::Error::missing_field("body"))?,
                opaque: raw.opaque,
            },
            "module-contract" => Form::ModuleContract {
                requirements: raw
                    .requirements
                    .ok_or_else(|| de::Error::missing_field("requirements"))?,
            },
            "module-signature" => Form::ModuleSignature {
                signature: raw
                    .signature
                    .ok_or_else(|| de::Error::missing_field("signature"))?,
            },
            "service" => Form::Service {
                params: take_names(raw.params)?,
                operations: raw
                    .operations
                    .ok_or_else(|| de::Error::missing_field("operations"))?,
                effect: raw.effect,
            },
            "class" => Form::Class {
                params: take_names(raw.params)?,
                param_ownership: raw.param_ownership,
                supers: raw.supers,
                fundeps: raw.fundeps,
                methods: raw
                    .methods
                    .ok_or_else(|| de::Error::missing_field("methods"))?,
                defaults: raw.defaults,
                default_sigs: raw.default_sigs,
                derive: raw.derive,
            },
            "kind" => Form::Kind {
                params: raw
                    .params
                    .map(into_kind_params)
                    .transpose()?
                    .unwrap_or_default(),
                members: raw.members,
                member: raw.member,
            },
            "kind-member" => Form::KindMember,
            "type-let" => Form::TypeLet {
                params: take_names(raw.params)?,
                body: raw
                    .body
                    .map(|t| {
                        body_option::decode_type(&t)
                            .ok_or_else(|| de::Error::custom("a malformed type-level expression"))
                    })
                    .transpose()?,
                recursive: raw.recursive,
            },
            other => return Err(de::Error::unknown_variant(other, FORM_VARIANTS)),
        };
        Ok(Self {
            kind: raw.kind,
            form,
            variance: raw.variance,
            native: raw.native,
            stores: raw.stores,
            waits: raw.waits,
            ownership: raw.ownership,
            capabilities: raw.capabilities,
        })
    }
}

#[derive(Deserialize)]
struct RawModuleRequirement {
    member: String,
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    identity: Option<Entity>,
    #[serde(default)]
    definition: Option<Box<TypeDef>>,
    #[serde(default)]
    binder: String,
    #[serde(default)]
    signature: Option<Box<ModuleSignature>>,
    #[serde(default)]
    params: Option<Vec<Binder>>,
    #[serde(default)]
    manifest: Option<Type>,
    #[serde(default)]
    ownership: Ownership,
    #[serde(default)]
    ty: Option<Type>,
    #[serde(default)]
    category: Option<ModuleNominalKind>,
    #[serde(default)]
    methods: Vec<(String, Type)>,
    #[serde(default)]
    head: Option<Type>,
    #[serde(default)]
    from: Option<String>,
}

impl<'de> Deserialize<'de> for ModuleRequirement {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = RawModuleRequirement::deserialize(deserializer)?;
        match raw.member.as_str() {
            "kind" => Ok(Self::Kind {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                identity: raw.identity,
                definition: raw
                    .definition
                    .ok_or_else(|| de::Error::missing_field("definition"))?,
            }),
            "module" => Ok(Self::Module {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                binder: raw.binder,
                signature: raw
                    .signature
                    .ok_or_else(|| de::Error::missing_field("signature"))?,
            }),
            "type" => Ok(Self::Type {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                params: raw
                    .params
                    .ok_or_else(|| de::Error::missing_field("params"))?,
                manifest: raw.manifest,
                ownership: raw.ownership,
            }),
            "value" => Ok(Self::Value {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                ty: raw.ty.ok_or_else(|| de::Error::missing_field("ty"))?,
            }),
            "nominal" => Ok(Self::Nominal {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                category: raw
                    .category
                    .ok_or_else(|| de::Error::missing_field("category"))?,
                identity: raw.identity,
                definition: raw.definition,
                methods: raw.methods,
            }),
            "dictionary" => Ok(Self::Dictionary {
                head: raw.head.ok_or_else(|| de::Error::missing_field("head"))?,
                from: raw.from.ok_or_else(|| de::Error::missing_field("from"))?,
            }),
            "proof" => Ok(Self::Proof {
                name: raw.name.ok_or_else(|| de::Error::missing_field("name"))?,
                head: raw.head.ok_or_else(|| de::Error::missing_field("head"))?,
                from: raw.from.ok_or_else(|| de::Error::missing_field("from"))?,
            }),
            other => Err(de::Error::unknown_variant(
                other,
                &[
                    "kind",
                    "module",
                    "type",
                    "value",
                    "nominal",
                    "dictionary",
                    "proof",
                ],
            )),
        }
    }
}

#[derive(Deserialize)]
struct RawModuleSignature {
    signature: String,
    #[serde(default)]
    requirements: Option<Vec<ModuleRequirement>>,
    #[serde(default)]
    group_size: Option<usize>,
    #[serde(default)]
    binder: Option<String>,
    #[serde(default)]
    parameter: Option<Box<ModuleSignature>>,
    #[serde(default)]
    result: Option<Box<ModuleSignature>>,
}

impl<'de> Deserialize<'de> for ModuleSignature {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = RawModuleSignature::deserialize(deserializer)?;
        match raw.signature.as_str() {
            "structure" => Ok(Self::Structure {
                requirements: raw
                    .requirements
                    .ok_or_else(|| de::Error::missing_field("requirements"))?,
            }),
            "parameterized" => Ok(Self::Parameterized {
                group_size: raw
                    .group_size
                    .ok_or_else(|| de::Error::missing_field("group_size"))?,
                binder: raw
                    .binder
                    .ok_or_else(|| de::Error::missing_field("binder"))?,
                parameter: raw
                    .parameter
                    .ok_or_else(|| de::Error::missing_field("parameter"))?,
                result: raw
                    .result
                    .ok_or_else(|| de::Error::missing_field("result"))?,
            }),
            other => Err(de::Error::unknown_variant(
                other,
                &["structure", "parameterized"],
            )),
        }
    }
}
