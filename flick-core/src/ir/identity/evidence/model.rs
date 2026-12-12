//! Data types for Level 1 dynamic parameters and Level 2 declaration/lookup evidence (`flick:evidence:v1`).

use std::collections::BTreeMap;

use flick_ir::Dict;

use crate::types::Type;

use super::decode;
use crate::ir::identity::address::EvidenceHash;
use crate::ir::identity::cbor::{CborError, CborValue, DecodeLimits, FrameError};
use crate::ir::identity::logical::{DefId, ModuleIdentity};
use crate::ir::identity::types::NonCanonical;

/// Checkout-independent logical identity of a declared class instance.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct InstanceId {
    /// Defining module identity (source module or generative module application).
    pub module: ModuleIdentity,
    /// Canonical instance name within its defining module.
    pub name: String,
}

impl InstanceId {
    /// Constructs a validated [`InstanceId`], returning `None` if `module` is unresolved or `name` is empty.
    #[must_use]
    pub fn try_new(module: ModuleIdentity, name: impl Into<String>) -> Option<Self> {
        let name = name.into();
        (module.is_resolved() && !name.is_empty()).then_some(Self { module, name })
    }

    /// Resolves `(module, name)` against `provenance` into a validated [`InstanceId`].
    ///
    /// # Errors
    ///
    /// Returns [`NonCanonical::MissingProvenance`] if `module` is absent from `provenance`, or
    /// [`NonCanonical::InvalidIdentity`] if `name` is empty or the provenance entry is unresolved.
    pub fn from_provenance(
        module: &str,
        name: &str,
        provenance: &BTreeMap<String, ModuleIdentity>,
    ) -> Result<Self, NonCanonical> {
        let identity = provenance
            .get(module)
            .ok_or_else(|| NonCanonical::MissingProvenance(module.to_owned()))?;
        Self::try_new(identity.clone(), name).ok_or_else(|| {
            NonCanonical::InvalidIdentity(format!("invalid instance `{module}.{name}`"))
        })
    }

    /// Encodes this [`InstanceId`] as an unframed canonical [`CborValue`]: `[module_identity, name]`.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if `module` is unresolved or `name` is empty.
    pub fn to_cbor(&self) -> Result<CborValue, CborError> {
        if self.name.is_empty() || !self.module.is_resolved() {
            return Err(CborError::InvalidSemanticValue(
                "InstanceId requires a resolved ModuleIdentity and non-empty name",
            ));
        }
        Ok(CborValue::Array(vec![
            self.module.to_cbor()?,
            CborValue::Text(self.name.clone()),
        ]))
    }

    /// Decodes and validates an [`InstanceId`] from an unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the shape or invariants fail.
    pub fn from_cbor(value: &CborValue) -> Result<Self, CborError> {
        decode::decode_instance_id(value)
    }
}

/// Level 1 identity: canonical De Bruijn reference to a runtime-supplied dictionary parameter.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DynamicDictRef {
    /// Dictionary parameter of an enclosing signature, abstraction, or instance (`Dict::Given`).
    Given(u64),
    /// Dictionary field bound by a matched GADT constructor pattern (`Dict::Field`).
    Field(u64),
    /// Dictionary field projected from a lexically unpacked `Module Sig` local (`Dict::Opened`).
    Opened { binder: u64, field: String },
}

/// Static vs dynamic classification of a canonical evidence tree.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EvidenceMode {
    /// Entire evidence tree is statically resolved (contains no `Given`, `Field`, or `Opened`).
    Static,
    /// Root node is itself a dynamic runtime dictionary parameter (`Given`, `Field`, or `Opened`).
    Dynamic,
    /// Outer structure is static, but at least one nested argument depends on a dynamic parameter.
    Parameterized,
}

/// An explicit type-relation witness discharged alongside selected dictionary evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeRelationWitness {
    /// Type equality witness (`TypeEq lhs rhs`), preserving argument order.
    TypeEq { lhs: Type, rhs: Type },
    /// Functional-dependency / associated-result witness fixing determined arguments.
    Fundep {
        class: DefId,
        determining: Vec<Type>,
        determined: Vec<Type>,
    },
    /// Compiler-solved relation witness (`HasField`, `Project`, `Overlay`, `Outlives`, etc.).
    Relation {
        constraint: Type,
        labels: Vec<String>,
    },
}

/// Decoded canonical representation of a [`TypeRelationWitness`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalWitness {
    /// Canonical `TypeEq` witness (`[0, lhs_type, rhs_type]`).
    TypeEq { lhs: CborValue, rhs: CborValue },
    /// Canonical functional-dependency witness (`[1, class_def_id, [det...], [res...]]`).
    Fundep {
        class: DefId,
        determining: Vec<CborValue>,
        determined: Vec<CborValue>,
    },
    /// Canonical compiler-relation witness (`[2, constraint_type, [utf16_sorted_labels...]]`).
    Relation {
        constraint: CborValue,
        labels: Vec<String>,
    },
}

/// Input tree for Level 2 declaration/lookup evidence canonicalization (`flick:evidence:v1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EvidenceInput {
    /// Selected class instance with optional class `DefId`, type args, substitutions, witnesses, and nested args.
    Instance {
        module: String,
        name: String,
        class: Option<DefId>,
        type_args: Vec<Type>,
        substitutions: Vec<Type>,
        witnesses: Vec<TypeRelationWitness>,
        args: Vec<EvidenceInput>,
    },
    /// Dynamic enclosing dictionary parameter (`Dict::Given`).
    Given(String),
    /// Statically named dictionary value (`Dict::Value`), optionally carrying an explicit `DefId`.
    Value {
        module: String,
        name: String,
        def_id: Option<DefId>,
        type_args: Vec<Type>,
        witnesses: Vec<TypeRelationWitness>,
    },
    /// Dynamic opened-module dictionary field (`Dict::Opened`).
    Opened { binder: String, field: String },
    /// Dynamic GADT constructor field dictionary (`Dict::Field`).
    Field(String),
    /// Superclass projection (`Dict::Super`).
    Super {
        dict: Box<EvidenceInput>,
        class: String,
    },
    /// Quantified superclass dictionary function (`Dict::Lambda`).
    Lambda {
        params: Vec<String>,
        body: Box<EvidenceInput>,
    },
    /// Application of a quantified superclass dictionary function (`Dict::Apply`).
    Apply {
        func: Box<EvidenceInput>,
        args: Vec<EvidenceInput>,
    },
    /// Positional structural evidence (`Dict::Structural` for tuples or pre-ordered IR records).
    Structural {
        class: String,
        fields: Vec<EvidenceInput>,
    },
    /// Labeled structural record evidence; fields normalize to strict UTF-16 key order (`cmp_utf16`).
    StructuralRecord {
        class: String,
        fields: Vec<(String, EvidenceInput)>,
    },
    /// Compiler-solved row primitive (`Dict::Primitive`); labels normalize to strict UTF-16 order.
    Primitive {
        constraint: String,
        labels: Vec<String>,
    },
    /// Call-site evidence (`Dict::Site`).
    Site { place: String, definition: String },
    /// Error-recovery marker (`Dict::Error`); always rejected with [`NonCanonical::ErrorDict`].
    Error,
}

impl EvidenceInput {
    /// Converts a lowered [`Dict`] tree into an [`EvidenceInput`].
    #[must_use]
    pub fn from_dict(dict: &Dict) -> Self {
        match dict {
            Dict::Instance { module, name, args } => Self::Instance {
                module: module.clone(),
                name: name.clone(),
                class: None,
                type_args: Vec::new(),
                substitutions: Vec::new(),
                witnesses: Vec::new(),
                args: args.iter().map(Self::from_dict).collect(),
            },
            Dict::Given(name) => Self::Given(name.clone()),
            Dict::Value { module, name } => Self::Value {
                module: module.clone(),
                name: name.clone(),
                def_id: None,
                type_args: Vec::new(),
                witnesses: Vec::new(),
            },
            Dict::Opened { binder, field } => Self::Opened {
                binder: binder.clone(),
                field: field.clone(),
            },
            Dict::Field(local) => Self::Field(local.clone()),
            Dict::Super { dict, class } => Self::Super {
                dict: Box::new(Self::from_dict(dict)),
                class: class.clone(),
            },
            Dict::Lambda { params, body } => Self::Lambda {
                params: params.clone(),
                body: Box::new(Self::from_dict(body)),
            },
            Dict::Apply { func, args } => Self::Apply {
                func: Box::new(Self::from_dict(func)),
                args: args.iter().map(Self::from_dict).collect(),
            },
            Dict::Structural { class, fields } => Self::Structural {
                class: class.clone(),
                fields: fields.iter().map(Self::from_dict).collect(),
            },
            Dict::Primitive { constraint, labels } => Self::Primitive {
                constraint: constraint.clone(),
                labels: labels.clone(),
            },
            Dict::Site { place, definition } => Self::Site {
                place: place.clone(),
                definition: definition.clone(),
            },
            Dict::Error => Self::Error,
        }
    }
}

impl From<&Dict> for EvidenceInput {
    fn from(dict: &Dict) -> Self {
        Self::from_dict(dict)
    }
}

/// Canonical, decoded node of a Level 2 declaration/lookup evidence tree (`flick:evidence:v1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalEvidenceNode {
    /// Tag `0`: selected class instance and nested evidence.
    Instance {
        target: InstanceId,
        class: Option<DefId>,
        type_args: Vec<CborValue>,
        substitutions: Vec<CborValue>,
        witnesses: Vec<CanonicalWitness>,
        args: Vec<CanonicalEvidenceNode>,
    },
    /// Tag `1`: dynamic dictionary parameter (`Dict::Given`) by De Bruijn index.
    Given(u64),
    /// Tag `2`: static named dictionary value (`Dict::Value`) by resolved [`DefId`].
    Value {
        def_id: DefId,
        type_args: Vec<CborValue>,
        witnesses: Vec<CanonicalWitness>,
    },
    /// Tag `3`: dynamic opened-module dictionary field (`Dict::Opened`) by local De Bruijn index.
    Opened { binder: u64, field: String },
    /// Tag `4`: dynamic GADT constructor dictionary (`Dict::Field`) by local De Bruijn index.
    Field(u64),
    /// Tag `5`: superclass projection (`Dict::Super`).
    Super {
        dict: Box<CanonicalEvidenceNode>,
        class: String,
    },
    /// Tag `6`: positional structural evidence (`Dict::Structural`).
    Structural {
        class: String,
        fields: Vec<CanonicalEvidenceNode>,
    },
    /// Tag `7`: compiler-solved row primitive (`Dict::Primitive`), UTF-16 sorted unique labels.
    Primitive {
        constraint: String,
        labels: Vec<String>,
    },
    /// Tag `8`: call-site evidence (`Dict::Site`).
    Site { place: String, definition: String },
    /// Tag `9`: labeled structural record evidence, sorted strictly by UTF-16 label order.
    StructuralRecord {
        class: String,
        fields: Vec<(String, CanonicalEvidenceNode)>,
    },
    /// Tag `10`: quantified superclass dictionary function (`Dict::Lambda`) by binder arity.
    Lambda {
        arity: u64,
        body: Box<CanonicalEvidenceNode>,
    },
    /// Tag `11`: application of a quantified superclass dictionary function (`Dict::Apply`).
    Apply {
        func: Box<CanonicalEvidenceNode>,
        args: Vec<CanonicalEvidenceNode>,
    },
}

impl CanonicalEvidenceNode {
    fn has_free_dynamic(&self, depth: u64) -> bool {
        match self {
            Self::Given(idx) => *idx >= depth,
            Self::Opened { .. } | Self::Field(_) => true,
            Self::Value { .. } | Self::Primitive { .. } | Self::Site { .. } => false,
            Self::Instance { args, .. } | Self::Structural { fields: args, .. } => {
                args.iter().any(|a| a.has_free_dynamic(depth))
            }
            Self::StructuralRecord { fields, .. } => fields
                .iter()
                .any(|(_, field)| field.has_free_dynamic(depth)),
            Self::Super { dict, .. } => dict.has_free_dynamic(depth),
            Self::Lambda { arity, body } => body.has_free_dynamic(depth.saturating_add(*arity)),
            Self::Apply { func, args } => {
                func.has_free_dynamic(depth) || args.iter().any(|a| a.has_free_dynamic(depth))
            }
        }
    }

    /// Classifies whether this evidence node is fully static, a dynamic parameter, or parameterized.
    #[must_use]
    pub fn mode(&self) -> EvidenceMode {
        match self {
            Self::Given(_) | Self::Opened { .. } | Self::Field(_) => EvidenceMode::Dynamic,
            Self::Value { .. } | Self::Primitive { .. } | Self::Site { .. } => EvidenceMode::Static,
            Self::Instance { args, .. } | Self::Structural { fields: args, .. } => {
                if args.iter().all(|a| a.mode() == EvidenceMode::Static) {
                    EvidenceMode::Static
                } else {
                    EvidenceMode::Parameterized
                }
            }
            Self::StructuralRecord { fields, .. } => {
                if fields
                    .iter()
                    .all(|(_, field)| field.mode() == EvidenceMode::Static)
                {
                    EvidenceMode::Static
                } else {
                    EvidenceMode::Parameterized
                }
            }
            Self::Super { dict, .. } => match dict.mode() {
                EvidenceMode::Static => EvidenceMode::Static,
                EvidenceMode::Dynamic | EvidenceMode::Parameterized => EvidenceMode::Parameterized,
            },
            Self::Lambda { arity, body } => {
                if body.has_free_dynamic(*arity) {
                    EvidenceMode::Parameterized
                } else {
                    EvidenceMode::Static
                }
            }
            Self::Apply { func, args } => {
                if func.mode() == EvidenceMode::Static
                    && args.iter().all(|a| a.mode() == EvidenceMode::Static)
                {
                    EvidenceMode::Static
                } else {
                    EvidenceMode::Parameterized
                }
            }
        }
    }

    /// Returns `true` when the entire evidence tree contains no dynamic dictionary parameters.
    #[must_use]
    pub fn is_fully_static(&self) -> bool {
        self.mode() == EvidenceMode::Static
    }

    /// Returns `true` when the root node is itself a dynamic runtime dictionary parameter.
    #[must_use]
    pub fn is_dynamic_parameter(&self) -> bool {
        self.mode() == EvidenceMode::Dynamic
    }

    /// Extracts the [`DynamicDictRef`] if this node is a direct dynamic dictionary parameter.
    #[must_use]
    pub fn dynamic_ref(&self) -> Option<DynamicDictRef> {
        match self {
            Self::Given(idx) => Some(DynamicDictRef::Given(*idx)),
            Self::Field(idx) => Some(DynamicDictRef::Field(*idx)),
            Self::Opened { binder, field } => Some(DynamicDictRef::Opened {
                binder: *binder,
                field: field.clone(),
            }),
            _ => None,
        }
    }
}

/// Level 2 identity: framed canonical D04 CBOR and [`EvidenceHash`] for declaration/lookup evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalEvidence {
    pub(super) bytes: Vec<u8>,
    pub(super) hash: EvidenceHash,
    pub(super) node: CanonicalEvidenceNode,
}

impl CanonicalEvidence {
    /// Decodes and validates framed `"flick:evidence:v1"` bytes under strict D04 CBOR rules.
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the frame, canonical CBOR rules, UTF-16 ordering, or semantic
    /// invariants fail.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        decode::decode_evidence(bytes, limits)
    }

    /// Framed deterministic CBOR (`["flick:evidence:v1", 1, node]`).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Typed [`EvidenceHash`] address derived from these canonical bytes.
    #[must_use]
    pub const fn hash(&self) -> EvidenceHash {
        self.hash
    }

    /// Decoded canonical evidence tree.
    #[must_use]
    pub fn node(&self) -> &CanonicalEvidenceNode {
        &self.node
    }

    /// Static vs dynamic classification of this evidence tree.
    #[must_use]
    pub fn mode(&self) -> EvidenceMode {
        self.node.mode()
    }

    /// Returns `true` when no dynamic dictionary parameter appears anywhere in this evidence tree.
    #[must_use]
    pub fn is_fully_static(&self) -> bool {
        self.node.is_fully_static()
    }

    /// Returns `true` when the root is a dynamic runtime dictionary parameter.
    #[must_use]
    pub fn is_dynamic_parameter(&self) -> bool {
        self.node.is_dynamic_parameter()
    }

    /// Extracts the direct [`DynamicDictRef`] when this evidence is a dynamic parameter.
    #[must_use]
    pub fn dynamic_ref(&self) -> Option<DynamicDictRef> {
        self.node.dynamic_ref()
    }
}
