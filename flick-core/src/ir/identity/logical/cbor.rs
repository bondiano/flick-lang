//! Deterministic D04 canonical CBOR codecs and address digests for logical identities.
use super::{DefId, ModuleId, ModuleIdentity, TypeId};
use crate::iface::{Decl, Entity, Namespace};
use crate::ir::identity::address::{QueryKey, TypeHash};
use crate::ir::identity::cbor::{
    CborError, CborValue, DecodeLimits, FrameError, decode_frame, encode_canonical, encode_frame,
};

const TAG_SOURCE: u64 = 0;
const TAG_APPLICATION: u64 = 1;

impl ModuleId {
    /// Encodes this [`ModuleId`] as an unframed canonical [`CborValue`]: `[package, name]`.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the package origin is empty or looks like
    /// a filesystem path, or if the module name is not a valid qualified module path.
    pub fn to_cbor(&self) -> Result<CborValue, CborError> {
        if !self.is_resolved() {
            return Err(CborError::InvalidSemanticValue(
                "ModuleId requires a logical package origin and valid module name",
            ));
        }
        Ok(CborValue::Array(vec![
            CborValue::Text(self.package.clone()),
            CborValue::Text(self.name.clone()),
        ]))
    }

    /// Decodes and validates a [`ModuleId`] from its unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the shape or logical-origin invariants fail.
    pub fn from_cbor(value: &CborValue) -> Result<Self, CborError> {
        let CborValue::Array(items) = value else {
            return Err(CborError::InvalidSemanticValue(
                "expected ModuleId array [package, name]",
            ));
        };
        let [CborValue::Text(package), CborValue::Text(name)] = items.as_slice() else {
            return Err(CborError::InvalidSemanticValue(
                "expected ModuleId array [package, name]",
            ));
        };
        Self::try_new(package.clone(), name.clone()).ok_or(CborError::InvalidSemanticValue(
            "ModuleId requires a logical package origin and valid module name",
        ))
    }

    /// Encodes this [`ModuleId`] as framed canonical CBOR `["flick:module-id:v1", 1, [package, name]]`.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if this [`ModuleId`] is not resolved.
    pub fn to_cbor_bytes(&self) -> Result<Vec<u8>, CborError> {
        encode_frame(Self::DOMAIN, Self::SCHEMA, &self.to_cbor()?)
    }

    /// Decodes and validates a framed canonical CBOR [`ModuleId`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the CBOR is non-canonical, the frame header does not match,
    /// or the payload violates [`ModuleId`] invariants.
    pub fn from_cbor_bytes(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        let frame = decode_frame(bytes, Self::DOMAIN, Self::SCHEMA, limits)?;
        Ok(Self::from_cbor(&frame.payload)?)
    }

    /// Computes the BLAKE3-256 digest of this [`ModuleId`]'s framed canonical CBOR encoding.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if this [`ModuleId`] is not resolved.
    pub fn digest(&self) -> Result<[u8; 32], CborError> {
        Ok(*blake3::hash(&self.to_cbor_bytes()?).as_bytes())
    }
}

impl ModuleIdentity {
    /// Encodes this [`ModuleIdentity`] as an unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if any contained [`ModuleId`] is unresolved.
    pub fn to_cbor(&self) -> Result<CborValue, CborError> {
        match self {
            Self::Source(id) => Ok(CborValue::Array(vec![
                CborValue::Unsigned(TAG_SOURCE),
                id.to_cbor()?,
            ])),
            Self::Application { template, site } => Ok(CborValue::Array(vec![
                CborValue::Unsigned(TAG_APPLICATION),
                template.to_cbor()?,
                site.to_cbor()?,
            ])),
        }
    }

    /// Decodes and validates a [`ModuleIdentity`] from its unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the variant tag or embedded [`ModuleId`] is invalid.
    pub fn from_cbor(value: &CborValue) -> Result<Self, CborError> {
        let CborValue::Array(items) = value else {
            return Err(CborError::InvalidSemanticValue(
                "expected tagged ModuleIdentity array",
            ));
        };
        match items.as_slice() {
            [CborValue::Unsigned(TAG_SOURCE), id] => Ok(Self::Source(ModuleId::from_cbor(id)?)),
            [CborValue::Unsigned(TAG_APPLICATION), template, site] => Ok(Self::Application {
                template: ModuleId::from_cbor(template)?,
                site: ModuleId::from_cbor(site)?,
            }),
            _ => Err(CborError::InvalidSemanticValue(
                "invalid ModuleIdentity variant tag or arity",
            )),
        }
    }

    /// Encodes this [`ModuleIdentity`] as framed canonical CBOR.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if any contained [`ModuleId`] is unresolved.
    pub fn to_cbor_bytes(&self) -> Result<Vec<u8>, CborError> {
        encode_frame(Self::DOMAIN, Self::SCHEMA, &self.to_cbor()?)
    }

    /// Decodes and validates a framed canonical CBOR [`ModuleIdentity`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the frame or payload is non-canonical or invalid.
    pub fn from_cbor_bytes(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        let frame = decode_frame(bytes, Self::DOMAIN, Self::SCHEMA, limits)?;
        Ok(Self::from_cbor(&frame.payload)?)
    }

    /// Computes the BLAKE3-256 digest of this [`ModuleIdentity`]'s framed canonical CBOR encoding.
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if any contained [`ModuleId`] is unresolved.
    pub fn digest(&self) -> Result<[u8; 32], CborError> {
        Ok(*blake3::hash(&self.to_cbor_bytes()?).as_bytes())
    }
}

impl DefId {
    /// Encodes this [`DefId`] as an unframed canonical [`CborValue`]:
    /// `[origin, module, namespace_tag, name, decl_tag, application_or_null]`.
    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        let application = match self.application() {
            Some(site) => CborValue::Array(vec![
                CborValue::Text(site.package.clone()),
                CborValue::Text(site.name.clone()),
            ]),
            None => CborValue::Null,
        };
        CborValue::Array(vec![
            CborValue::Text(self.origin().to_owned()),
            CborValue::Text(self.entity().module.clone()),
            CborValue::Unsigned(namespace_tag(self.entity().namespace)),
            CborValue::Text(self.entity().name.clone()),
            CborValue::Unsigned(decl_tag(self.declaration())),
            application,
        ])
    }

    /// Decodes and validates a [`DefId`] from its unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the structure, enum tags, or logical
    /// provenance invariants fail.
    pub fn from_cbor(value: &CborValue) -> Result<Self, CborError> {
        let CborValue::Array(items) = value else {
            return Err(CborError::InvalidSemanticValue(
                "expected DefId array [origin, module, namespace, name, decl, application]",
            ));
        };
        let [
            CborValue::Text(origin),
            CborValue::Text(module),
            CborValue::Unsigned(ns_tag),
            CborValue::Text(name),
            CborValue::Unsigned(d_tag),
            app_val,
        ] = items.as_slice()
        else {
            return Err(CborError::InvalidSemanticValue(
                "expected DefId array [origin, module, namespace, name, decl, application]",
            ));
        };
        let namespace = decode_namespace(*ns_tag)?;
        let declaration = decode_decl(*d_tag)?;
        let application = if app_val.is_null() {
            None
        } else {
            Some(ModuleId::from_cbor(app_val)?)
        };
        let entity = Entity {
            module: module.clone(),
            namespace,
            name: name.clone(),
        };
        Self::try_new(origin.clone(), entity, declaration, application).ok_or(
            CborError::InvalidSemanticValue(
                "DefId requires logical package origin, valid module name, and non-empty name",
            ),
        )
    }

    /// Encodes this [`DefId`] as framed canonical CBOR `["flick:def-id:v1", 1, payload]`.
    #[must_use]
    pub fn to_cbor_bytes(&self) -> Vec<u8> {
        encode_frame(Self::DOMAIN, Self::SCHEMA, &self.to_cbor())
            .expect("DefId uses a valid non-empty domain and schema >= 1")
    }

    /// Decodes and validates a framed canonical CBOR [`DefId`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the CBOR is non-canonical, the frame header does not match,
    /// or the payload violates [`DefId`] invariants.
    pub fn from_cbor_bytes(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        let frame = decode_frame(bytes, Self::DOMAIN, Self::SCHEMA, limits)?;
        Ok(Self::from_cbor(&frame.payload)?)
    }

    /// Computes the BLAKE3-256 digest of this [`DefId`]'s framed canonical CBOR encoding.
    #[must_use]
    pub fn digest(&self) -> [u8; 32] {
        *blake3::hash(&self.to_cbor_bytes()).as_bytes()
    }

    /// Derives a typed [`QueryKey`] scoped to `query` and this [`DefId`].
    #[must_use]
    pub fn query_key(&self, query: &str) -> QueryKey {
        let payload = encode_canonical(&CborValue::Array(vec![
            CborValue::Text(query.to_owned()),
            self.to_cbor(),
        ]));
        QueryKey::from_payload(&payload)
    }
}

impl TypeId {
    /// Encodes this [`TypeId`] as an unframed canonical [`CborValue`].
    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        self.definition().to_cbor()
    }

    /// Decodes and validates a nominal [`TypeId`] from its unframed canonical [`CborValue`].
    ///
    /// # Errors
    ///
    /// Returns [`CborError::InvalidSemanticValue`] if the payload is not a valid nominal type [`DefId`].
    pub fn from_cbor(value: &CborValue) -> Result<Self, CborError> {
        let def = DefId::from_cbor(value)?;
        Self::from_definition(def).ok_or(CborError::InvalidSemanticValue(
            "TypeId requires Namespace::Type and a nominal declaration kind",
        ))
    }

    /// Encodes this [`TypeId`] as framed canonical CBOR `["flick:type-id:v1", 1, payload]`.
    #[must_use]
    pub fn to_cbor_bytes(&self) -> Vec<u8> {
        encode_frame(Self::DOMAIN, Self::SCHEMA, &self.to_cbor())
            .expect("TypeId uses a valid non-empty domain and schema >= 1")
    }

    /// Decodes and validates a framed canonical CBOR [`TypeId`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the CBOR is non-canonical, the frame header does not match,
    /// or the payload does not denote a nominal type.
    pub fn from_cbor_bytes(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        let frame = decode_frame(bytes, Self::DOMAIN, Self::SCHEMA, limits)?;
        Ok(Self::from_cbor(&frame.payload)?)
    }

    /// Computes the BLAKE3-256 digest of this [`TypeId`]'s framed canonical CBOR encoding.
    #[must_use]
    pub fn digest(&self) -> [u8; 32] {
        *blake3::hash(&self.to_cbor_bytes()).as_bytes()
    }

    /// Derives a typed [`TypeHash`] address from this nominal [`TypeId`]'s canonical encoding.
    #[must_use]
    pub fn type_hash(&self) -> TypeHash {
        TypeHash::from_payload(&self.to_cbor_bytes())
    }

    /// Derives a typed [`QueryKey`] scoped to `query` and this [`TypeId`].
    #[must_use]
    pub fn query_key(&self, query: &str) -> QueryKey {
        self.definition().query_key(query)
    }
}

pub(in crate::ir::identity) const fn namespace_tag(namespace: Namespace) -> u64 {
    match namespace {
        Namespace::Value => 0,
        Namespace::Type => 1,
        Namespace::Constructor => 2,
    }
}

const fn decode_namespace(tag: u64) -> Result<Namespace, CborError> {
    match tag {
        0 => Ok(Namespace::Value),
        1 => Ok(Namespace::Type),
        2 => Ok(Namespace::Constructor),
        _ => Err(CborError::InvalidSemanticValue("unknown Namespace tag")),
    }
}

pub(in crate::ir::identity) const fn decl_tag(decl: Decl) -> u64 {
    match decl {
        Decl::Let => 0,
        Decl::Foreign => 1,
        Decl::Blocked => 2,
        Decl::Method => 3,
        Decl::Adt => 4,
        Decl::Alias => 5,
        Decl::Opaque => 6,
        Decl::Abstract => 7,
        Decl::ModuleType => 8,
        Decl::Error => 9,
        Decl::Kind => 10,
        Decl::KindMember => 11,
        Decl::TypeLet => 12,
        Decl::Service => 13,
        Decl::Class => 14,
        Decl::Constructor => 15,
    }
}

const fn decode_decl(tag: u64) -> Result<Decl, CborError> {
    match tag {
        0 => Ok(Decl::Let),
        1 => Ok(Decl::Foreign),
        2 => Ok(Decl::Blocked),
        3 => Ok(Decl::Method),
        4 => Ok(Decl::Adt),
        5 => Ok(Decl::Alias),
        6 => Ok(Decl::Opaque),
        7 => Ok(Decl::Abstract),
        8 => Ok(Decl::ModuleType),
        9 => Ok(Decl::Error),
        10 => Ok(Decl::Kind),
        11 => Ok(Decl::KindMember),
        12 => Ok(Decl::TypeLet),
        13 => Ok(Decl::Service),
        14 => Ok(Decl::Class),
        15 => Ok(Decl::Constructor),
        _ => Err(CborError::InvalidSemanticValue("unknown Decl tag")),
    }
}
