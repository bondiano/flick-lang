//! Error type for [`SemanticSidecar`](super::SemanticSidecar) construction, canonical CBOR
//! encoding/decoding, and strict cross-validation against [`flick_ir::Program`].

use std::error::Error;
use std::fmt;

use super::model::{ItemRef, NodeRef, TypeDeclRef};
use crate::ir::identity::address::AddressError;
use crate::ir::identity::cbor::{CborError, FrameError};
use crate::ir::identity::evidence::InstanceId;
use crate::ir::identity::logical::DefId;
use crate::ir::identity::metadata::{MetadataError, NodePath};
use crate::ir::identity::types::NonCanonical;

/// Why a [`SemanticSidecar`](super::SemanticSidecar) could not be constructed, decoded, or
/// validated against a [`flick_ir::Program`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SidecarError {
    /// Canonical CBOR frame decoding failed (bad domain, unknown schema, or non-canonical CBOR).
    Frame(FrameError),
    /// Canonical CBOR encoding or semantic value validation failed.
    Cbor(CborError),
    /// A nested 36-byte typed address envelope failed validation.
    Address(AddressError),
    /// Source metadata extraction, encoding, or decoding failed.
    Metadata(MetadataError),
    /// A checked type, contract, or dictionary evidence node was non-canonical.
    NonCanonical(NonCanonical),
    /// Sidecar envelope carried an unsupported protocol version.
    UnsupportedProtocol { expected: u8, found: u8 },
    /// Sidecar envelope or a sub-projection carried a mixed or unknown schema version.
    MixedSchema {
        section: &'static str,
        expected: u8,
        found: u8,
    },
    /// Sidecar `ir_version` does not match `Program.ir_version`.
    IrVersionMismatch { program: String, sidecar: String },
    /// Decoded payload shape violated the v1 sidecar wire contract.
    InvalidStructure(&'static str),
    /// A canonical collection was unsorted or contained duplicate entries on the wire.
    NonCanonicalOrder(&'static str),
    /// A module index or name does not exist in the linked `Program`.
    DanglingModuleRef {
        module_index: u32,
        module_name: String,
    },
    /// An [`ItemRef`] does not resolve to a matching `Item` in `Program`.
    DanglingItemRef(ItemRef),
    /// A [`TypeDeclRef`] does not resolve to a matching `TypeDecl` in `Program`.
    DanglingTypeDeclRef(TypeDeclRef),
    /// A [`NodeRef`] does not resolve to a valid `Expr` in `Program`.
    DanglingNodeRef(Box<NodeRef>),
    /// A `SourceMetadata` [`NodePath`] does not resolve to a valid `Expr` in `Program`.
    DanglingNodePath(Box<NodePath>),
    /// A logical [`DefId`] does not correspond to a declaration in `Program` or module provenance.
    DanglingDefId(Box<DefId>),
    /// A logical [`InstanceId`] does not correspond to an instance in `Program` or module provenance.
    DanglingInstanceId(Box<InstanceId>),
    /// A derived hash or semantic fact contradicted the canonical payload or linked `Program`.
    ContradictoryFact { kind: &'static str, detail: String },
}

impl fmt::Display for SidecarError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Frame(err) => write!(f, "sidecar frame error: {err}"),
            Self::Cbor(err) => write!(f, "sidecar CBOR error: {err}"),
            Self::Address(err) => write!(f, "sidecar address error: {err}"),
            Self::Metadata(err) => write!(f, "sidecar metadata error: {err}"),
            Self::NonCanonical(err) => write!(f, "non-canonical sidecar semantic fact: {err}"),
            Self::UnsupportedProtocol { expected, found } => {
                write!(
                    f,
                    "unsupported sidecar protocol {found} (expected {expected})"
                )
            }
            Self::MixedSchema {
                section,
                expected,
                found,
            } => write!(
                f,
                "mixed or unsupported schema {found} in sidecar section `{section}` (expected {expected})"
            ),
            Self::IrVersionMismatch { program, sidecar } => write!(
                f,
                "sidecar IR version `{sidecar}` does not match program IR version `{program}`"
            ),
            Self::InvalidStructure(msg) => f.write_str(msg),
            Self::NonCanonicalOrder(field) => {
                write!(f, "non-canonical ordering or duplicate entry in `{field}`")
            }
            Self::DanglingModuleRef {
                module_index,
                module_name,
            } => write!(
                f,
                "dangling module reference #{module_index} (`{module_name}`)"
            ),
            Self::DanglingItemRef(item) => write!(
                f,
                "dangling item reference module={} item={}",
                item.module_index, item.item_index
            ),
            Self::DanglingTypeDeclRef(td) => write!(
                f,
                "dangling type declaration reference module={} type={}",
                td.module_index, td.type_index
            ),
            Self::DanglingNodeRef(node) => write!(
                f,
                "dangling node reference module={} item={} steps={:?}",
                node.item.module_index, node.item.item_index, node.steps
            ),
            Self::DanglingNodePath(path) => write!(
                f,
                "dangling metadata node path for `{}.{}` steps={:?}",
                path.owner.entity().module,
                path.owner.entity().name,
                path.steps
            ),
            Self::DanglingDefId(def) => write!(
                f,
                "dangling definition identity `{}.{}`",
                def.entity().module,
                def.entity().name
            ),
            Self::DanglingInstanceId(inst) => {
                write!(f, "dangling instance identity `{}`", inst.name)
            }
            Self::ContradictoryFact { kind, detail } => {
                write!(f, "contradictory derived {kind}: {detail}")
            }
        }
    }
}

impl Error for SidecarError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Frame(err) => Some(err),
            Self::Cbor(err) => Some(err),
            Self::Address(err) => Some(err),
            Self::Metadata(err) => Some(err),
            Self::NonCanonical(err) => Some(err),
            _ => None,
        }
    }
}

impl From<FrameError> for SidecarError {
    fn from(err: FrameError) -> Self {
        Self::Frame(err)
    }
}

impl From<CborError> for SidecarError {
    fn from(err: CborError) -> Self {
        Self::Cbor(err)
    }
}

impl From<AddressError> for SidecarError {
    fn from(err: AddressError) -> Self {
        Self::Address(err)
    }
}

impl From<MetadataError> for SidecarError {
    fn from(err: MetadataError) -> Self {
        Self::Metadata(err)
    }
}

impl From<NonCanonical> for SidecarError {
    fn from(err: NonCanonical) -> Self {
        Self::NonCanonical(err)
    }
}
