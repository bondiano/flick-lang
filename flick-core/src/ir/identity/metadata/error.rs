//! Error type for source-metadata validation, remapping, and canonical CBOR framing.

use std::error::Error;
use std::fmt;

use crate::ir::identity::address::AddressError;
use crate::ir::identity::cbor::{CborError, FrameError};

/// Why a source-metadata value, path, action key, or canonical CBOR frame was rejected.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MetadataError {
    /// Canonical CBOR frame decoding failed.
    Frame(FrameError),
    /// Canonical CBOR encoding or semantic value validation failed.
    Cbor(CborError),
    /// A nested typed address had an invalid header or unexpected domain.
    Address(AddressError),
    /// A source path was empty, absolute, non-normalized, or escaped its root.
    InvalidRelativePath(String),
    /// A checkout file path was not inside the provided checkout root.
    PathOutsideRoot,
    /// A half-open UTF-8 byte range had `start > end`.
    InvalidByteRange { start: u32, end: u32 },
    /// A decoded payload or field violated the v1 source-metadata contract.
    InvalidStructure(&'static str),
    /// A canonical collection was unsorted or contained duplicate entries on the wire.
    NonCanonicalOrder(&'static str),
    /// A non-semantic `SourceHash` was supplied where only semantic inputs are permitted.
    NonSemanticInput { domain: u8 },
}

impl fmt::Display for MetadataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Frame(err) => write!(f, "source metadata frame error: {err}"),
            Self::Cbor(err) => write!(f, "source metadata CBOR error: {err}"),
            Self::Address(err) => write!(f, "source metadata address error: {err}"),
            Self::InvalidRelativePath(path) => {
                write!(f, "invalid logical relative source path `{path}`")
            }
            Self::PathOutsideRoot => f.write_str("source path is outside the checkout root"),
            Self::InvalidByteRange { start, end } => {
                write!(f, "invalid byte range {start}..{end}")
            }
            Self::InvalidStructure(msg) => f.write_str(msg),
            Self::NonCanonicalOrder(field) => {
                write!(f, "non-canonical ordering or duplicate entry in `{field}`")
            }
            Self::NonSemanticInput { domain } => {
                write!(
                    f,
                    "non-semantic address domain {domain} is forbidden in semantic-only inputs"
                )
            }
        }
    }
}

impl Error for MetadataError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Frame(err) => Some(err),
            Self::Cbor(err) => Some(err),
            Self::Address(err) => Some(err),
            _ => None,
        }
    }
}

impl From<FrameError> for MetadataError {
    fn from(err: FrameError) -> Self {
        Self::Frame(err)
    }
}

impl From<CborError> for MetadataError {
    fn from(err: CborError) -> Self {
        Self::Cbor(err)
    }
}

impl From<AddressError> for MetadataError {
    fn from(err: AddressError) -> Self {
        Self::Address(err)
    }
}
