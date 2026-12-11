//! Resource ceilings and error types for canonical CBOR encoding and decoding.

use std::error::Error;
use std::fmt;

use super::value::CborValue;
use crate::ir::identity::address::AddressError;

/// Resource ceilings enforced during canonical CBOR decoding before allocation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DecodeLimits {
    /// Maximum total input length in bytes.
    pub max_bytes: usize,
    /// Maximum nesting depth of containers (arrays and maps). A scalar at root
    /// has depth 0; an array of scalars has depth 1.
    pub max_depth: usize,
    /// Maximum total number of CBOR data items decoded (each container, scalar,
    /// map key, and map value counts as one item).
    pub max_items: usize,
}

impl DecodeLimits {
    /// Default ceilings for canonical semantic objects (16 MiB, depth 64, 1,000,000 items).
    pub const DEFAULT: Self = Self {
        max_bytes: 16 * 1024 * 1024,
        max_depth: 64,
        max_items: 1_000_000,
    };
}

impl Default for DecodeLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Which resource ceiling was exceeded while decoding canonical CBOR.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LimitKind {
    /// Input size or declared byte/text string length exceeded `max_bytes`.
    Bytes { limit: usize, actual: u64 },
    /// Container nesting depth exceeded `max_depth`.
    Depth { limit: usize },
    /// Total or declared item count exceeded `max_items`.
    Items { limit: usize },
}

impl fmt::Display for LimitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Bytes { limit, actual } => {
                write!(f, "byte limit {limit} exceeded (needed {actual})")
            }
            Self::Depth { limit } => write!(f, "nesting depth limit {limit} exceeded"),
            Self::Items { limit } => write!(f, "item count limit {limit} exceeded"),
        }
    }
}

/// Errors produced when encoding, decoding, or validating canonical CBOR values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CborError {
    /// Input or declared container/string length exceeded a [`DecodeLimits`] ceiling.
    LimitExceeded(LimitKind),
    /// An integer or length head did not use its shortest RFC 8949 §4.2.1 encoding.
    NonCanonicalHead {
        offset: usize,
        additional_info: u8,
        value: u64,
    },
    /// An indefinite-length item or break stop code (`ai = 31`) was encountered.
    IndefiniteLength { offset: usize },
    /// A reserved additional-info value (`28..=30`, or `31` on non-container heads) was encountered.
    InvalidAdditionalInfo { offset: usize, additional_info: u8 },
    /// A CBOR item forbidden by D04 (raw CBOR float, semantic tag, or unsupported simple value).
    UnsupportedItem {
        offset: usize,
        major: u8,
        additional_info: u8,
    },
    /// A text string contained bytes that are not valid UTF-8.
    InvalidUtf8 { offset: usize },
    /// A map contained duplicate canonical keys.
    DuplicateKey,
    /// Map keys were not in strictly ascending RFC 8949 §4.2.1 bytewise order.
    UnsortedMapKey { offset: usize },
    /// The input ended before the current item was complete.
    UnexpectedEof,
    /// Valid canonical CBOR was followed by unconsumed trailing bytes.
    TrailingBytes { offset: usize, trailing: usize },
    /// A domain-typed semantic value or frame header violated canonical encoding rules.
    InvalidSemanticValue(&'static str),
    /// A nested typed semantic reference failed address validation.
    InvalidReference(AddressError),
}

impl fmt::Display for CborError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LimitExceeded(kind) => write!(f, "canonical CBOR limit exceeded: {kind}"),
            Self::NonCanonicalHead {
                offset,
                additional_info,
                value,
            } => write!(
                f,
                "non-minimal CBOR head at byte {offset} (ai={additional_info}, value={value})"
            ),
            Self::IndefiniteLength { offset } => {
                write!(f, "indefinite-length CBOR item at byte {offset}")
            }
            Self::InvalidAdditionalInfo {
                offset,
                additional_info,
            } => write!(
                f,
                "reserved CBOR additional info {additional_info} at byte {offset}"
            ),
            Self::UnsupportedItem {
                offset,
                major,
                additional_info,
            } => write!(
                f,
                "unsupported CBOR item at byte {offset} (major={major}, ai={additional_info})"
            ),
            Self::InvalidUtf8 { offset } => {
                write!(f, "invalid UTF-8 in CBOR text string at byte {offset}")
            }
            Self::DuplicateKey => f.write_str("duplicate canonical CBOR map key"),
            Self::UnsortedMapKey { offset } => {
                write!(f, "out-of-order canonical CBOR map key at byte {offset}")
            }
            Self::UnexpectedEof => f.write_str("unexpected end of CBOR input"),
            Self::TrailingBytes { offset, trailing } => {
                write!(
                    f,
                    "{trailing} trailing byte(s) after CBOR item at byte {offset}"
                )
            }
            Self::InvalidSemanticValue(msg) => f.write_str(msg),
            Self::InvalidReference(err) => write!(f, "invalid semantic reference: {err}"),
        }
    }
}

impl Error for CborError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidReference(err) => Some(err),
            _ => None,
        }
    }
}

impl From<AddressError> for CborError {
    fn from(err: AddressError) -> Self {
        Self::InvalidReference(err)
    }
}

/// Errors returned when decoding and validating a framed semantic object `[domain, schema, payload]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameError {
    /// Underlying canonical CBOR decoding failed.
    Cbor(CborError),
    /// The top-level CBOR item was not a valid 3-element frame `[non-empty text, uint, payload]`.
    InvalidStructure,
    /// The frame carried a domain string other than the expected domain.
    UnknownDomain { expected: String, found: String },
    /// The frame carried `schema == 0` or a schema version greater than `max_supported`.
    UnknownSchema {
        domain: String,
        found: u64,
        max_supported: u8,
    },
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cbor(err) => write!(f, "canonical CBOR frame decode error: {err}"),
            Self::InvalidStructure => {
                f.write_str("expected canonical frame array [domain, schema, payload]")
            }
            Self::UnknownDomain { expected, found } => {
                write!(f, "expected frame domain `{expected}`, found `{found}`")
            }
            Self::UnknownSchema {
                domain,
                found,
                max_supported,
            } => write!(
                f,
                "unsupported schema {found} for domain `{domain}` (max supported: {max_supported})"
            ),
        }
    }
}

impl Error for FrameError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Cbor(err) => Some(err),
            _ => None,
        }
    }
}

impl From<CborError> for FrameError {
    fn from(err: CborError) -> Self {
        Self::Cbor(err)
    }
}

/// A validated canonical CBOR semantic frame `[domain, schema, payload]`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct DecodedFrame {
    pub domain: String,
    pub schema: u8,
    pub payload: CborValue,
}
