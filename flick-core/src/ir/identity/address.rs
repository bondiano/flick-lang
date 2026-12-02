//! Typed compiler addresses and their v1 wire envelope.
use std::error::Error;
use std::fmt;

use serde::{Serialize, Serializer};

const PROTOCOL: u8 = 1;
const BLAKE3_256: u8 = 1;

/// Why an address could not be decoded at a typed boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AddressError {
    Length(usize),
    Protocol(u8),
    Algorithm(u8),
    Domain { expected: u8, found: u8 },
    Schema(u8),
}

impl fmt::Display for AddressError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Length(n) => write!(f, "expected a 36-byte address, received {n} bytes"),
            Self::Protocol(v) => write!(f, "unsupported address protocol {v}"),
            Self::Algorithm(v) => write!(f, "unsupported hash algorithm {v}"),
            Self::Domain { expected, found } => {
                write!(f, "expected domain {expected}, received {found}")
            }
            Self::Schema(v) => write!(f, "unsupported address schema {v}"),
        }
    }
}

impl Error for AddressError {}

fn decode(wire: &[u8], expected: u8, schema: u8) -> Result<[u8; 32], AddressError> {
    let Some((header, digest)) = wire.split_first_chunk::<4>() else {
        return Err(AddressError::Length(wire.len()));
    };
    let digest = digest
        .try_into()
        .map_err(|_| AddressError::Length(wire.len()))?;
    match *header {
        [protocol, _, _, _] if protocol != PROTOCOL => Err(AddressError::Protocol(protocol)),
        [_, algo, _, _] if algo != BLAKE3_256 => Err(AddressError::Algorithm(algo)),
        [_, _, found, _] if found != expected => Err(AddressError::Domain { expected, found }),
        [_, _, _, found] if found != schema => Err(AddressError::Schema(found)),
        _ => Ok(digest),
    }
}

// Serde slices normally encode as arrays of integers. This protocol calls for
// a CBOR byte string and can stream the caller's bytes straight to the hasher.
struct Bytes<'a>(&'a [u8]);

impl Serialize for Bytes<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(self.0)
    }
}

fn hash_payload(domain: &str, schema: u8, payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    ciborium::into_writer(&(domain, schema, Bytes(payload)), &mut hasher)
        .expect("fixed CBOR fields written to an infallible hash sink");
    *hasher.finalize().as_bytes()
}

macro_rules! constructor {
    (bytes) => {
        /// Hashes the canonical payload bytes supplied by this domain's producer.
        pub fn from_payload(payload: &[u8]) -> Self {
            Self(hash_payload(Self::DOMAIN, Self::SCHEMA, payload))
        }
    };
    (structured) => {
        // The body and group encoders own their original structured CBOR payload.
        pub(super) fn from_frame(bytes: &[u8]) -> Self {
            Self(*blake3::hash(bytes).as_bytes())
        }
    };
}

macro_rules! addresses {
    ($( $(#[$doc:meta])* $name:ident = $tag:literal, $domain:literal, $schema:literal, $shape:ident; )+) => {
        $(
            $(#[$doc])*
            #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
            pub struct $name([u8; 32]);

            impl $name {
                pub(super) const DOMAIN: &'static str = concat!("flick:", $domain, ":v", stringify!($schema));
                pub(super) const SCHEMA: u8 = $schema;

                constructor!($shape);

                /// Digest in standard BLAKE3 byte order.
                pub fn as_bytes(&self) -> &[u8; 32] {
                    &self.0
                }

                /// Encodes the protocol, algorithm, domain, schema and digest.
                pub fn to_wire(self) -> [u8; 36] {
                    let mut wire = [0; 36];
                    wire[..4].copy_from_slice(&[PROTOCOL, BLAKE3_256, $tag, Self::SCHEMA]);
                    wire[4..].copy_from_slice(&self.0);
                    wire
                }

                /// Decodes an exact v1 address of this domain. A store must also verify the content.
                pub fn from_wire(wire: &[u8]) -> Result<Self, AddressError> {
                    decode(wire, $tag, Self::SCHEMA).map(Self)
                }
            }
        )+
    };
}

addresses! {
    /// Exact source file contents.
    SourceHash = 1, "source", 1, bytes;
    /// Canonical semantic type.
    TypeHash = 2, "type", 1, bytes;
    /// Observable checked declaration contract.
    InterfaceHash = 3, "interface", 1, bytes;
    /// Canonical local executable body.
    BodyHash = 4, "body", 1, structured;
    /// Closed executable code group.
    CodeHash = 5, "code-group", 1, structured;
    /// Resolved instance and its implementation.
    InstanceHash = 6, "instance", 1, bytes;
    /// Selected constraint evidence.
    EvidenceHash = 7, "evidence", 1, bytes;
    /// Result of a semantic analysis.
    FactHash = 8, "fact", 1, bytes;
    /// Checked proof object.
    ProofHash = 9, "proof", 1, bytes;
    /// Concrete representation contract.
    LayoutHash = 10, "layout", 1, bytes;
    /// Request for a compatible specialization.
    SpecializationKey = 11, "specialization", 1, bytes;
    /// Logical query request whose result may vary with the observed inputs.
    QueryKey = 12, "query", 1, bytes;
    /// Fully specified compilation action.
    ActionKey = 13, "action", 1, bytes;
    /// Bytes of a resulting artifact.
    ArtifactHash = 14, "artifact", 1, bytes;
    /// Immutable snapshot manifest.
    ManifestHash = 15, "manifest", 1, bytes;
}
