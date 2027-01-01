//! Typed compiler addresses and their v1 wire envelope.
use std::error::Error;
use std::fmt;

use super::cbor;

const PROTOCOL: u8 = 1;
const BLAKE3_256: u8 = 1;

/// Why an address could not be decoded at a typed boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AddressError {
    Length(usize),
    Protocol(u8),
    Algorithm(u8),
    Domain { expected: u8, found: u8 },
    UnknownDomain(u8),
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
            Self::UnknownDomain(v) => write!(f, "unsupported address domain {v}"),
            Self::Schema(v) => write!(f, "unsupported address schema {v}"),
        }
    }
}

impl Error for AddressError {}

/// A validated typed content address for embedding inside canonical CBOR objects.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SemanticRef {
    protocol: u8,
    algorithm: u8,
    domain: u8,
    schema: u8,
    digest: [u8; 32],
}

impl SemanticRef {
    /// Decodes and validates any known v1 36-byte wire address.
    pub fn from_wire(wire: &[u8]) -> Result<Self, AddressError> {
        let (header, digest) = split_wire(wire)?;
        let [protocol, algorithm, domain, schema] = header;
        if protocol != PROTOCOL {
            return Err(AddressError::Protocol(protocol));
        }
        if algorithm != BLAKE3_256 {
            return Err(AddressError::Algorithm(algorithm));
        }
        let expected_schema = domain_schema(domain).ok_or(AddressError::UnknownDomain(domain))?;
        if schema != expected_schema {
            return Err(AddressError::Schema(schema));
        }
        Ok(Self {
            protocol,
            algorithm,
            domain,
            schema,
            digest,
        })
    }

    /// Decodes and validates a 36-byte wire address for a specific expected domain tag.
    pub fn from_wire_for(wire: &[u8], expected_domain: u8) -> Result<Self, AddressError> {
        let expected_schema =
            domain_schema(expected_domain).ok_or(AddressError::UnknownDomain(expected_domain))?;
        let digest = decode(wire, expected_domain, expected_schema)?;
        Ok(Self {
            protocol: PROTOCOL,
            algorithm: BLAKE3_256,
            domain: expected_domain,
            schema: expected_schema,
            digest,
        })
    }

    /// Constructs a validated v1 reference from its domain tag, schema version, and digest.
    pub fn from_parts(domain: u8, schema: u8, digest: [u8; 32]) -> Result<Self, AddressError> {
        let expected_schema = domain_schema(domain).ok_or(AddressError::UnknownDomain(domain))?;
        if schema != expected_schema {
            return Err(AddressError::Schema(schema));
        }
        Ok(Self {
            protocol: PROTOCOL,
            algorithm: BLAKE3_256,
            domain,
            schema,
            digest,
        })
    }

    /// Wire envelope protocol version.
    pub const fn protocol(&self) -> u8 {
        self.protocol
    }

    /// Wire hash algorithm tag (`1` for BLAKE3-256).
    pub const fn algorithm(&self) -> u8 {
        self.algorithm
    }

    /// Domain tag (`1..=15`).
    pub const fn domain(&self) -> u8 {
        self.domain
    }

    /// Domain schema version.
    pub const fn schema(&self) -> u8 {
        self.schema
    }

    /// Digest bytes in standard BLAKE3 order.
    pub const fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// Encodes the 4-byte header and 32-byte digest into the 36-byte wire envelope.
    pub fn to_wire(self) -> [u8; 36] {
        let mut wire = [0; 36];
        wire[..4].copy_from_slice(&[self.protocol, self.algorithm, self.domain, self.schema]);
        wire[4..].copy_from_slice(&self.digest);
        wire
    }
}

/// The wire envelope in lowercase hexadecimal, as a store names the object.
impl fmt::Display for SemanticRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.to_wire()
            .iter()
            .try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

fn split_wire(wire: &[u8]) -> Result<([u8; 4], [u8; 32]), AddressError> {
    let Some((header, rest)) = wire.split_first_chunk::<4>() else {
        return Err(AddressError::Length(wire.len()));
    };
    let digest: [u8; 32] = rest
        .try_into()
        .map_err(|_| AddressError::Length(wire.len()))?;
    Ok((*header, digest))
}

fn decode(wire: &[u8], expected: u8, schema: u8) -> Result<[u8; 32], AddressError> {
    let (header, digest) = split_wire(wire)?;
    match header {
        [protocol, _, _, _] if protocol != PROTOCOL => Err(AddressError::Protocol(protocol)),
        [_, algo, _, _] if algo != BLAKE3_256 => Err(AddressError::Algorithm(algo)),
        [_, _, found, _] if found != expected => Err(AddressError::Domain { expected, found }),
        [_, _, _, found] if found != schema => Err(AddressError::Schema(found)),
        _ => Ok(digest),
    }
}

fn hash_payload(domain: &str, schema: u8, payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    cbor::stream_bytes_frame(domain, schema, payload, |chunk| {
        hasher.update(chunk);
    });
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
        #[cfg(feature = "machines")]
        pub(crate) fn from_frame(bytes: &[u8]) -> Self {
            Self(*blake3::hash(bytes).as_bytes())
        }
    };
}

macro_rules! addresses {
    ($( $(#[$doc:meta])* $name:ident = $tag:literal, $domain:literal, $schema:literal, $shape:ident; )+) => {
        fn domain_schema(domain: u8) -> Option<u8> {
            match domain {
                $( $tag => Some($schema), )+
                _ => None,
            }
        }

        /// The frame domain string of a domain tag.
        pub(crate) fn domain_name(domain: u8) -> Option<&'static str> {
            match domain {
                $( $tag => Some($name::DOMAIN), )+
                _ => None,
            }
        }

        /// The kind of object a domain tag names, such as `interface`.
        pub(crate) fn domain_kind(domain: u8) -> Option<&'static str> {
            match domain {
                $( $tag => Some($domain), )+
                _ => None,
            }
        }

        $(
            $(#[$doc])*
            #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
            pub struct $name([u8; 32]);

            impl $name {
                /// Numeric domain tag in the v1 wire envelope.
                pub const DOMAIN_TAG: u8 = $tag;
                pub(crate) const DOMAIN: &'static str = concat!("flick:", $domain, ":v", stringify!($schema));
                /// The version of the domain's encoding in the wire envelope.
                pub const SCHEMA: u8 = $schema;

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

            impl From<$name> for SemanticRef {
                fn from(value: $name) -> Self {
                    Self {
                        protocol: PROTOCOL,
                        algorithm: BLAKE3_256,
                        domain: $tag,
                        schema: $name::SCHEMA,
                        digest: value.0,
                    }
                }
            }

            impl TryFrom<SemanticRef> for $name {
                type Error = AddressError;

                fn try_from(value: SemanticRef) -> Result<Self, Self::Error> {
                    if value.protocol != PROTOCOL {
                        return Err(AddressError::Protocol(value.protocol));
                    }
                    if value.algorithm != BLAKE3_256 {
                        return Err(AddressError::Algorithm(value.algorithm));
                    }
                    if value.domain != $tag {
                        return Err(AddressError::Domain {
                            expected: $tag,
                            found: value.domain,
                        });
                    }
                    if value.schema != Self::SCHEMA {
                        return Err(AddressError::Schema(value.schema));
                    }
                    Ok(Self(value.digest))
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
