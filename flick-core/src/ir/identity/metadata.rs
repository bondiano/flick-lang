//! Separately keyed source metadata, expansion provenance, and text-observation contracts.
//!
//! Source locations, doc comments, and macro/plugin expansion origins are stored
//! independently of semantic identities (`BodyHash`, `InterfaceHash`, `CodeHash`).
//! Formatting or comment-only edits update [`SourceMetadata`] without invalidating
//! semantic objects, while extensions that read raw source names, comments, or bytes
//! declare explicit [`TextObservation`] records so their [`ActionKey`]s track those
//! textual inputs.
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use std::path::Path;
//! use flick_core::ir::identity::{
//!     DecodeLimits, SourceHash, SourceMetadata, SourceMetadataKey, TextObservation,
//! };
//!
//! let source = b"module App exposing (answer)\nanswer : Int\nlet answer = 7\n";
//! let key = SourceMetadataKey::from_checkout_path(
//!     Path::new("/checkout-a"),
//!     Path::new("/checkout-a/src/App.fl"),
//!     source,
//! )?;
//! assert_eq!(key.relative_path(), "src/App.fl");
//! assert_eq!(key.source_hash(), SourceHash::from_payload(source));
//!
//! let mut metadata = SourceMetadata::new(key);
//! metadata.text_observations.push(TextObservation::observing_comments(
//!     "meta",
//!     "App.User::Meta.CliForm",
//!     Some("Account profile".into()),
//! )?);
//!
//! let bytes = metadata.encode_canonical()?;
//! let decoded = SourceMetadata::decode_canonical(&bytes, DecodeLimits::DEFAULT)?;
//! assert_eq!(decoded, metadata);
//! assert_eq!(decoded.encode_canonical()?, bytes);
//!
//! let remapped = decoded.remap_checkout_root(Path::new("/checkout-b"));
//! assert_eq!(remapped.source_path, Path::new("/checkout-b/src/App.fl"));
//! # Ok(())
//! # }
//! ```

mod codec;
mod error;
mod extract;
mod remap;
mod types;

use std::collections::BTreeMap;

use flick_ir::Module;

use super::address::ArtifactHash;
use super::cbor::DecodeLimits;
use super::logical::{DefId, ModuleIdentity};
use crate::iface::Interface;
use crate::plugin::expansion::Expansion;
use crate::source::{FileId, SourceFile};

pub use error::MetadataError;
pub use remap::{
    RemappedDebugLocations, RemappedExpansion, RemappedLocation, debug_output_action_key,
    expansion_action_key, semantic_query_key,
};
pub use types::{
    ByteRange, ExpansionProvenance, NodePath, SourceLocation, SourceMetadataKey, SourcePosition,
    TextInputKind, TextObservation,
};

/// Canonical CBOR frame domain for v1 source metadata objects.
pub const SOURCE_METADATA_DOMAIN: &str = "flick:source-metadata:v1";

/// Canonical CBOR frame schema version for v1 source metadata objects.
pub const SOURCE_METADATA_SCHEMA: u8 = 1;

/// Inputs for extracting canonical [`SourceMetadata`] from a checked and lowered module.
pub struct ModuleMetadataInput<'a> {
    pub key: SourceMetadataKey,
    pub file: FileId,
    pub source_file: &'a SourceFile,
    pub module: &'a Module,
    pub interface: &'a Interface,
    pub provenance: &'a BTreeMap<String, ModuleIdentity>,
    pub expansion: Option<&'a Expansion>,
    pub text_observations: Vec<TextObservation>,
}

/// Separately keyed source metadata for one compiled source module.
///
/// None of these fields enter `BodyHash`, `InterfaceHash`, or `CodeHash`.
/// Relocated checkouts share identical canonical [`SourceMetadata`] bytes and
/// materialize local paths on demand via [`Self::remap_checkout_root`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SourceMetadata {
    /// Logical relative path and exact [`SourceHash`](super::SourceHash) key for this metadata object.
    pub key: SourceMetadataKey,
    /// Declaration spans indexed by logical [`DefId`].
    pub decl_spans: BTreeMap<DefId, SourceLocation>,
    /// Executable IR expression node spans indexed by structural [`NodePath`].
    pub node_spans: BTreeMap<NodePath, SourceLocation>,
    /// `///` documentation comments indexed by logical [`DefId`].
    pub docs: BTreeMap<DefId, String>,
    /// Expansion provenance mapping generated ranges to source origins and plugin IDs.
    pub expansions: Vec<ExpansionProvenance>,
    /// Explicit textual observations declared by extensions/plugins for this module.
    pub text_observations: Vec<TextObservation>,
}

impl SourceMetadata {
    /// Canonical CBOR frame domain string (`"flick:source-metadata:v1"`).
    pub const DOMAIN: &'static str = SOURCE_METADATA_DOMAIN;

    /// Canonical CBOR frame schema version (`1`).
    pub const SCHEMA: u8 = SOURCE_METADATA_SCHEMA;

    /// Creates an empty metadata container bound to `key`.
    #[must_use]
    pub const fn new(key: SourceMetadataKey) -> Self {
        Self {
            key,
            decl_spans: BTreeMap::new(),
            node_spans: BTreeMap::new(),
            docs: BTreeMap::new(),
            expansions: Vec::new(),
            text_observations: Vec::new(),
        }
    }

    /// Encodes this metadata into a strict D04 canonical CBOR frame
    /// `["flick:source-metadata:v1", 1, payload]`.
    pub fn encode_canonical(&self) -> Result<Vec<u8>, MetadataError> {
        codec::encode_source_metadata(self)
    }

    /// Decodes and validates a canonical CBOR source-metadata frame under `limits`.
    ///
    /// For every byte slice accepted by this function,
    /// `decode_canonical(bytes, limits)?.encode_canonical()? == bytes` holds byte-for-byte.
    pub fn decode_canonical(bytes: &[u8], limits: DecodeLimits) -> Result<Self, MetadataError> {
        codec::decode_source_metadata(bytes, limits)
    }

    /// Computes the content-addressed [`ArtifactHash`] of this metadata's canonical bytes.
    pub fn artifact_hash(&self) -> Result<ArtifactHash, MetadataError> {
        let bytes = self.encode_canonical()?;
        Ok(ArtifactHash::from_payload(&bytes))
    }

    /// Finds the narrowest [`ExpansionProvenance`] entry covering generated byte `offset`.
    #[must_use]
    pub fn resolve_generated_offset(&self, offset: u32) -> Option<&ExpansionProvenance> {
        self.expansions
            .iter()
            .filter(|entry| entry.generated_range.contains(offset))
            .min_by_key(|entry| entry.generated_range.len())
    }
}
