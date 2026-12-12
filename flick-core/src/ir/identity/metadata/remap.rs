//! Checkout-root remapping and separate action/query keys for semantic vs text-observing work.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf, Prefix};

use super::SourceMetadata;
use super::codec;
use super::error::MetadataError;
use super::types::{
    ByteRange, NodePath, SourceMetadataKey, SourcePosition, TextInputKind, TextObservation,
};
use crate::ir::identity::address::{ActionKey, QueryKey, SemanticRef, SourceHash};
use crate::ir::identity::cbor::{CborValue, encode_canonical};
use crate::ir::identity::logical::DefId;
use crate::source::{FileId, Span};

/// A [`SourceLocation`](super::SourceLocation) materialized under a concrete checkout root.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RemappedLocation {
    /// Concrete path joined onto the target checkout root.
    pub path: PathBuf,
    /// Underlying normalized logical relative path.
    pub relative_path: String,
    /// Half-open UTF-8 byte range in the source file.
    pub range: ByteRange,
    /// Optional 0-based `(line, utf16_column)` start coordinate.
    pub position: Option<SourcePosition>,
}

impl RemappedLocation {
    /// Converts this location back into a process-local compiler [`Span`].
    #[must_use]
    pub fn to_span(&self, file: FileId) -> Span {
        Span::new(file, self.range.start(), self.range.end())
    }

    /// Formats a human-readable diagnostic coordinate (`path:line:col` 1-based, or `path:start..end`).
    #[must_use]
    pub fn diagnostic_label(&self) -> String {
        match self.position {
            Some(pos) => format!(
                "{}:{}:{}",
                self.path.display(),
                pos.line + 1,
                pos.utf16_column + 1
            ),
            None => format!(
                "{}:{}..{}",
                self.path.display(),
                self.range.start(),
                self.range.end()
            ),
        }
    }
}

/// An [`ExpansionProvenance`](super::ExpansionProvenance) materialized under a concrete checkout root.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RemappedExpansion {
    pub plugin_id: String,
    pub generated_range: ByteRange,
    pub origin: RemappedLocation,
    pub observed_text_kinds: BTreeSet<TextInputKind>,
}

/// Debug, diagnostic, and source-map locations remapped to a concrete checkout root.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct RemappedDebugLocations {
    pub checkout_root: PathBuf,
    pub source_path: PathBuf,
    pub source_hash: SourceHash,
    pub decl_locations: BTreeMap<DefId, RemappedLocation>,
    pub node_locations: BTreeMap<NodePath, RemappedLocation>,
    pub expansions: Vec<RemappedExpansion>,
}

impl RemappedDebugLocations {
    /// Computes the POSIX-style relative path from `map_dir` to [`Self::source_path`]
    /// for version 3 source maps.
    #[must_use]
    pub fn source_map_path(&self, map_dir: &Path) -> String {
        relative_specifier(map_dir, &self.source_path)
    }

    /// Finds the narrowest remapped expansion covering `offset` in the generated buffer.
    #[must_use]
    pub fn resolve_generated_offset(&self, offset: u32) -> Option<&RemappedExpansion> {
        self.expansions
            .iter()
            .filter(|entry| entry.generated_range.contains(offset))
            .min_by_key(|entry| entry.generated_range.len())
    }
}

impl SourceMetadata {
    /// Remaps all path-bearing declaration, node, and expansion locations to `new_root`
    /// without altering any semantic identity (`BodyHash`, `InterfaceHash`, `CodeHash`).
    #[must_use]
    pub fn remap_checkout_root(&self, new_root: &Path) -> RemappedDebugLocations {
        let decl_locations = self
            .decl_spans
            .iter()
            .map(|(id, loc)| (id.clone(), loc.remap_root(new_root)))
            .collect();
        let node_locations = self
            .node_spans
            .iter()
            .map(|(path, loc)| (path.clone(), loc.remap_root(new_root)))
            .collect();
        let expansions = self
            .expansions
            .iter()
            .map(|entry| entry.remap_root(new_root))
            .collect();
        RemappedDebugLocations {
            checkout_root: new_root.to_path_buf(),
            source_path: self.key.resolve_under(new_root),
            source_hash: self.key.source_hash(),
            decl_locations,
            node_locations,
            expansions,
        }
    }
}

/// Builds a canonical [`QueryKey`] for a semantic-only query.
///
/// Rejects [`SourceHash`] inputs so semantic-only queries cannot accidentally depend
/// on raw source text, comments, formatting, or checkout paths.
pub fn semantic_query_key(
    query: &str,
    semantic_inputs: &[SemanticRef],
) -> Result<QueryKey, MetadataError> {
    if query.is_empty() {
        return Err(MetadataError::InvalidStructure(
            "semantic query name must not be empty",
        ));
    }
    let refs = encode_semantic_only_refs(semantic_inputs)?;
    let payload = CborValue::Array(vec![
        CborValue::from("semantic-query"),
        CborValue::from(query),
        CborValue::Array(refs),
    ]);
    Ok(QueryKey::from_payload(&encode_canonical(&payload)))
}

/// Builds a canonical [`ActionKey`] for a compiler extension or plugin expansion.
///
/// Semantic inputs must exclude [`SourceHash`] (domain tag `1`). Any extension that reads
/// raw source names, comments, or bytes declares those inputs via `observations`, which
/// are canonically sorted and hashed into the resulting [`ActionKey`].
pub fn expansion_action_key(
    provider: &str,
    semantic_inputs: &[SemanticRef],
    observations: &[TextObservation],
) -> Result<ActionKey, MetadataError> {
    if provider.is_empty() {
        return Err(MetadataError::InvalidStructure(
            "expansion action provider must not be empty",
        ));
    }
    let refs = encode_semantic_only_refs(semantic_inputs)?;
    let mut sorted_obs: Vec<&TextObservation> = observations.iter().collect();
    for obs in &sorted_obs {
        obs.validate()?;
    }
    sorted_obs.sort();
    sorted_obs.dedup();
    let encoded_obs = sorted_obs
        .into_iter()
        .map(codec::encode_text_observation)
        .collect::<Vec<_>>();
    let payload = CborValue::Array(vec![
        CborValue::from("expansion-action"),
        CborValue::from(provider),
        CborValue::Array(refs),
        CborValue::Array(encoded_obs),
    ]);
    Ok(ActionKey::from_payload(&encode_canonical(&payload)))
}

/// Builds a canonical [`ActionKey`] for path- or span-bearing debug outputs
/// (source maps, diagnostics, debug tables), binding both semantic objects and
/// the separately keyed [`SourceMetadataKey`].
pub fn debug_output_action_key(
    provider: &str,
    semantic_inputs: &[SemanticRef],
    metadata_key: &SourceMetadataKey,
) -> Result<ActionKey, MetadataError> {
    if provider.is_empty() {
        return Err(MetadataError::InvalidStructure(
            "debug output provider must not be empty",
        ));
    }
    let refs = encode_semantic_only_refs(semantic_inputs)?;
    let payload = CborValue::Array(vec![
        CborValue::from("debug-output"),
        CborValue::from(provider),
        CborValue::Array(refs),
        codec::encode_metadata_key(metadata_key),
    ]);
    Ok(ActionKey::from_payload(&encode_canonical(&payload)))
}

fn encode_semantic_only_refs(inputs: &[SemanticRef]) -> Result<Vec<CborValue>, MetadataError> {
    let mut out = Vec::with_capacity(inputs.len());
    for &reference in inputs {
        if reference.domain() == SourceHash::DOMAIN_TAG {
            return Err(MetadataError::NonSemanticInput {
                domain: reference.domain(),
            });
        }
        out.push(CborValue::semantic_ref(reference));
    }
    Ok(out)
}

pub(super) fn join_relative(root: &Path, relative_path: &str) -> PathBuf {
    let mut out = root.to_path_buf();
    for segment in relative_path.split('/') {
        out.push(segment);
    }
    out
}

fn relative_specifier(from: &Path, target: &Path) -> String {
    let from: Vec<Component<'_>> = from.components().collect();
    let to: Vec<Component<'_>> = target.components().collect();
    let common = from
        .iter()
        .zip(&to)
        .take_while(|(a, b)| same_component(a, b))
        .count();
    let mut parts: Vec<String> = vec!["..".to_owned(); from.len() - common];
    parts.extend(
        to[common..]
            .iter()
            .map(|c| c.as_os_str().to_string_lossy().into_owned()),
    );
    let joined = parts.join("/");
    if joined.starts_with("..") {
        joined
    } else {
        format!("./{joined}")
    }
}

fn same_component(left: &Component<'_>, right: &Component<'_>) -> bool {
    match (left, right) {
        (Component::Prefix(left), Component::Prefix(right)) => {
            same_prefix(left.kind(), right.kind())
        }
        _ => left == right,
    }
}

fn same_prefix(left: Prefix<'_>, right: Prefix<'_>) -> bool {
    use Prefix::{Disk, UNC, VerbatimDisk, VerbatimUNC};
    match (left, right) {
        (Disk(l) | VerbatimDisk(l), Disk(r) | VerbatimDisk(r)) => l == r,
        (UNC(ls, lsh) | VerbatimUNC(ls, lsh), UNC(rs, rsh) | VerbatimUNC(rs, rsh)) => {
            ls == rs && lsh == rsh
        }
        _ => left == right,
    }
}
