//! Value types for checkout-independent source locations, node paths,
//! expansion provenance, and declared textual observations.

use std::collections::BTreeSet;
use std::ops::Range;
use std::path::{Component, Path, PathBuf};

use super::error::MetadataError;
use super::remap::{RemappedExpansion, RemappedLocation, join_relative};
use crate::ir::identity::address::{QueryKey, SourceHash};
use crate::ir::identity::cbor::{CborValue, encode_canonical};
use crate::ir::identity::logical::DefId;
use crate::source::{FileId, SourceFile, Span};

/// Validated half-open UTF-8 byte range `start..end` (`start <= end`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ByteRange {
    start: u32,
    end: u32,
}

impl ByteRange {
    /// Constructs a validated half-open byte range, rejecting `start > end`.
    pub fn new(start: u32, end: u32) -> Result<Self, MetadataError> {
        if start > end {
            return Err(MetadataError::InvalidByteRange { start, end });
        }
        Ok(Self { start, end })
    }

    /// Converts a compiler [`Span`]'s byte offsets into a validated [`ByteRange`].
    pub fn from_span(span: Span) -> Result<Self, MetadataError> {
        Self::new(span.start, span.end)
    }

    /// Start UTF-8 byte offset.
    #[must_use]
    pub const fn start(self) -> u32 {
        self.start
    }

    /// Exclusive end UTF-8 byte offset.
    #[must_use]
    pub const fn end(self) -> u32 {
        self.end
    }

    /// Width of the range in bytes.
    #[must_use]
    pub const fn len(self) -> u32 {
        self.end - self.start
    }

    /// Whether the range has zero width.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// Standard half-open slice range for indexing UTF-8 source text.
    #[must_use]
    pub const fn range(self) -> Range<usize> {
        self.start as usize..self.end as usize
    }

    /// Whether `offset` lies inside `start..end`.
    #[must_use]
    pub const fn contains(self, offset: u32) -> bool {
        self.start <= offset && offset < self.end
    }
}

/// 0-based line and UTF-16 column start coordinate matching editors and JS source maps v3.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SourcePosition {
    pub line: u32,
    pub utf16_column: u32,
}

/// Checkout-independent key binding a logical relative source path to its exact [`SourceHash`].
///
/// The path is always normalized with `/` separators and never carries an absolute
/// checkout root, Windows drive prefix, `.` or `..` traversal segment, or `\\`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SourceMetadataKey {
    relative_path: String,
    source_hash: SourceHash,
}

impl SourceMetadataKey {
    /// Validates `relative_path` as a normalized logical relative path and binds it to `source_hash`.
    pub fn new(
        relative_path: impl Into<String>,
        source_hash: SourceHash,
    ) -> Result<Self, MetadataError> {
        let relative_path = validate_relative_path(relative_path.into())?;
        Ok(Self {
            relative_path,
            source_hash,
        })
    }

    /// Strips `checkout_root` from `file_path`, normalizes to a logical relative path,
    /// and hashes `source_bytes` as [`SourceHash`].
    pub fn from_checkout_path(
        checkout_root: &Path,
        file_path: &Path,
        source_bytes: &[u8],
    ) -> Result<Self, MetadataError> {
        let relative = relative_from_checkout(checkout_root, file_path)?;
        let source_hash = SourceHash::from_payload(source_bytes);
        Self::new(relative, source_hash)
    }

    /// Logical slash-separated source path relative to its checkout or package root.
    #[must_use]
    pub fn relative_path(&self) -> &str {
        &self.relative_path
    }

    /// Content hash of the exact source file bytes.
    #[must_use]
    pub const fn source_hash(&self) -> SourceHash {
        self.source_hash
    }

    /// Materializes this logical source path under `checkout_root`.
    #[must_use]
    pub fn resolve_under(&self, checkout_root: &Path) -> PathBuf {
        join_relative(checkout_root, &self.relative_path)
    }

    /// Computes the canonical [`QueryKey`] for retrieving [`SourceMetadata`](super::SourceMetadata)
    /// by path and source bytes.
    #[must_use]
    pub fn query_key(&self) -> QueryKey {
        let payload = CborValue::Array(vec![
            CborValue::from("source-metadata"),
            CborValue::from(self.relative_path.as_str()),
            CborValue::semantic_ref(self.source_hash),
        ]);
        QueryKey::from_payload(&encode_canonical(&payload))
    }
}

/// Checkout-independent source span anchored by a logical relative path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SourceLocation {
    relative_path: String,
    range: ByteRange,
    position: Option<SourcePosition>,
}

impl SourceLocation {
    /// Creates a validated checkout-independent source location.
    pub fn new(
        relative_path: impl Into<String>,
        range: ByteRange,
        position: Option<SourcePosition>,
    ) -> Result<Self, MetadataError> {
        let relative_path = validate_relative_path(relative_path.into())?;
        Ok(Self {
            relative_path,
            range,
            position,
        })
    }

    /// Builds a [`SourceLocation`] from a [`SourceFile`] and compiler [`Span`],
    /// recording both UTF-8 byte offsets and 0-based `(line, utf16_column)`.
    pub fn from_source_file(
        relative_path: impl Into<String>,
        source_file: &SourceFile,
        span: Span,
    ) -> Result<Self, MetadataError> {
        let range = ByteRange::from_span(span)?;
        let (line, utf16_column) = source_file.utf16_position(range.start());
        Self::new(
            relative_path,
            range,
            Some(SourcePosition { line, utf16_column }),
        )
    }

    /// Logical slash-separated source path relative to its checkout or package root.
    #[must_use]
    pub fn relative_path(&self) -> &str {
        &self.relative_path
    }

    /// Half-open UTF-8 byte range in the source file.
    #[must_use]
    pub const fn range(&self) -> ByteRange {
        self.range
    }

    /// 0-based line and UTF-16 column of `range.start()`, when recorded.
    #[must_use]
    pub const fn position(&self) -> Option<SourcePosition> {
        self.position
    }

    /// Attaches these byte offsets to a process-local [`FileId`] as a compiler [`Span`].
    #[must_use]
    pub fn to_span(&self, file: FileId) -> Span {
        Span::new(file, self.range.start(), self.range.end())
    }

    /// Materializes this location against `new_root` for diagnostics, debug info, or source maps.
    #[must_use]
    pub fn remap_root(&self, new_root: &Path) -> RemappedLocation {
        RemappedLocation {
            path: join_relative(new_root, &self.relative_path),
            relative_path: self.relative_path.clone(),
            range: self.range,
            position: self.position,
        }
    }
}

/// Structural path to an executable IR expression node inside a declaration.
///
/// `owner` identifies the enclosing declaration (`DefId`), and `steps` lists the
/// 0-based child indices along [`flick_ir::Expr::each_child`] from the declaration's root
/// body expression (empty for the root expression itself). Paths remain invariant
/// under formatting, comments, and checkout relocation.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodePath {
    pub owner: DefId,
    pub steps: Vec<u32>,
}

impl NodePath {
    /// Path to the root body expression of `owner`.
    #[must_use]
    pub const fn root(owner: DefId) -> Self {
        Self {
            owner,
            steps: Vec::new(),
        }
    }

    /// Path to a specific child expression inside `owner`.
    #[must_use]
    pub const fn new(owner: DefId, steps: Vec<u32>) -> Self {
        Self { owner, steps }
    }

    /// Returns the child path obtained by stepping to child `index`.
    #[must_use]
    pub fn child(&self, index: u32) -> Self {
        let mut steps = Vec::with_capacity(self.steps.len() + 1);
        steps.extend_from_slice(&self.steps);
        steps.push(index);
        Self {
            owner: self.owner.clone(),
            steps,
        }
    }
}

/// Kind of non-semantic source text observed by an extension or plugin.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TextInputKind {
    /// Written source names before alpha-canonicalization (binders, fields, etc.).
    RawNames,
    /// `///` documentation comments or raw source comments.
    Comments,
    /// Exact source file or block bytes, including formatting and whitespace.
    SourceBytes,
}

/// Explicit declaration that an extension or plugin reads non-semantic source text.
///
/// Recording a [`TextObservation`] binds the extension's [`ActionKey`](super::super::ActionKey)
/// to the observed [`SourceHash`] and/or text payload, while semantic-only queries stay keyed
/// solely on semantic hashes. Absent (`None`) and present-but-empty (`Some("")`) text payloads
/// remain distinct in canonical CBOR.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TextObservation {
    /// Component or plugin identity (`Expander::id()` / provider ID).
    pub plugin_id: String,
    /// Logical target or expansion site observed by the plugin.
    pub target: String,
    /// Declared textual channels read by the plugin (must be non-empty).
    pub kinds: BTreeSet<TextInputKind>,
    /// Source file [`SourceHash`] when the observation depends on whole-file bytes.
    pub source_hash: Option<SourceHash>,
    /// Exact observed textual payload when scoped to a doc comment, comment, or raw name.
    pub observed_text: Option<String>,
}

impl TextObservation {
    /// Constructs and validates a [`TextObservation`].
    pub fn new(
        plugin_id: impl Into<String>,
        target: impl Into<String>,
        kinds: impl IntoIterator<Item = TextInputKind>,
        source_hash: Option<SourceHash>,
        observed_text: Option<String>,
    ) -> Result<Self, MetadataError> {
        let observation = Self {
            plugin_id: plugin_id.into(),
            target: target.into(),
            kinds: kinds.into_iter().collect(),
            source_hash,
            observed_text,
        };
        observation.validate()?;
        Ok(observation)
    }

    /// Declares that `plugin_id` observes comments or `///` doc text on `target`.
    pub fn observing_comments(
        plugin_id: impl Into<String>,
        target: impl Into<String>,
        observed_doc: Option<String>,
    ) -> Result<Self, MetadataError> {
        Self::new(
            plugin_id,
            target,
            [TextInputKind::Comments],
            None,
            observed_doc,
        )
    }

    /// Declares that `plugin_id` observes raw written source names on `target`.
    pub fn observing_raw_names(
        plugin_id: impl Into<String>,
        target: impl Into<String>,
        observed_names: Option<String>,
    ) -> Result<Self, MetadataError> {
        Self::new(
            plugin_id,
            target,
            [TextInputKind::RawNames],
            None,
            observed_names,
        )
    }

    /// Declares that `plugin_id` observes exact source bytes identified by `source_hash`.
    pub fn observing_source_bytes(
        plugin_id: impl Into<String>,
        target: impl Into<String>,
        source_hash: SourceHash,
    ) -> Result<Self, MetadataError> {
        Self::new(
            plugin_id,
            target,
            [TextInputKind::SourceBytes],
            Some(source_hash),
            None,
        )
    }

    /// Validates that `plugin_id`, `target`, and `kinds` are non-empty.
    pub fn validate(&self) -> Result<(), MetadataError> {
        if self.plugin_id.is_empty() {
            return Err(MetadataError::InvalidStructure(
                "text observation plugin_id must not be empty",
            ));
        }
        if self.target.is_empty() {
            return Err(MetadataError::InvalidStructure(
                "text observation target must not be empty",
            ));
        }
        if self.kinds.is_empty() {
            return Err(MetadataError::InvalidStructure(
                "text observation must declare at least one TextInputKind",
            ));
        }
        Ok(())
    }
}

/// Provenance mapping a generated byte range back to its source expansion origin.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ExpansionProvenance {
    /// Plugin or component identity that produced the generated code.
    pub plugin_id: String,
    /// Byte range inside the expanded module's generated code buffer.
    pub generated_range: ByteRange,
    /// Source location in the original module that the generated range stands for.
    pub origin: SourceLocation,
    /// Declared textual channels observed by this expansion (empty if semantic-only).
    pub observed_text_kinds: BTreeSet<TextInputKind>,
}

impl ExpansionProvenance {
    /// Constructs and validates an [`ExpansionProvenance`] entry.
    pub fn new(
        plugin_id: impl Into<String>,
        generated_range: ByteRange,
        origin: SourceLocation,
        observed_text_kinds: impl IntoIterator<Item = TextInputKind>,
    ) -> Result<Self, MetadataError> {
        let provenance = Self {
            plugin_id: plugin_id.into(),
            generated_range,
            origin,
            observed_text_kinds: observed_text_kinds.into_iter().collect(),
        };
        provenance.validate()?;
        Ok(provenance)
    }

    /// Validates that `plugin_id` is non-empty.
    pub fn validate(&self) -> Result<(), MetadataError> {
        if self.plugin_id.is_empty() {
            return Err(MetadataError::InvalidStructure(
                "expansion provenance plugin_id must not be empty",
            ));
        }
        Ok(())
    }

    /// Whether this expansion declares any non-semantic textual observation.
    #[must_use]
    pub fn observes_text(&self) -> bool {
        !self.observed_text_kinds.is_empty()
    }

    /// Materializes this provenance record's origin path under `new_root`.
    #[must_use]
    pub fn remap_root(&self, new_root: &Path) -> RemappedExpansion {
        RemappedExpansion {
            plugin_id: self.plugin_id.clone(),
            generated_range: self.generated_range,
            origin: self.origin.remap_root(new_root),
            observed_text_kinds: self.observed_text_kinds.clone(),
        }
    }
}

fn validate_relative_path(raw: String) -> Result<String, MetadataError> {
    if raw.is_empty()
        || raw.starts_with('/')
        || raw.ends_with('/')
        || raw.contains('\\')
        || raw.contains('\0')
    {
        return Err(MetadataError::InvalidRelativePath(raw));
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return Err(MetadataError::InvalidRelativePath(raw));
    }
    for segment in raw.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(MetadataError::InvalidRelativePath(raw));
        }
    }
    Ok(raw)
}

fn relative_from_checkout(checkout_root: &Path, file_path: &Path) -> Result<String, MetadataError> {
    let rel = file_path
        .strip_prefix(checkout_root)
        .map_err(|_| MetadataError::PathOutsideRoot)?;
    let mut segments = Vec::new();
    for component in rel.components() {
        match component {
            Component::Normal(part) => {
                let text = part
                    .to_str()
                    .ok_or_else(|| MetadataError::InvalidRelativePath(rel.display().to_string()))?;
                segments.push(text);
            }
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(MetadataError::InvalidRelativePath(
                    rel.display().to_string(),
                ));
            }
        }
    }
    if segments.is_empty() {
        return Err(MetadataError::InvalidRelativePath(String::new()));
    }
    Ok(segments.join("/"))
}
