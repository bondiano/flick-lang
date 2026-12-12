//! Canonical D04 CBOR encoder and decoder for [`SourceMetadata`].

use std::collections::{BTreeMap, BTreeSet};

use super::{
    ByteRange, ExpansionProvenance, MetadataError, NodePath, SOURCE_METADATA_DOMAIN,
    SOURCE_METADATA_SCHEMA, SourceLocation, SourceMetadata, SourceMetadataKey, SourcePosition,
    TextInputKind, TextObservation,
};
use crate::ir::identity::address::SourceHash;
use crate::ir::identity::cbor::{CborError, CborValue, DecodeLimits, decode_frame, encode_frame};
use crate::ir::identity::logical::DefId;

pub(super) fn encode_source_metadata(metadata: &SourceMetadata) -> Result<Vec<u8>, MetadataError> {
    let mut expansions: Vec<&ExpansionProvenance> = metadata.expansions.iter().collect();
    for entry in &expansions {
        entry.validate()?;
    }
    expansions.sort();
    expansions.dedup();

    let mut observations: Vec<&TextObservation> = metadata.text_observations.iter().collect();
    for entry in &observations {
        entry.validate()?;
    }
    observations.sort();
    observations.dedup();

    let decl_spans = metadata
        .decl_spans
        .iter()
        .map(|(id, loc)| CborValue::Array(vec![encode_def_id(id), encode_source_location(loc)]))
        .collect();
    let node_spans = metadata
        .node_spans
        .iter()
        .map(|(path, loc)| {
            CborValue::Array(vec![encode_node_path(path), encode_source_location(loc)])
        })
        .collect();
    let docs = metadata
        .docs
        .iter()
        .map(|(id, text)| CborValue::Array(vec![encode_def_id(id), CborValue::from(text.as_str())]))
        .collect();
    let expansions = expansions
        .into_iter()
        .map(encode_expansion_provenance)
        .collect();
    let text_observations = observations
        .into_iter()
        .map(encode_text_observation)
        .collect();

    let payload = CborValue::Array(vec![
        encode_metadata_key(&metadata.key),
        CborValue::Array(decl_spans),
        CborValue::Array(node_spans),
        CborValue::Array(docs),
        CborValue::Array(expansions),
        CborValue::Array(text_observations),
    ]);
    Ok(encode_frame(
        SOURCE_METADATA_DOMAIN,
        SOURCE_METADATA_SCHEMA,
        &payload,
    )?)
}

pub(super) fn decode_source_metadata(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<SourceMetadata, MetadataError> {
    let frame = decode_frame(
        bytes,
        SOURCE_METADATA_DOMAIN,
        SOURCE_METADATA_SCHEMA,
        limits,
    )?;
    let items = frame
        .payload
        .as_array()
        .ok_or(MetadataError::InvalidStructure(
            "expected source metadata payload array",
        ))?;
    let [
        key_val,
        decl_spans_val,
        node_spans_val,
        docs_val,
        expansions_val,
        observations_val,
    ] = items
    else {
        return Err(MetadataError::InvalidStructure(
            "expected 6-element source metadata payload",
        ));
    };

    let key = decode_metadata_key(key_val)?;
    let decl_spans = decode_sorted_map(
        decl_spans_val,
        "decl_spans",
        decode_def_id,
        decode_source_location,
    )?;
    let node_spans = decode_sorted_map(
        node_spans_val,
        "node_spans",
        decode_node_path,
        decode_source_location,
    )?;
    let docs = decode_sorted_map(docs_val, "docs", decode_def_id, decode_text)?;
    let expansions = decode_sorted_vec(expansions_val, "expansions", decode_expansion_provenance)?;
    let text_observations = decode_sorted_vec(
        observations_val,
        "text_observations",
        decode_text_observation,
    )?;

    Ok(SourceMetadata {
        key,
        decl_spans,
        node_spans,
        docs,
        expansions,
        text_observations,
    })
}

pub(super) fn encode_metadata_key(key: &SourceMetadataKey) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(key.relative_path()),
        CborValue::semantic_ref(key.source_hash()),
    ])
}

fn decode_metadata_key(value: &CborValue) -> Result<SourceMetadataKey, MetadataError> {
    let [path_val, hash_val] = expect_array(value, "expected [relative_path, source_hash] key")?
    else {
        return Err(MetadataError::InvalidStructure(
            "expected [relative_path, source_hash] key",
        ));
    };
    let relative_path = decode_text(path_val)?;
    let source_hash = decode_source_hash(hash_val)?;
    SourceMetadataKey::new(relative_path, source_hash)
}

fn encode_def_id(id: &DefId) -> CborValue {
    id.to_cbor()
}

fn decode_def_id(value: &CborValue) -> Result<DefId, MetadataError> {
    Ok(DefId::from_cbor(value)?)
}

fn encode_node_path(path: &NodePath) -> CborValue {
    CborValue::Array(vec![
        encode_def_id(&path.owner),
        CborValue::Array(path.steps.iter().copied().map(CborValue::from).collect()),
    ])
}

fn decode_node_path(value: &CborValue) -> Result<NodePath, MetadataError> {
    let [owner_v, steps_v] = expect_array(value, "expected [owner, steps] NodePath")? else {
        return Err(MetadataError::InvalidStructure(
            "expected [owner, steps] NodePath",
        ));
    };
    let owner = decode_def_id(owner_v)?;
    let raw_steps = expect_array(steps_v, "expected NodePath steps array")?;
    let mut steps = Vec::with_capacity(raw_steps.len());
    for step_v in raw_steps {
        steps.push(decode_u32(step_v, "expected u32 NodePath step")?);
    }
    Ok(NodePath::new(owner, steps))
}

fn encode_byte_range(range: ByteRange) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(range.start()),
        CborValue::from(range.end()),
    ])
}

fn decode_byte_range(value: &CborValue) -> Result<ByteRange, MetadataError> {
    let [start_v, end_v] = expect_array(value, "expected [start, end] ByteRange")? else {
        return Err(MetadataError::InvalidStructure(
            "expected [start, end] ByteRange",
        ));
    };
    let start = decode_u32(start_v, "expected u32 byte range start")?;
    let end = decode_u32(end_v, "expected u32 byte range end")?;
    ByteRange::new(start, end)
}

fn encode_source_location(loc: &SourceLocation) -> CborValue {
    let position = match loc.position() {
        Some(pos) => CborValue::Array(vec![
            CborValue::from(pos.line),
            CborValue::from(pos.utf16_column),
        ]),
        None => CborValue::Null,
    };
    CborValue::Array(vec![
        CborValue::from(loc.relative_path()),
        CborValue::from(loc.range().start()),
        CborValue::from(loc.range().end()),
        position,
    ])
}

fn decode_source_location(value: &CborValue) -> Result<SourceLocation, MetadataError> {
    let [path_v, start_v, end_v, pos_v] = expect_array(
        value,
        "expected [relative_path, start, end, position] SourceLocation",
    )?
    else {
        return Err(MetadataError::InvalidStructure(
            "expected [relative_path, start, end, position] SourceLocation",
        ));
    };
    let relative_path = decode_text(path_v)?;
    let start = decode_u32(start_v, "expected u32 location start")?;
    let end = decode_u32(end_v, "expected u32 location end")?;
    let range = ByteRange::new(start, end)?;
    let position = if pos_v.is_null() {
        None
    } else {
        let [line_v, col_v] = expect_array(pos_v, "expected [line, utf16_column] SourcePosition")?
        else {
            return Err(MetadataError::InvalidStructure(
                "expected [line, utf16_column] SourcePosition",
            ));
        };
        Some(SourcePosition {
            line: decode_u32(line_v, "expected u32 line")?,
            utf16_column: decode_u32(col_v, "expected u32 utf16_column")?,
        })
    };
    SourceLocation::new(relative_path, range, position)
}

fn encode_expansion_provenance(entry: &ExpansionProvenance) -> CborValue {
    CborValue::Array(vec![
        CborValue::from(entry.plugin_id.as_str()),
        encode_byte_range(entry.generated_range),
        encode_source_location(&entry.origin),
        encode_text_input_kinds(&entry.observed_text_kinds),
    ])
}

fn decode_expansion_provenance(value: &CborValue) -> Result<ExpansionProvenance, MetadataError> {
    let [plugin_v, gen_v, origin_v, kinds_v] = expect_array(
        value,
        "expected [plugin_id, generated_range, origin, observed_text_kinds]",
    )?
    else {
        return Err(MetadataError::InvalidStructure(
            "expected [plugin_id, generated_range, origin, observed_text_kinds]",
        ));
    };
    let plugin_id = decode_text(plugin_v)?;
    let generated_range = decode_byte_range(gen_v)?;
    let origin = decode_source_location(origin_v)?;
    let observed_text_kinds = decode_text_input_kinds(kinds_v, "observed_text_kinds")?;
    ExpansionProvenance::new(plugin_id, generated_range, origin, observed_text_kinds)
}

pub(super) fn encode_text_observation(obs: &TextObservation) -> CborValue {
    let source_hash = match obs.source_hash {
        Some(hash) => CborValue::semantic_ref(hash),
        None => CborValue::Null,
    };
    let observed_text = match &obs.observed_text {
        Some(text) => CborValue::from(text.as_str()),
        None => CborValue::Null,
    };
    CborValue::Array(vec![
        CborValue::from(obs.plugin_id.as_str()),
        CborValue::from(obs.target.as_str()),
        encode_text_input_kinds(&obs.kinds),
        source_hash,
        observed_text,
    ])
}

fn decode_text_observation(value: &CborValue) -> Result<TextObservation, MetadataError> {
    let [plugin_v, target_v, kinds_v, hash_v, text_v] = expect_array(
        value,
        "expected [plugin_id, target, kinds, source_hash, observed_text]",
    )?
    else {
        return Err(MetadataError::InvalidStructure(
            "expected [plugin_id, target, kinds, source_hash, observed_text]",
        ));
    };
    let plugin_id = decode_text(plugin_v)?;
    let target = decode_text(target_v)?;
    let kinds = decode_text_input_kinds(kinds_v, "text_observation.kinds")?;
    let source_hash = if hash_v.is_null() {
        None
    } else {
        Some(decode_source_hash(hash_v)?)
    };
    let observed_text = if text_v.is_null() {
        None
    } else {
        Some(decode_text(text_v)?)
    };
    TextObservation::new(plugin_id, target, kinds, source_hash, observed_text)
}

fn encode_text_input_kinds(kinds: &BTreeSet<TextInputKind>) -> CborValue {
    CborValue::Array(
        kinds
            .iter()
            .copied()
            .map(|kind| CborValue::from(text_input_kind_tag(kind)))
            .collect(),
    )
}

fn decode_text_input_kinds(
    value: &CborValue,
    field: &'static str,
) -> Result<BTreeSet<TextInputKind>, MetadataError> {
    let items = expect_array(value, "expected TextInputKind tag array")?;
    let mut kinds = BTreeSet::new();
    let mut prev: Option<TextInputKind> = None;
    for item in items {
        let kind = decode_text_input_kind(item)?;
        if let Some(previous) = prev
            && kind <= previous
        {
            return Err(MetadataError::NonCanonicalOrder(field));
        }
        prev = Some(kind);
        kinds.insert(kind);
    }
    Ok(kinds)
}

fn decode_sorted_map<K, V>(
    value: &CborValue,
    field: &'static str,
    decode_key: impl Fn(&CborValue) -> Result<K, MetadataError>,
    decode_val: impl Fn(&CborValue) -> Result<V, MetadataError>,
) -> Result<BTreeMap<K, V>, MetadataError>
where
    K: Ord,
{
    let items = expect_array(value, "expected sorted key-value pair array")?;
    let mut map = BTreeMap::new();
    for item in items {
        let [key_v, val_v] = expect_array(item, "expected [key, value] entry")? else {
            return Err(MetadataError::InvalidStructure(
                "expected [key, value] entry",
            ));
        };
        let key = decode_key(key_v)?;
        let val = decode_val(val_v)?;
        if let Some((previous, _)) = map.last_key_value()
            && &key <= previous
        {
            return Err(MetadataError::NonCanonicalOrder(field));
        }
        map.insert(key, val);
    }
    Ok(map)
}

fn decode_sorted_vec<T>(
    value: &CborValue,
    field: &'static str,
    decode_item: impl Fn(&CborValue) -> Result<T, MetadataError>,
) -> Result<Vec<T>, MetadataError>
where
    T: Ord,
{
    let items = expect_array(value, "expected sorted array")?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let decoded = decode_item(item)?;
        if let Some(previous) = out.last()
            && &decoded <= previous
        {
            return Err(MetadataError::NonCanonicalOrder(field));
        }
        out.push(decoded);
    }
    Ok(out)
}

fn expect_array<'a>(
    value: &'a CborValue,
    message: &'static str,
) -> Result<&'a [CborValue], MetadataError> {
    value
        .as_array()
        .ok_or(MetadataError::InvalidStructure(message))
}

fn decode_text(value: &CborValue) -> Result<String, MetadataError> {
    value
        .as_str()
        .map(str::to_owned)
        .ok_or(MetadataError::InvalidStructure(
            "expected UTF-8 text string",
        ))
}

fn decode_u32(value: &CborValue, message: &'static str) -> Result<u32, MetadataError> {
    let raw = value
        .as_u64()
        .ok_or(MetadataError::InvalidStructure(message))?;
    u32::try_from(raw).map_err(|_| MetadataError::InvalidStructure(message))
}

fn decode_source_hash(value: &CborValue) -> Result<SourceHash, MetadataError> {
    let reference = value.decode_semantic_ref().map_err(|err| match err {
        CborError::InvalidReference(addr_err) => MetadataError::Address(addr_err),
        other => MetadataError::Cbor(other),
    })?;
    Ok(SourceHash::try_from(reference)?)
}

const fn text_input_kind_tag(kind: TextInputKind) -> u8 {
    match kind {
        TextInputKind::RawNames => 0,
        TextInputKind::Comments => 1,
        TextInputKind::SourceBytes => 2,
    }
}

fn decode_text_input_kind(value: &CborValue) -> Result<TextInputKind, MetadataError> {
    match value.as_u64() {
        Some(0) => Ok(TextInputKind::RawNames),
        Some(1) => Ok(TextInputKind::Comments),
        Some(2) => Ok(TextInputKind::SourceBytes),
        _ => Err(MetadataError::InvalidStructure(
            "unknown TextInputKind wire tag",
        )),
    }
}
