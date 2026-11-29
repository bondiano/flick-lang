//! UTF-8 to UTF-16 offset conversion for browser editor diagnostics and queries.

use flick_core::source::SourceMap;
use serde_json::{Value, json};

use crate::DISPLAYED;

/// Rewrites each UTF-8 `range` in the module `text` of the diagnostic events
/// `events`, theirs, their related notes' and their fixes' edits, to UTF-16
/// offsets `from` and `to`; an event of the module also gets `at`, its
/// `line:column` from 1. Ranges in the built-in modules stay as they are.
pub fn positions(text: &str, events: &mut Value) {
    let Some(events) = events.as_array_mut() else {
        return;
    };
    for event in events {
        let start = convert(DISPLAYED, text, event);
        if let Some(start) = start {
            event["at"] = Value::String(line_column(text, start));
        }
        for key in ["related", "fixes"] {
            for item in event[key].as_array_mut().into_iter().flatten() {
                convert(DISPLAYED, text, item);
                for edit in item["edits"].as_array_mut().into_iter().flatten() {
                    convert(DISPLAYED, text, edit);
                }
            }
        }
    }
}

/// Rewrites each UTF-8 `range` of REPL diagnostic events whose `path` resolves
/// to a source in `sources` (including `<repl:N>` and query files) to UTF-16
/// offsets `from`, `to`, and `at` (`line:column` from 1).
pub(crate) fn positions_in_sources(sources: &SourceMap, events: &mut Value) {
    let Some(events) = events.as_array_mut() else {
        return;
    };
    let lookup = |path: &str| -> Option<&str> {
        sources
            .files()
            .filter(|f| f.path == path)
            .last()
            .map(|f| f.text.as_str())
    };
    for event in events {
        if let Some((text, start)) = convert_with_lookup(&lookup, event) {
            event["at"] = Value::String(line_column(text, start));
        }
        for key in ["related", "fixes"] {
            for item in event[key].as_array_mut().into_iter().flatten() {
                let _ = convert_with_lookup(&lookup, item);
                for edit in item["edits"].as_array_mut().into_iter().flatten() {
                    let _ = convert_with_lookup(&lookup, edit);
                }
            }
        }
    }
}

fn convert_with_lookup<'a>(
    lookup: &impl Fn(&str) -> Option<&'a str>,
    located: &mut Value,
) -> Option<(&'a str, u32)> {
    let path = located["path"].as_str()?;
    let text = lookup(path)?;
    let start = convert_in_text(text, located)?;
    Some((text, start))
}

/// [`positions`] for one object with `path` and `range`; the UTF-8 start of
/// its range when it is in the module.
fn convert(expected_path: &str, text: &str, located: &mut Value) -> Option<u32> {
    if located["path"].as_str() != Some(expected_path) {
        return None;
    }
    convert_in_text(text, located)
}

fn convert_in_text(text: &str, located: &mut Value) -> Option<u32> {
    let range = located.get("range")?;
    let start = u32::try_from(range["start"].as_u64()?).ok()?;
    let end = u32::try_from(range["end"].as_u64()?).ok()?;
    located["from"] = json!(utf16_offset(text, start));
    located["to"] = json!(utf16_offset(text, end));
    Some(start)
}

/// The UTF-16 offset of the UTF-8 offset `byte` of `text`.
#[must_use]
pub fn utf16_offset(text: &str, byte: u32) -> u32 {
    let byte = floor_boundary(text, byte as usize);
    u32::try_from(text[..byte].encode_utf16().count()).unwrap_or(u32::MAX)
}

/// The UTF-8 offset of the UTF-16 offset `unit` of `text`; inside a
/// surrogate pair, the start of its character.
#[must_use]
pub fn byte_offset(text: &str, unit: u32) -> u32 {
    let mut units = 0;
    for (i, c) in text.char_indices() {
        units += c.len_utf16();
        if units > unit as usize {
            return u32::try_from(i).unwrap_or(u32::MAX);
        }
    }
    u32::try_from(text.len()).unwrap_or(u32::MAX)
}

fn floor_boundary(text: &str, byte: usize) -> usize {
    let mut byte = byte.min(text.len());
    while !text.is_char_boundary(byte) {
        byte -= 1;
    }
    byte
}

/// `line:column` from 1 of the UTF-8 offset `byte`, the column in UTF-16.
fn line_column(text: &str, byte: u32) -> String {
    let before = &text[..floor_boundary(text, byte as usize)];
    let line = before.matches('\n').count() + 1;
    let column = before
        .rsplit('\n')
        .next()
        .unwrap_or("")
        .encode_utf16()
        .count()
        + 1;
    format!("{line}:{column}")
}
