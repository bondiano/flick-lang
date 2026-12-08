//! UTF-8 to UTF-16 offset conversion for browser editor diagnostics and queries.

use std::collections::HashMap;

use flick_core::source::SourceMap;
use serde_json::{Value, json};

use crate::DISPLAYED;

/// Incremental UTF-8 byte offset -> UTF-16 code unit offset converter.
///
/// Uses an O(1) fast path when the underlying text is pure ASCII and maintains
/// a monotonic cursor for non-ASCII text so sorted tokens/events convert in
/// O(N) total time instead of O(events * N). Backward jumps remain safe and
/// scan only the delta.
pub(crate) struct Utf16Cursor<'a> {
    text: &'a str,
    is_ascii: bool,
    byte: usize,
    utf16: usize,
}

impl<'a> Utf16Cursor<'a> {
    #[must_use]
    pub(crate) fn new(text: &'a str) -> Self {
        Self {
            text,
            is_ascii: text.is_ascii(),
            byte: 0,
            utf16: 0,
        }
    }

    pub(crate) fn offset(&mut self, byte: u32) -> u32 {
        let clamped = (byte as usize).min(self.text.len());
        if self.is_ascii {
            return u32::try_from(clamped).unwrap_or(u32::MAX);
        }
        let target = floor_boundary(self.text, clamped);
        if target > self.byte {
            self.utf16 += count_utf16(&self.text[self.byte..target]);
            self.byte = target;
        } else if target < self.byte {
            if target <= self.byte - target {
                self.utf16 = count_utf16(&self.text[..target]);
            } else {
                self.utf16 -= count_utf16(&self.text[target..self.byte]);
            }
            self.byte = target;
        }
        u32::try_from(self.utf16).unwrap_or(u32::MAX)
    }
}

/// Counts UTF-16 code units in a valid UTF-8 slice without `encode_utf16`.
#[inline]
fn count_utf16(slice: &str) -> usize {
    let mut units = 0usize;
    for &b in slice.as_bytes() {
        if (b & 0xC0) != 0x80 {
            units += 1 + usize::from(b >= 0xF0);
        }
    }
    units
}

/// Rewrites each UTF-8 `range` in the module `text` of the diagnostic events
/// `events`, theirs, their related notes' and their fixes' edits, to UTF-16
/// offsets `from` and `to`; an event of the module also gets `at`, its
/// `line:column` from 1. Ranges in the built-in modules stay as they are.
pub fn positions(text: &str, events: &mut Value) {
    let Some(events) = events.as_array_mut() else {
        return;
    };
    let mut cursor = Utf16Cursor::new(text);
    for event in events {
        let start = convert(DISPLAYED, &mut cursor, event);
        if let Some(start) = start {
            event["at"] = Value::String(line_column(text, start));
        }
        for key in ["related", "fixes"] {
            for item in event[key].as_array_mut().into_iter().flatten() {
                convert(DISPLAYED, &mut cursor, item);
                for edit in item["edits"].as_array_mut().into_iter().flatten() {
                    convert(DISPLAYED, &mut cursor, edit);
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
    let mut cursors: HashMap<&str, (&str, Utf16Cursor<'_>)> = HashMap::new();
    for event in events {
        if let Some((text, start)) = convert_with_lookup(sources, &mut cursors, event) {
            event["at"] = Value::String(line_column(text, start));
        }
        for key in ["related", "fixes"] {
            for item in event[key].as_array_mut().into_iter().flatten() {
                let _ = convert_with_lookup(sources, &mut cursors, item);
                for edit in item["edits"].as_array_mut().into_iter().flatten() {
                    let _ = convert_with_lookup(sources, &mut cursors, edit);
                }
            }
        }
    }
}

fn convert_with_lookup<'a>(
    sources: &'a SourceMap,
    cursors: &mut HashMap<&'a str, (&'a str, Utf16Cursor<'a>)>,
    located: &mut Value,
) -> Option<(&'a str, u32)> {
    let (start, end) = {
        let range = located.get("range")?;
        let start = u32::try_from(range["start"].as_u64()?).ok()?;
        let end = u32::try_from(range["end"].as_u64()?).ok()?;
        (start, end)
    };
    let path = located["path"].as_str()?;
    let (text, cursor) = if let Some(entry) = cursors.get_mut(path) {
        entry
    } else {
        let file = sources.files().filter(|f| f.path == path).last()?;
        let text = file.text.as_str();
        cursors
            .entry(file.path.as_str())
            .or_insert_with(|| (text, Utf16Cursor::new(text)))
    };
    let text = *text;
    let from = cursor.offset(start);
    let to = cursor.offset(end);
    located["from"] = json!(from);
    located["to"] = json!(to);
    Some((text, start))
}

/// [`positions`] for one object with `path` and `range`; the UTF-8 start of
/// its range when it is in the module.
fn convert(expected_path: &str, cursor: &mut Utf16Cursor<'_>, located: &mut Value) -> Option<u32> {
    if located["path"].as_str() != Some(expected_path) {
        return None;
    }
    convert_in_text(cursor, located)
}

fn convert_in_text(cursor: &mut Utf16Cursor<'_>, located: &mut Value) -> Option<u32> {
    let range = located.get("range")?;
    let start = u32::try_from(range["start"].as_u64()?).ok()?;
    let end = u32::try_from(range["end"].as_u64()?).ok()?;
    located["from"] = json!(cursor.offset(start));
    located["to"] = json!(cursor.offset(end));
    Some(start)
}

/// The UTF-16 offset of the UTF-8 offset `byte` of `text`.
#[must_use]
pub fn utf16_offset(text: &str, byte: u32) -> u32 {
    let clamped = (byte as usize).min(text.len());
    if text.is_ascii() {
        return u32::try_from(clamped).unwrap_or(u32::MAX);
    }
    let byte = floor_boundary(text, clamped);
    u32::try_from(count_utf16(&text[..byte])).unwrap_or(u32::MAX)
}

/// The UTF-8 offset of the UTF-16 offset `unit` of `text`; inside a
/// surrogate pair, the start of its character.
#[must_use]
pub fn byte_offset(text: &str, unit: u32) -> u32 {
    if text.is_ascii() {
        return u32::try_from((unit as usize).min(text.len())).unwrap_or(u32::MAX);
    }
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
    let clamped = (byte as usize).min(text.len());
    if text.is_ascii() {
        let before_str = &text[..clamped];
        let before = before_str.as_bytes();
        let line = before_str.matches('\n').count() + 1;
        let column = before
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(clamped, |pos| clamped - pos - 1)
            + 1;
        return format!("{line}:{column}");
    }
    let before = &text[..floor_boundary(text, clamped)];
    let line = before.matches('\n').count() + 1;
    let last_line = before.rsplit('\n').next().unwrap_or("");
    let column = count_utf16(last_line) + 1;
    format!("{line}:{column}")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference_utf16(text: &str, byte: usize) -> u32 {
        let clamped = floor_boundary(text, byte);
        u32::try_from(text[..clamped].encode_utf16().count()).expect("fits u32")
    }

    #[test]
    fn ascii_fast_paths_match_reference() {
        let ascii = "line1\nline2\n  hello world!\n";
        let mut cursor = Utf16Cursor::new(ascii);
        for b in 0..=(ascii.len() + 4) {
            let b32 = u32::try_from(b).expect("small");
            let expected = b.min(ascii.len());
            assert_eq!(utf16_offset(ascii, b32) as usize, expected);
            assert_eq!(cursor.offset(b32) as usize, expected);
            assert_eq!(byte_offset(ascii, b32) as usize, expected);
        }
        assert_eq!(line_column(ascii, 0), "1:1");
        assert_eq!(line_column(ascii, 6), "2:1");
        assert_eq!(line_column(ascii, 14), "3:3");
    }

    #[test]
    fn utf16_cursor_matches_reference_forward_backward_and_mid_codepoint() {
        let text = "abc привет 😀\nnext ёж 𝄞 end";
        let mut cursor = Utf16Cursor::new(text);

        // Forward sweep across every byte index (including mid-UTF-8 bytes).
        for b in 0..=(text.len() + 3) {
            let b32 = u32::try_from(b).expect("small");
            let expected = reference_utf16(text, b);
            assert_eq!(cursor.offset(b32), expected, "forward byte {b}");
            assert_eq!(utf16_offset(text, b32), expected, "oneshot byte {b}");
        }

        // Backward sweep and mixed non-monotonic jumps (both near 0 and near cursor).
        let probes = [
            text.len() - 1,
            text.find("ёж").expect("ёж"),
            text.find('😀').expect("😀") + 2,
            text.find("next").expect("next"),
            text.find('𝄞').expect("𝄞") + 1,
            3,
            text.len(),
            0,
            text.find("привет").expect("привет"),
        ];
        for b in probes {
            let b32 = u32::try_from(b).expect("small");
            let expected = reference_utf16(text, b);
            assert_eq!(cursor.offset(b32), expected, "jump byte {b}");
        }
    }

    #[test]
    fn positions_in_sources_handles_multiple_files_and_out_of_order_edits() {
        let mut sources = SourceMap::default();
        let src_a = "let a = \"😀\"\nlet b = x";
        let src_b = "// привет 𝄞\nlet c = y";
        let _ = sources.add("a.fl", src_a);
        let _ = sources.add("b.fl", src_b);

        let a_x = src_a.find('x').expect("x");
        let a_let = src_a.find("let a").expect("let a");
        let b_y = src_b.find('y').expect("y");
        let mut events = json!([
            {
                "path": "a.fl",
                "range": { "start": a_x, "end": a_x + 1 },
                "fixes": [{
                    "edits": [
                        { "path": "a.fl", "range": { "start": a_let, "end": a_let + 3 } },
                        { "path": "b.fl", "range": { "start": b_y, "end": b_y + 1 } }
                    ]
                }]
            }
        ]);
        positions_in_sources(&sources, &mut events);
        assert_eq!(events[0]["from"], reference_utf16(src_a, a_x));
        assert_eq!(events[0]["at"], "2:9");
        assert_eq!(
            events[0]["fixes"][0]["edits"][0]["from"],
            reference_utf16(src_a, a_let)
        );
        assert_eq!(
            events[0]["fixes"][0]["edits"][1]["from"],
            reference_utf16(src_b, b_y)
        );
    }

    #[test]
    fn utf16_cursor_differential_probe_across_adversarial_non_ascii_inputs() {
        let inputs = [
            "",
            "pure ascii\r\nwith crlf\nand tabs",
            "😀",
            "😀𝄞🏳️‍🌈",
            "a\r\nпривет\r\n😀\r\n雪\r\n𝄞b",
            "e\u{0301}x\u{200d}y😀z",
            &"😀привет_雪𝄞a".repeat(25),
        ];
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for text in inputs {
            let max_probe = text.len() + 8;
            let mut cursor = Utf16Cursor::new(text);

            // Monotonic forward sweep with duplicates.
            for b in 0..=max_probe {
                let b32 = u32::try_from(b).expect("small");
                let expected = reference_utf16(text, b);
                assert_eq!(cursor.offset(b32), expected, "forward b={b}");
                assert_eq!(cursor.offset(b32), expected, "duplicate b={b}");
                assert_eq!(utf16_offset(text, b32), expected, "oneshot b={b}");
            }

            // Monotonic backward sweep with duplicates.
            for b in (0..=max_probe).rev() {
                let b32 = u32::try_from(b).expect("small");
                let expected = reference_utf16(text, b);
                assert_eq!(cursor.offset(b32), expected, "backward b={b}");
                assert_eq!(cursor.offset(b32), expected, "backward dup b={b}");
            }

            // 256 random non-monotonic jumps (including mid-UTF-8, 0, len, past-EOF).
            for _ in 0..256 {
                let b = usize::try_from(next_u64() % ((max_probe as u64) + 1)).expect("small");
                let b32 = u32::try_from(b).expect("small");
                let expected = reference_utf16(text, b);
                assert_eq!(cursor.offset(b32), expected, "random b={b}");
            }
        }

        // `positions` handles CRLF and non-ASCII lines accurately.
        let crlf_text = "let a = \"😀\"\r\nlet b = \"привет\"\r\nlet c = 1";
        let c_pos = crlf_text.find("let c").expect("let c");
        let mut events = json!([{
            "path": DISPLAYED,
            "range": { "start": c_pos, "end": c_pos + 5 }
        }]);
        positions(crlf_text, &mut events);
        assert_eq!(events[0]["from"], reference_utf16(crlf_text, c_pos));
        assert_eq!(events[0]["to"], reference_utf16(crlf_text, c_pos + 5));
        assert_eq!(events[0]["at"], "3:1");
    }
}
