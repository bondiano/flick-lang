//! Source maps, version 3: each mapped position of the generated code
//! points at the start of the Flick node it comes from. The JS emitter and
//! external backends write them.

use std::collections::{BTreeMap, HashMap};

use flick_ir::{FileId, Span};

/// A mapped position: the 0-based line and column of the generated code,
/// the span of the Flick node it comes from and, at the name of a
/// top-level value, its Flick name. Mappings come in generated order.
pub type Mapping = (u32, u32, Span, Option<String>);

/// The `.map` JSON for `mappings` of the code written to `file`;
/// `source_path` gives the path of a source as the map refers to it, and
/// `source_position` the 0-based line and column a span starts at.
pub fn source_map(
    file: &str,
    mappings: &[Mapping],
    source_path: &dyn Fn(FileId) -> String,
    source_position: &dyn Fn(Span) -> (u32, usize),
) -> String {
    let mut files: BTreeMap<FileId, usize> = BTreeMap::new();
    let mut paths: Vec<String> = Vec::new();
    // names in the order they first appear, each with its index
    let mut names: Vec<&str> = Vec::new();
    let mut indices: HashMap<&str, i64> = HashMap::new();
    for (_, _, span, name) in mappings {
        files.entry(span.file).or_insert_with(|| {
            paths.push(source_path(span.file));
            paths.len() - 1
        });
        if let Some(name) = name {
            indices.entry(name.as_str()).or_insert_with(|| {
                names.push(name);
                i64::try_from(names.len() - 1).unwrap_or(i64::MAX)
            });
        }
    }
    let mut encoded = String::new();
    let mut line = 0;
    let (mut prev_col, mut prev_src, mut prev_line, mut prev_src_col) = (0i64, 0i64, 0i64, 0i64);
    let mut prev_name = 0i64;
    let mut first = true;
    for (gen_line, gen_col, span, name) in mappings {
        while line < *gen_line {
            encoded.push(';');
            line += 1;
            prev_col = 0;
            first = true;
        }
        if !first {
            encoded.push(',');
        }
        first = false;
        let (src_line, src_col) = source_position(*span);
        let src = i64::try_from(files[&span.file]).unwrap_or(i64::MAX);
        let (gen_col, src_line, src_col) = (
            i64::from(*gen_col),
            i64::from(src_line),
            i64::try_from(src_col).unwrap_or(i64::MAX),
        );
        for delta in [
            gen_col - prev_col,
            src - prev_src,
            src_line - prev_line,
            src_col - prev_src_col,
        ] {
            vlq(delta, &mut encoded);
        }
        (prev_col, prev_src, prev_line, prev_src_col) = (gen_col, src, src_line, src_col);
        if let Some(name) = name {
            let index = indices[name.as_str()];
            vlq(index - prev_name, &mut encoded);
            prev_name = index;
        }
    }
    let map = serde_json::json!({
        "version": 3,
        "file": file,
        "sources": paths,
        "names": names,
        "mappings": encoded,
    });
    map.to_string() + "\n"
}

fn vlq(value: i64, out: &mut String) {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut v = if value < 0 {
        ((-value) << 1) | 1
    } else {
        value << 1
    };
    loop {
        let mut digit = usize::try_from(v & 31).unwrap_or(0);
        v >>= 5;
        if v > 0 {
            digit |= 32;
        }
        out.push(DIGITS[digit] as char);
        if v == 0 {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::{FileId, Span};

    use super::{Mapping, source_map};

    /// The names of a map are listed once each, in the order they first
    /// appear, and each mapping refers to its name by that index.
    #[test]
    fn thousands_of_names_are_listed_once_in_first_appearance_order() {
        let span = Span {
            file: FileId::new(0),
            start: 0,
            end: 1,
        };
        let distinct = 5000;
        let mappings: Vec<Mapping> = (0..2 * distinct)
            .map(|i| (i, 0, span, Some(format!("v{}", (i * 7) % distinct))))
            .collect();
        let map = source_map("out.js", &mappings, &|_| "a.fl".into(), &|_| (0, 0));
        let json: serde_json::Value = serde_json::from_str(&map).expect("JSON");
        let names: Vec<&str> = (json["names"].as_array().expect("names").iter())
            .map(|n| n.as_str().expect("name"))
            .collect();
        let expected: Vec<String> = (0..distinct)
            .map(|i| format!("v{}", (i * 7) % distinct))
            .collect();
        assert_eq!(names, expected);
        // each line has one mapping: [column, source, line, column, name delta]
        let mut index = 0_i64;
        for (line, segment) in json["mappings"]
            .as_str()
            .expect("mappings")
            .split(';')
            .enumerate()
        {
            let fields = decode(segment);
            index += fields[4];
            let name = format!("v{}", (line as u64 * 7) % u64::from(distinct));
            assert_eq!(
                names[usize::try_from(index).expect("index")],
                name,
                "line {line}"
            );
        }
    }

    fn decode(segment: &str) -> Vec<i64> {
        const DIGITS: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let (mut values, mut value, mut shift) = (Vec::new(), 0_i64, 0);
        for c in segment.chars() {
            let digit = i64::try_from(DIGITS.find(c).expect("base64")).expect("digit");
            value |= (digit & 31) << shift;
            if digit & 32 == 0 {
                values.push(if value & 1 == 1 {
                    -(value >> 1)
                } else {
                    value >> 1
                });
                (value, shift) = (0, 0);
            } else {
                shift += 5;
            }
        }
        values
    }

    #[test]
    fn vlq_matches_the_reference_encoding() {
        let mut out = String::new();
        for v in [0, 1, -1, 15, 16, -17, 1000] {
            super::vlq(v, &mut out);
            out.push(' ');
        }
        assert_eq!(out, "A C D e gB jB w+B ");
    }
}
