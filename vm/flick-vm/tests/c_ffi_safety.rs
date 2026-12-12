//! Source-tree audit tests for `flick-vm`:
//! 1. Every `.rs` file in `vm/flick-vm/` stays at or under the 20,000-byte limit.
//! 2. Only `vm/flick-vm/src/ffi/raw.rs` may contain `allow(unsafe_code)` or `unsafe` blocks,
//!    and every `unsafe` block in `raw.rs` must carry an adjacent `// SAFETY:` comment.

use std::fs;
use std::path::{Path, PathBuf};

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()));
    for entry in entries {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

/// Strips `//` line comments, `/* ... */` block comments, and `"..."` string literals
/// so identifier/attribute scans inspect actual Rust tokens rather than prose.
fn strip_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i + 1 < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        if bytes[i] == b'"' {
            out.push(' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn contains_unsafe_keyword_token(code_only: &str) -> bool {
    let bytes = code_only.as_bytes();
    let kw = b"unsafe";
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0;
    while i + kw.len() <= bytes.len() {
        if &bytes[i..i + kw.len()] == kw {
            let prev_ident = i > 0 && is_ident(bytes[i - 1]);
            let next_ident = i + kw.len() < bytes.len() && is_ident(bytes[i + kw.len()]);
            if !prev_ident && !next_ident {
                return true;
            }
        }
        i += 1;
    }
    false
}

#[test]
fn every_rs_file_in_flick_vm_stays_within_20000_bytes() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    collect_rs_files(root, &mut files);
    files.sort();
    let mut violations = Vec::new();
    for path in files {
        let len = fs::metadata(&path).expect("metadata").len();
        if len > 20_000 {
            violations.push(format!(
                "{} ({len} bytes > 20000)",
                path.strip_prefix(root).unwrap_or(&path).display()
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "flick-vm .rs files exceeding 20,000-byte limit:\n{}",
        violations.join("\n")
    );
}

#[test]
fn unsafe_code_is_isolated_to_ffi_raw_rs_with_safety_comments() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let raw_rs = root.join("ffi/raw.rs");
    let mut files = Vec::new();
    collect_rs_files(&root, &mut files);
    files.sort();

    for path in &files {
        let src = fs::read_to_string(path).expect("read source");
        let stripped = strip_comments_and_strings(&src);
        let compact: String = stripped.chars().filter(|c| !c.is_whitespace()).collect();
        if path == &raw_rs {
            assert!(
                compact.contains("#![allow(unsafe_code)]"),
                "ffi/raw.rs must carry #![allow(unsafe_code)]"
            );
            let lines: Vec<&str> = src.lines().collect();
            for (idx, line) in lines.iter().enumerate() {
                let code_line = strip_comments_and_strings(line);
                if contains_unsafe_keyword_token(&code_line)
                    && !code_line.contains("allow(unsafe_code)")
                {
                    let window_start = idx.saturating_sub(6);
                    let has_safety = lines[window_start..=idx]
                        .iter()
                        .any(|prev| prev.contains("// SAFETY:"));
                    assert!(
                        has_safety,
                        "unsafe at ffi/raw.rs:{} lacks a preceding `// SAFETY:` comment: {line}",
                        idx + 1
                    );
                }
            }
        } else {
            let rel = path.strip_prefix(&root).unwrap_or(path).display();
            assert!(
                !compact.contains("allow(unsafe_code)"),
                "{rel} must not contain allow(unsafe_code)"
            );
            assert!(
                !contains_unsafe_keyword_token(&stripped),
                "{rel} must not contain `unsafe` tokens outside ffi/raw.rs"
            );
        }
    }
}
