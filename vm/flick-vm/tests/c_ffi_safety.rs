//! Source-tree audit tests for the Flick VM workspace crates:
//! 1. Every `.rs` file across
//!    `vm/{heap,core,stdlib,kernel,reference,engine,host,flick-vm}` stays at or
//!    under the 20,000-byte limit.
//! 2. Only the files of `UNSAFE_FILES` may contain `allow(unsafe_code)` or
//!    `unsafe`: every `unsafe` block or impl there carries an adjacent
//!    `// SAFETY:` comment, and every `unsafe fn` may state its contract in a
//!    `# Safety` section instead.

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

const VM_CRATES: &[&str] = &[
    "alloc",
    "map",
    "heap",
    "core",
    "stdlib",
    "kernel",
    "reference",
    "engine",
    "host",
    "flick-vm",
];

/// The audited files that may use `unsafe`.
const UNSAFE_FILES: &[&str] = &[
    "alloc/src/system.rs",
    "map/src/mapped.rs",
    "heap/src/reserve.rs",
    "host/src/ffi/raw.rs",
];

#[test]
fn every_rs_file_in_flick_vm_stays_within_20000_bytes() {
    let vm_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("vm workspace directory");
    let mut files = Vec::new();
    for crate_dir in VM_CRATES {
        collect_rs_files(&vm_root.join(crate_dir), &mut files);
    }
    files.sort();
    let mut violations = Vec::new();
    for path in files {
        let len = fs::metadata(&path).expect("metadata").len();
        if len > 20_000 {
            violations.push(format!(
                "{} ({len} bytes > 20000)",
                path.strip_prefix(vm_root).unwrap_or(&path).display()
            ));
        }
    }
    assert!(
        violations.is_empty(),
        "VM crate .rs files exceeding 20,000-byte limit:\n{}",
        violations.join("\n")
    );
}

#[test]
fn unsafe_code_is_isolated_to_audited_files_with_safety_comments() {
    let vm_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("vm workspace directory");
    let audited: Vec<PathBuf> = UNSAFE_FILES.iter().map(|file| vm_root.join(file)).collect();
    let mut files = Vec::new();
    for crate_dir in VM_CRATES {
        collect_rs_files(&vm_root.join(crate_dir).join("src"), &mut files);
    }
    files.sort();
    for path in &audited {
        assert!(files.contains(path), "expected to audit {}", path.display());
    }

    for path in &files {
        let src = fs::read_to_string(path).expect("read source");
        let stripped = strip_comments_and_strings(&src);
        let compact: String = stripped.chars().filter(|c| !c.is_whitespace()).collect();
        let rel = path.strip_prefix(vm_root).unwrap_or(path).display();
        if audited.contains(path) {
            assert!(
                compact.contains("#![allow(unsafe_code)]"),
                "{rel} must carry #![allow(unsafe_code)]"
            );
            let lines: Vec<&str> = src.lines().collect();
            for (idx, line) in lines.iter().enumerate() {
                let code_line = strip_comments_and_strings(line);
                if contains_unsafe_keyword_token(&code_line)
                    && !code_line.contains("allow(unsafe_code)")
                {
                    let declares_fn = code_line.contains("unsafe fn");
                    let window_start = idx.saturating_sub(6);
                    let has_safety = lines[window_start..=idx].iter().any(|prev| {
                        prev.contains("// SAFETY:")
                            || (declares_fn && prev.contains("/// # Safety"))
                    });
                    assert!(
                        has_safety,
                        "unsafe at {rel}:{} lacks a preceding `// SAFETY:` comment: {line}",
                        idx + 1
                    );
                }
            }
        } else {
            assert!(
                !compact.contains("allow(unsafe_code)"),
                "{rel} must not contain allow(unsafe_code)"
            );
            assert!(
                !contains_unsafe_keyword_token(&stripped),
                "{rel} must not contain `unsafe` tokens outside {UNSAFE_FILES:?}"
            );
        }
    }
}
