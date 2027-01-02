use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use super::*;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("flick crate lives inside the repository root")
        .to_path_buf()
}

/// Extracts quoted `"runtime/..."` asset paths from a `const NAME: &[(&str, &str)] = &[ ... ];`
/// block in `backends/native/src/runtime_assets_files.rs`.
fn parse_native_asset_paths(src: &str, const_name: &str) -> Vec<String> {
    let marker = format!("const {const_name}:");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in runtime_assets_files.rs"));
    let rest = &src[start..];
    let end = rest
        .find("];")
        .unwrap_or_else(|| panic!("unterminated `{const_name}` slice"));
    let block = &rest[..end];
    let mut out = Vec::new();
    for line in block.lines() {
        if let Some(pos) = line.find("\"runtime/") {
            let after = &line[pos + 1..];
            if let Some(end_quote) = after.find('"') {
                out.push(after[..end_quote].to_owned());
            }
        }
    }
    out
}

#[test]
fn embedded_runtime_tables_match_native_backend_assets() {
    let root = repo_root();
    let backend_assets =
        fs::read_to_string(root.join("backends/native/src/runtime_assets_files.rs"))
            .expect("read backends/native/src/runtime_assets_files.rs");

    let expected_headers = parse_native_asset_paths(&backend_assets, "ALL_HEADERS");
    let expected_native = parse_native_asset_paths(&backend_assets, "NATIVE_UNITS");
    let expected_wasm = parse_native_asset_paths(&backend_assets, "WASM32_UNITS");

    let actual_headers: Vec<&str> = RUNTIME_HEADERS.iter().map(|(p, _)| *p).collect();
    let actual_native: Vec<&str> = NATIVE_RUNTIME_UNITS.iter().map(|(p, _)| *p).collect();
    let actual_wasm: Vec<&str> = WASM32_RUNTIME_UNITS.iter().map(|(p, _)| *p).collect();

    assert_eq!(
        actual_headers, expected_headers,
        "RUNTIME_HEADERS must match backends/native ALL_HEADERS in exact order"
    );
    assert_eq!(
        actual_native, expected_native,
        "NATIVE_RUNTIME_UNITS must match backends/native NATIVE_UNITS in exact order"
    );
    assert_eq!(
        actual_wasm, expected_wasm,
        "WASM32_RUNTIME_UNITS must match backends/native WASM32_UNITS in exact order"
    );

    // Every header file under backends/native/runtime/include/ must be embedded.
    let header_set: BTreeSet<&str> = actual_headers.iter().copied().collect();
    let include_dir = root.join("backends/native/runtime/include");
    for entry in fs::read_dir(&include_dir).expect("read runtime/include directory") {
        let entry = entry.expect("dir entry");
        let name = entry.file_name().to_string_lossy().into_owned();
        if Path::new(&name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("h"))
        {
            let expected = format!("runtime/include/{name}");
            assert!(
                header_set.contains(expected.as_str()),
                "header `{expected}` exists in runtime/include/ but is missing from RUNTIME_HEADERS"
            );
        }
    }
}

#[test]
fn embedded_runtime_sources_resolve_all_local_includes() {
    let headers: BTreeSet<&str> = RUNTIME_HEADERS
        .iter()
        .filter_map(|(path, _)| path.strip_prefix("runtime/include/"))
        .collect();
    assert!(!headers.is_empty(), "RUNTIME_HEADERS must not be empty");

    for (path, body) in RUNTIME_HEADERS
        .iter()
        .chain(NATIVE_RUNTIME_UNITS)
        .chain(WASM32_RUNTIME_UNITS)
    {
        for line in body.lines() {
            let trimmed = line.trim_start();
            if let Some(rest) = trimmed.strip_prefix("#include")
                && let Some(quoted) = rest.trim_start().strip_prefix('"')
                && let Some(end) = quoted.find('"')
            {
                let inc = &quoted[..end];
                assert!(
                    headers.contains(inc),
                    "`{path}` includes local header `\"{inc}\"` which is missing from RUNTIME_HEADERS"
                );
            }
        }
    }
}

#[test]
fn sealed_runtime_archive_rejects_corruption_or_target_swap() {
    let linux_spec = RuntimeArchiveSpec {
        triple: "x86_64-unknown-linux-gnu".into(),
        clang_opt: "-O2".into(),
        lto: "none".into(),
        debug_info: "line-tables".into(),
        is_wasm: false,
        clang_version: "clang version 19.0.0".into(),
    };
    let wasm_spec = RuntimeArchiveSpec {
        triple: "wasm32-unknown-unknown".into(),
        clang_opt: "-O2".into(),
        lto: "none".into(),
        debug_info: "none".into(),
        is_wasm: true,
        clang_version: "clang version 19.0.0".into(),
    };
    assert_ne!(linux_spec.guest_key(), wasm_spec.guest_key());
    assert_ne!(linux_spec.storage_name(), wasm_spec.storage_name());

    let synthetic_archive = b"!<arch>\nsynthetic-archive-payload-for-seal-test".to_vec();
    assert!(valid_archive_bytes(&synthetic_archive));
    assert!(!valid_archive_bytes(b"not-an-archive"));

    let tmp = env::temp_dir().join(format!("flick-rt-archive-seal-test-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let name = linux_spec.storage_name();
    let sealed_path = tmp.join(&name);
    verified::write(&sealed_path, ARCHIVE_KIND, &name, synthetic_archive.clone())
        .expect("seal archive");
    assert_eq!(
        verified::read(&sealed_path, ARCHIVE_KIND, &name, ARCHIVE_LIMIT).as_deref(),
        Some(synthetic_archive.as_slice())
    );

    // Swapping target name refuses reuse.
    assert!(
        verified::read(
            &sealed_path,
            ARCHIVE_KIND,
            &wasm_spec.storage_name(),
            ARCHIVE_LIMIT
        )
        .is_none()
    );

    // Flipping 1 byte corrupts the verified archive and refuses reuse.
    let mut damaged = fs::read(&sealed_path).expect("read sealed");
    damaged[16] ^= 0xFF;
    fs::write(&sealed_path, &damaged).expect("write damaged");
    assert!(verified::read(&sealed_path, ARCHIVE_KIND, &name, ARCHIVE_LIMIT).is_none());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
#[ignore = "needs clang and llvm-ar"]
fn runtime_archive_builds_with_host_clang_and_llvm_ar() {
    let clang = Path::new("clang");
    let llvm_ar = Path::new("llvm-ar");
    let clang_version = host_clang_version(clang)
        .expect("clang must be installed on PATH to build the embedded runtime archive");
    let ar_out = Command::new(llvm_ar)
        .arg("--version")
        .output()
        .expect("llvm-ar must be installed on PATH to build the embedded runtime archive");
    assert!(
        ar_out.status.success(),
        "llvm-ar --version failed: {}",
        String::from_utf8_lossy(&ar_out.stderr).trim()
    );

    let linux_spec = RuntimeArchiveSpec {
        triple: "x86_64-unknown-linux-gnu".into(),
        clang_opt: "-O2".into(),
        lto: "none".into(),
        debug_info: "line-tables".into(),
        is_wasm: false,
        clang_version: clang_version.clone(),
    };
    let wasm_spec = RuntimeArchiveSpec {
        triple: "wasm32-unknown-unknown".into(),
        clang_opt: "-O2".into(),
        lto: "none".into(),
        debug_info: "none".into(),
        is_wasm: true,
        clang_version,
    };

    let linux_a = build_archive(&linux_spec, clang, llvm_ar).expect("build linux archive");
    assert!(valid_archive_bytes(&linux_a));
    let linux_a_again = build_archive(&linux_spec, clang, llvm_ar).expect("deterministic rebuild");
    assert_eq!(
        linux_a, linux_a_again,
        "archive build must be deterministic"
    );
    let folder = b"flick-rt-archive";
    assert!(
        !linux_a.windows(folder.len()).any(|at| at == folder),
        "the folder an archive was compiled in is no part of it"
    );

    let wasm_a = build_archive(&wasm_spec, clang, llvm_ar).expect("build wasm32 archive");
    assert!(valid_archive_bytes(&wasm_a));
}
