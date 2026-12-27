use std::{env, fs, process};

use super::*;

#[test]
fn runtime_archive_builds_verifies_and_rejects_corruption_or_target_swap() {
    let clang = Path::new("clang");
    let llvm_ar = Path::new("llvm-ar");
    let Some(clang_version) = host_clang_version(clang) else {
        return;
    };
    if Command::new(llvm_ar).arg("--version").output().is_err() {
        return;
    }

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
    assert_ne!(linux_spec.guest_key(), wasm_spec.guest_key());
    assert_ne!(linux_spec.storage_name(), wasm_spec.storage_name());

    let linux_a = build_archive(&linux_spec, clang, llvm_ar).expect("build linux archive");
    assert!(valid_archive_bytes(&linux_a));
    let linux_a_again = build_archive(&linux_spec, clang, llvm_ar).expect("deterministic rebuild");
    assert_eq!(
        linux_a, linux_a_again,
        "archive build must be deterministic"
    );

    let wasm_a = build_archive(&wasm_spec, clang, llvm_ar).expect("build wasm32 archive");
    assert!(valid_archive_bytes(&wasm_a));

    let tmp = env::temp_dir().join(format!("flick-rt-archive-test-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    let name = linux_spec.storage_name();
    let sealed_path = tmp.join(&name);
    verified::write(&sealed_path, ARCHIVE_KIND, &name, linux_a.clone()).expect("seal archive");
    assert_eq!(
        verified::read(&sealed_path, ARCHIVE_KIND, &name, ARCHIVE_LIMIT).as_deref(),
        Some(linux_a.as_slice())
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
