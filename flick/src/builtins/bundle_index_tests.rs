use std::{env, fs, process};

use flick_core::build;

use super::*;
use crate::builtins::bundle_write::encode_indexed;
use crate::builtins::implicit_hash;

fn temp_bundle_path(tag: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("flick-ir-v2-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    dir.join("test.ir.v2.cbor")
}

#[test]
fn indexed_bundle_decodes_single_module_and_matches_source() {
    let bundle = build::builtin_bundle_of(false);
    let path = temp_bundle_path("single");
    let action = "test.ir.v2.cbor";
    let encoded = encode_indexed(bundle, false, action).expect("encode v2");
    fs::write(&path, &encoded).expect("write v2");

    let reader = IndexedBundleReader::open(&path, action, Some(implicit_hash()), false)
        .expect("open v2 header");
    assert_eq!(reader.edges().len(), bundle.modules.len());
    assert!(
        reader.file_len() > 100_000,
        "full stdlib bundle is non-trivial"
    );

    let prelude_idx = bundle
        .modules
        .iter()
        .position(|m| m.name == "Prelude")
        .expect("Prelude module");
    let single = reader.load_module(prelude_idx).expect("load single module");
    assert_eq!(single.module.name, "Prelude");
    assert_eq!(single.source.name, bundle.sources[prelude_idx].name);
    assert_eq!(single.source.text, bundle.sources[prelude_idx].text);
    assert_eq!(**single.declarations, *bundle.declarations[prelude_idx]);

    let meta = &reader.header.sections[prelude_idx];
    let single_bytes = u64::from(meta.ir_len) + u64::from(meta.decl_len);
    assert!(
        single_bytes * 10 < reader.file_len(),
        "loading one module ({single_bytes} B) must read a small fraction of full bundle ({} B)",
        reader.file_len()
    );

    let full = reader.load_all().expect("load full bundle");
    assert_eq!(full.modules, bundle.modules);
    assert_eq!(full.alternatives, bundle.alternatives);
    // the first use of the declarations can come after another compiler has
    // removed the file from the cache they share
    let _ = fs::remove_dir_all(path.parent().expect("parent"));
    assert_eq!(*full.declarations, *bundle.declarations);
}

#[test]
fn corrupting_one_section_refuses_only_that_section_and_keeps_others_valid() {
    let bundle = build::builtin_bundle_of(false);
    let path = temp_bundle_path("corrupt-section");
    let action = "test.ir.v2.cbor";
    let mut encoded = encode_indexed(bundle, false, action).expect("encode v2");
    fs::write(&path, &encoded).expect("write v2");

    let reader = IndexedBundleReader::open(&path, action, Some(implicit_hash()), false)
        .expect("open v2 header");
    let target_idx = 0usize;
    let healthy_idx = 1usize;
    let abs_byte =
        usize::try_from(reader.payload_base + reader.header.sections[target_idx].ir_offset)
            .expect("offset fits usize");
    encoded[abs_byte] ^= 0xFF;
    fs::write(&path, &encoded).expect("write corrupted v2");

    let reader2 = IndexedBundleReader::open(&path, action, Some(implicit_hash()), false)
        .expect("header intact");
    assert!(
        reader2.load_module(target_idx).is_none(),
        "corrupted module section must be refused"
    );
    assert!(
        reader2.load_module(healthy_idx).is_some(),
        "uncorrupted sibling section remains readable"
    );
    assert!(
        reader2.load_all().is_none(),
        "full bundle load must refuse when any section is corrupt"
    );

    let _ = fs::remove_dir_all(path.parent().expect("parent"));
}

#[test]
fn swapping_std_hash_mode_or_header_bytes_refuses_incompatible_reuse() {
    let bundle = build::builtin_bundle_of(false);
    let path = temp_bundle_path("mismatch");
    let action = "test.ir.v2.cbor";
    let mut encoded = encode_indexed(bundle, false, action).expect("encode v2");
    fs::write(&path, &encoded).expect("write v2");

    assert!(
        IndexedBundleReader::open(&path, action, Some("0000deadbeef"), false).is_none(),
        "swapped std source hash must be refused"
    );
    assert!(
        IndexedBundleReader::open(&path, action, Some(implicit_hash()), true).is_none(),
        "swapped stages_by_class must be refused"
    );
    assert!(
        IndexedBundleReader::open(&path, "other-action.cbor", Some(implicit_hash()), false)
            .is_none(),
        "swapped filename/action must be refused"
    );

    // Flip 1 byte in header CBOR.
    encoded[14] ^= 0x01;
    fs::write(&path, &encoded).expect("write corrupt header");
    assert!(
        IndexedBundleReader::open(&path, action, Some(implicit_hash()), false).is_none(),
        "corrupted header must be refused"
    );

    let _ = fs::remove_dir_all(path.parent().expect("parent"));
}
