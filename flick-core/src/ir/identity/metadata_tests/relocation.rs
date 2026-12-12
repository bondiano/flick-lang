use std::path::{Path, PathBuf};

use super::{
    CompiledSnapshot, compile_snapshot, decode_source_map, emit_js_with_source_map,
    emit_js_with_source_map_into,
};
use crate::ir::identity::{DecodeLimits, NodePath, RemappedDebugLocations, SourceMetadata};

fn abs_root(subpath: &str) -> PathBuf {
    #[cfg(windows)]
    let mut path = PathBuf::from(r"C:\");
    #[cfg(not(windows))]
    let mut path = PathBuf::from("/");
    for segment in subpath.split('/').filter(|s| !s.is_empty()) {
        path.push(segment);
    }
    path
}

#[test]
fn relocated_checkout_reuses_semantic_objects_and_remaps_debug_and_diagnostic_paths() {
    let source = "\
module App.Main exposing (User(..), compute)

import Meta

/// Relocatable user record
type User = User { alpha : Int } deriving Meta.CliForm

/// Pure computation
compute : Int -> Int
let compute n = n + 10
";
    let root_a = abs_root("workspace-alpha/repo");
    let root_b = abs_root("var/builds/ci-runner-42/checkout-beta");

    let snap_a = compile_snapshot(&root_a, source, true, "compute");
    let snap_b = compile_snapshot(&root_b, source, true, "compute");

    // 1. Semantic objects and canonical SourceMetadata bytes are byte-identical across checkouts.
    assert_eq!(snap_a.def_id, snap_b.def_id);
    assert_eq!(snap_a.body_hash, snap_b.body_hash);
    assert_eq!(snap_a.body_bytes, snap_b.body_bytes);
    assert_eq!(snap_a.code_hash, snap_b.code_hash);
    assert_eq!(snap_a.iface_hash, snap_b.iface_hash);
    assert_eq!(snap_a.metadata.key, snap_b.metadata.key);
    assert_eq!(snap_a.metadata.key.relative_path(), "src/App/Main.fl");
    assert_eq!(snap_a.metadata, snap_b.metadata);

    let canonical_a = snap_a.metadata.encode_canonical().expect("encode A");
    let canonical_b = snap_b.metadata.encode_canonical().expect("encode B");
    assert_eq!(canonical_a, canonical_b);
    assert_eq!(
        snap_a.metadata.artifact_hash().expect("artifact hash A"),
        snap_b.metadata.artifact_hash().expect("artifact hash B")
    );
    let wire_lossy = String::from_utf8_lossy(&canonical_a);
    assert!(!wire_lossy.contains("workspace-alpha") && !wire_lossy.contains("checkout-beta"));

    // 2. Remapping the shared canonical metadata materializes paths for each checkout root.
    let shared = SourceMetadata::decode_canonical(&canonical_a, DecodeLimits::DEFAULT)
        .expect("decode shared metadata");
    let remapped_a = shared.remap_checkout_root(&root_a);
    let remapped_b = shared.remap_checkout_root(&root_b);
    assert_eq!(remapped_a.checkout_root, root_a);
    assert_eq!(remapped_b.checkout_root, root_b);
    assert_eq!(remapped_a.source_path, root_a.join("src/App/Main.fl"));
    assert_eq!(remapped_b.source_path, root_b.join("src/App/Main.fl"));
    assert_eq!(remapped_a.source_hash, remapped_b.source_hash);

    let decl_a = &remapped_a.decl_locations[&snap_a.def_id];
    let decl_b = &remapped_b.decl_locations[&snap_b.def_id];
    assert_eq!(decl_a.path, root_a.join("src/App/Main.fl"));
    assert_eq!(decl_b.path, root_b.join("src/App/Main.fl"));
    assert_eq!(decl_a.range, decl_b.range);
    assert_eq!(decl_a.position, decl_b.position);
    let expected_prefix_a = format!("{}:", remapped_a.source_path.display());
    let expected_prefix_b = format!("{}:", remapped_b.source_path.display());
    assert!(
        decl_a.diagnostic_label().starts_with(&expected_prefix_a),
        "got `{}` expected prefix `{expected_prefix_a}`",
        decl_a.diagnostic_label()
    );
    assert!(
        decl_b.diagnostic_label().starts_with(&expected_prefix_b),
        "got `{}` expected prefix `{expected_prefix_b}`",
        decl_b.diagnostic_label()
    );

    let node_path = NodePath::root(snap_a.def_id.clone());
    assert_eq!(
        remapped_a.node_locations[&node_path].path,
        root_a.join("src/App/Main.fl")
    );
    assert_eq!(
        remapped_b.node_locations[&node_path].path,
        root_b.join("src/App/Main.fl")
    );
    let gen_offset = remapped_a.expansions[0].generated_range.start();
    assert_eq!(
        remapped_a
            .resolve_generated_offset(gen_offset)
            .expect("exp A")
            .origin
            .path,
        root_a.join("src/App/Main.fl")
    );
    assert_eq!(
        remapped_b
            .resolve_generated_offset(gen_offset)
            .expect("exp B")
            .origin
            .path,
        root_b.join("src/App/Main.fl")
    );

    // 3. Both in-tree and external output-dir JS source maps match each remapped checkout root.
    assert_relocated_source_maps(&root_a, &root_b, &snap_a, &snap_b, &remapped_a, &remapped_b);
}

fn assert_relocated_source_maps(
    root_a: &Path,
    root_b: &Path,
    snap_a: &CompiledSnapshot,
    snap_b: &CompiledSnapshot,
    remapped_a: &RemappedDebugLocations,
    remapped_b: &RemappedDebugLocations,
) {
    let map_rel_a = remapped_a.source_map_path(&root_a.join("dist/App"));
    let map_rel_b = remapped_b.source_map_path(&root_b.join("dist/App"));
    assert_eq!(map_rel_a, "../../src/App/Main.fl");
    assert_eq!(map_rel_b, "../../src/App/Main.fl");

    let abs_a = remapped_a.source_path.display().to_string();
    let abs_b = remapped_b.source_path.display().to_string();
    let (_, in_tree_a) = emit_js_with_source_map(
        &snap_a.compilation,
        &snap_a.sources,
        root_a,
        snap_a.file,
        &abs_a,
    );
    let (_, in_tree_b) = emit_js_with_source_map(
        &snap_b.compilation,
        &snap_b.sources,
        root_b,
        snap_b.file,
        &abs_b,
    );
    assert_eq!(in_tree_a, in_tree_b);
    assert!(
        decode_source_map(&in_tree_a)
            .iter()
            .all(|m| m.source == map_rel_a)
    );

    let shared_out = abs_root("tmp/shared-out");
    let expected_ext_a = remapped_a.source_map_path(&shared_out.join("App"));
    let expected_ext_b = remapped_b.source_map_path(&shared_out.join("App"));
    assert_eq!(
        expected_ext_a,
        "../../../workspace-alpha/repo/src/App/Main.fl"
    );
    assert_eq!(
        expected_ext_b,
        "../../../var/builds/ci-runner-42/checkout-beta/src/App/Main.fl"
    );

    let (_, ext_map_a) = emit_js_with_source_map_into(
        &snap_a.compilation,
        &snap_a.sources,
        root_a,
        &shared_out,
        snap_a.file,
        &abs_a,
    );
    let (_, ext_map_b) = emit_js_with_source_map_into(
        &snap_b.compilation,
        &snap_b.sources,
        root_b,
        &shared_out,
        snap_b.file,
        &abs_b,
    );
    let mappings_a = decode_source_map(&ext_map_a);
    let mappings_b = decode_source_map(&ext_map_b);
    assert!(!mappings_a.is_empty());
    assert_eq!(mappings_a.len(), mappings_b.len());
    for (ma, mb) in mappings_a.iter().zip(&mappings_b) {
        assert_eq!(ma.source, expected_ext_a);
        assert_eq!(mb.source, expected_ext_b);
        assert_eq!(ma.src_line, mb.src_line);
        assert_eq!(ma.src_col, mb.src_col);
    }
}
