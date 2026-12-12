use std::path::Path;
use std::slice;
use std::sync::Arc;

use flick_ir::ItemKind;

use super::{
    CompiledSnapshot, MemoryHost, app_provenance, compile_snapshot, decode_source_map, def_id_of,
    emit_js_with_source_map, project_at,
};
use crate::diagnostics::{Code, Severity};
use crate::iface::Namespace;
use crate::ir::identity::{
    SourceLocation, SourceMetadata, debug_output_action_key, semantic_query_key,
};
use crate::project::check;
use crate::source::SourceMap;

fn token_prefix_at(source_text: &str, line: u32, utf16_col: u32) -> &str {
    let line_text = source_text
        .lines()
        .nth(line as usize)
        .expect("mapped line exists in source");
    let mut units = 0_u32;
    let mut byte_idx = line_text.len();
    for (idx, ch) in line_text.char_indices() {
        if units == utf16_col {
            byte_idx = idx;
            break;
        }
        units += u32::try_from(ch.len_utf16()).expect("char utf16 len fits u32");
    }
    &line_text[byte_idx..]
}

fn check_single_error_location(root: &Path, src: &str) -> (Code, SourceLocation, String) {
    let host = MemoryHost::plain();
    let file_path = root.join("src/App/Main.fl");
    host.write(file_path.clone(), src);
    let mut sources = SourceMap::default();
    let project = project_at(root, &mut sources, &[]);
    let diags = check(
        &host,
        &mut sources,
        Some(&project),
        slice::from_ref(&file_path),
    );
    let err = diags
        .into_iter()
        .find(|d| d.severity == Severity::Error)
        .expect("expected type error diagnostic");
    let span = err.span.expect("diagnostic has span");
    let file = sources.get(span.file);
    let loc = SourceLocation::from_source_file("src/App/Main.fl", file, span)
        .expect("valid diagnostic SourceLocation");
    (err.code, loc, file.text[span.range()].to_owned())
}

fn assert_all_spans_shifted(
    before: &SourceMetadata,
    after: &SourceMetadata,
    base_source: &str,
    shifted_source: &str,
    byte_delta: u32,
    line_delta: u32,
) {
    assert_eq!(
        before.decl_spans.keys().collect::<Vec<_>>(),
        after.decl_spans.keys().collect::<Vec<_>>()
    );
    assert_eq!(
        before.node_spans.keys().collect::<Vec<_>>(),
        after.node_spans.keys().collect::<Vec<_>>()
    );
    for (def_id, loc_before) in &before.decl_spans {
        let loc_after = &after.decl_spans[def_id];
        assert_eq!(
            loc_after.range().start(),
            loc_before.range().start() + byte_delta
        );
        assert_eq!(
            loc_after.range().end(),
            loc_before.range().end() + byte_delta
        );
        let pos_before = loc_before.position().expect("pos before");
        let pos_after = loc_after.position().expect("pos after");
        assert_eq!(pos_after.line, pos_before.line + line_delta);
        assert_eq!(pos_after.utf16_column, pos_before.utf16_column);
        assert_eq!(
            &base_source[loc_before.range().range()],
            &shifted_source[loc_after.range().range()]
        );
    }
    for (node_path, loc_before) in &before.node_spans {
        let loc_after = &after.node_spans[node_path];
        assert_eq!(
            loc_after.range().start(),
            loc_before.range().start() + byte_delta
        );
        assert_eq!(
            loc_after.range().end(),
            loc_before.range().end() + byte_delta
        );
        assert_eq!(
            &base_source[loc_before.range().range()],
            &shifted_source[loc_after.range().range()]
        );
    }
}

fn assert_js_source_map_shifted_and_rehydratable(
    root: &Path,
    before: &CompiledSnapshot,
    after: &CompiledSnapshot,
    base_source: &str,
    shifted_source: &str,
    line_delta: u32,
) {
    let (js_before, map_before) = emit_js_with_source_map(
        &before.compilation,
        &before.sources,
        root,
        before.file,
        "../../src/App/Main.fl",
    );
    let (js_after, map_after) = emit_js_with_source_map(
        &after.compilation,
        &after.sources,
        root,
        after.file,
        "../../src/App/Main.fl",
    );
    assert_eq!(js_before, js_after, "emitted JS is unchanged");
    assert_ne!(map_before, map_after, "JS source map shifts with source");

    let decoded_before = decode_source_map(&map_before);
    let decoded_after = decode_source_map(&map_after);
    assert!(!decoded_before.is_empty());
    assert_eq!(decoded_before.len(), decoded_after.len());
    for (m_before, m_after) in decoded_before.iter().zip(&decoded_after) {
        assert_eq!(m_before.gen_line, m_after.gen_line);
        assert_eq!(m_before.gen_col, m_after.gen_col);
        assert_eq!(m_before.source, "../../src/App/Main.fl");
        assert_eq!(m_after.source, "../../src/App/Main.fl");
        assert_eq!(m_after.src_line, m_before.src_line + line_delta);
        assert_eq!(m_after.src_col, m_before.src_col);
        assert_eq!(
            token_prefix_at(base_source, m_before.src_line, m_before.src_col),
            token_prefix_at(shifted_source, m_after.src_line, m_after.src_col),
        );
    }

    let compute_after_pos = after.metadata.decl_spans[&after.def_id]
        .position()
        .expect("compute decl pos after");
    assert!(decoded_after.iter().any(|m| {
        m.src_line == compute_after_pos.line
            && m.src_col == compute_after_pos.utf16_column
            && token_prefix_at(shifted_source, m.src_line, m.src_col)
                .starts_with("let compute x = x + 41")
    }));

    // Reusing cached IR from `before` with fresh `after.metadata` matches clean `.js.map` bytes.
    let mut reused = before.compilation.clone();
    let module = reused
        .modules
        .iter_mut()
        .find(|m| m.name == "App.Main")
        .expect("reused App.Main");
    let provenance = app_provenance();
    let answer_id = def_id_of(&module.interface, &provenance, Namespace::Value, "answer");
    for item in &mut Arc::make_mut(&mut module.ir).items {
        let owner = match &item.kind {
            ItemKind::Value { name, .. } if name == "compute" => &after.def_id,
            ItemKind::Value { name, .. } if name == "answer" => &answer_id,
            _ => continue,
        };
        assert!(after.metadata.rehydrate_item_spans(owner, item, after.file));
    }
    module.file = after.file;
    let (rehydrated_js, rehydrated_map) = emit_js_with_source_map(
        &reused,
        &after.sources,
        root,
        after.file,
        "../../src/App/Main.fl",
    );
    assert_eq!(rehydrated_js, js_after);
    assert_eq!(rehydrated_map, map_after);
}

#[test]
fn leading_comment_preserves_semantic_hashes_while_updating_diagnostics_and_js_source_map() {
    let base_source = "\
module App.Main exposing (compute, answer)

/// Adds a constant offset to an integer.
compute : Int -> Int
let compute x = x + 41

/// Constant answer value.
answer : Int
let answer = 7
";
    let prefix = "// Leading copyright and formatting header\n\n\n";
    let shifted_source = format!("{prefix}{base_source}");
    let byte_delta = u32::try_from(prefix.len()).expect("prefix length fits u32");
    let line_delta = 3_u32;
    let root = Path::new("/checkout");

    let before = compile_snapshot(root, base_source, false, "compute");
    let after = compile_snapshot(root, &shifted_source, false, "compute");

    // Semantic identities remain byte-identical across leading comments and blank lines.
    assert_eq!(before.def_id, after.def_id);
    assert_eq!(before.body_bytes, after.body_bytes);
    assert_eq!(before.body_hash, after.body_hash);
    assert_eq!(before.code_hash, after.code_hash);
    assert_eq!(before.iface_hash, after.iface_hash);
    assert_eq!(
        semantic_query_key(
            "typecheck.value",
            &[before.body_hash.into(), before.iface_hash.into()],
        )
        .expect("semantic query before"),
        semantic_query_key(
            "typecheck.value",
            &[after.body_hash.into(), after.iface_hash.into()],
        )
        .expect("semantic query after"),
    );

    // Separately keyed SourceMetadata updates its key, debug action key, and spans.
    assert_eq!(before.metadata.key.relative_path(), "src/App/Main.fl");
    assert_eq!(after.metadata.key.relative_path(), "src/App/Main.fl");
    assert_ne!(
        before.metadata.key.source_hash(),
        after.metadata.key.source_hash()
    );
    assert_ne!(
        before.metadata.key.query_key(),
        after.metadata.key.query_key()
    );
    assert_ne!(
        debug_output_action_key(
            "js.sourcemap.v1",
            &[before.code_hash.into()],
            &before.metadata.key,
        )
        .expect("debug key before"),
        debug_output_action_key(
            "js.sourcemap.v1",
            &[after.code_hash.into()],
            &after.metadata.key,
        )
        .expect("debug key after"),
    );
    assert_eq!(before.metadata.docs, after.metadata.docs);
    assert_eq!(
        after.metadata.docs.get(&after.def_id).map(String::as_str),
        Some("Adds a constant offset to an integer.")
    );
    assert_all_spans_shifted(
        &before.metadata,
        &after.metadata,
        base_source,
        &shifted_source,
        byte_delta,
        line_delta,
    );

    // Real compiler diagnostic spans shift by the exact comment+blank-line delta.
    let broken_base = base_source.replace("x + 41", "x + \"bad\"");
    let broken_shifted = format!("{prefix}{broken_base}");
    let (code_before, diag_before, token_before) = check_single_error_location(root, &broken_base);
    let (code_after, diag_after, token_after) = check_single_error_location(root, &broken_shifted);
    assert_eq!(code_before, code_after);
    assert_eq!(token_before, "\"bad\"");
    assert_eq!(token_after, "\"bad\"");
    assert_eq!(
        diag_after.range().start(),
        diag_before.range().start() + byte_delta
    );
    assert_eq!(
        diag_after.position().expect("after pos").line,
        diag_before.position().expect("before pos").line + line_delta
    );

    assert_js_source_map_shifted_and_rehydratable(
        root,
        &before,
        &after,
        base_source,
        &shifted_source,
        line_delta,
    );
}
