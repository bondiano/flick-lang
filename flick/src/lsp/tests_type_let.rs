use std::path::Path;
use std::time::{Duration, Instant};
use std::{env, fs, process, thread};

use serde_json::json;

use crate::lsp::protocol;

use super::{Written, opened, server, settle, written_text};

#[test]
#[allow(clippy::too_many_lines)]
fn type_let_hover_cancellation_stale_generation_helper_edit_and_utf16_definition() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let dir = env::temp_dir().join(format!("flick-lsp-type-ide-{}", process::id()));
    let path = dir.join("Main.fl");
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass/types/ide_type_queries.fl");
    let fixture = fs::read_to_string(&fixture_path).expect("checked-in IDE fixture");

    server.notify("textDocument/didOpen", &opened(&path, &fixture));
    settle(&mut server);

    let line_col_utf16 = |src: &str, needle: &str, within: &str| -> (u32, u32) {
        let byte_idx = src.find(needle).expect(needle) + needle.find(within).expect(within);
        let before = &src[..byte_idx];
        let line = u32::try_from(before.bytes().filter(|&b| b == b'\n').count()).expect("u32");
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        let col = u32::try_from(src[line_start..byte_idx].encode_utf16().count()).expect("u32");
        (line, col)
    };

    // 1. Hover & definition on `WithoutMissing` and after `🚀` use UTF-16 ranges and compute `{; Timeout}`.
    let (wm_line, wm_col) = line_col_utf16(
        &fixture,
        "WithoutMissing {; Missing, Timeout}",
        "WithoutMissing",
    );
    let wm_hover = server
        .request(
            "textDocument/hover",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": wm_line, "character": wm_col + 2 }
            }),
        )
        .expect("WithoutMissing hover");
    let wm_val = wm_hover["contents"]["value"].as_str().unwrap_or("");
    assert!(
        wm_val.contains("type let WithoutMissing e = {; -Missing | e}")
            && wm_val.contains("WithoutMissing {; Missing, Timeout} = {; Timeout}"),
        "{wm_val}"
    );
    let wm_def = server
        .request(
            "textDocument/definition",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": wm_line, "character": wm_col + 2 }
            }),
        )
        .expect("WithoutMissing definition");
    let (decl_line, decl_col) =
        line_col_utf16(&fixture, "type let WithoutMissing", "WithoutMissing");
    assert_eq!(wm_def["range"]["start"]["line"], decl_line);
    assert_eq!(wm_def["range"]["start"]["character"], decl_col);

    // Same-line `🚀` astral emoji shifts UTF-16 columns by +2 relative to ASCII characters:
    // verify `show` after `"🚀 "` resolves cleanly via UTF-16 column.
    let (rocket_line, show_col) =
        line_col_utf16(&fixture, "Platform.stdout_line (\"🚀 \" ++ show b)", "show");
    let show_hover = server
        .request(
            "textDocument/hover",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": rocket_line, "character": show_col + 1 }
            }),
        )
        .expect("hover after rocket emoji");
    assert!(
        show_hover["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("show :")),
        "{show_hover}"
    );
    assert_eq!(show_hover["range"]["start"]["character"], show_col);
    assert_eq!(show_hover["range"]["end"]["character"], show_col + 4);

    // 2. Private helper edit with unchanged public kind updates subsequent hover on `Public 5`.
    let (pub_line, pub_col) = line_col_utf16(&fixture, "Public 5", "Public");
    let pub_before = server
        .request(
            "textDocument/hover",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": pub_line, "character": pub_col + 1 }
            }),
        )
        .expect("Public hover before edit");
    assert!(
        pub_before["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("Public 5 = 6")),
        "{pub_before}"
    );

    let edited_helper = fixture.replace("type let Helper n = n + 1", "type let Helper n = n + 20");
    server.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path), "version": 2 },
            "contentChanges": [{ "text": edited_helper }]
        }),
    );
    settle(&mut server);
    let pub_after = server
        .request(
            "textDocument/hover",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": pub_line, "character": pub_col + 1 }
            }),
        )
        .expect("Public hover after helper edit");
    assert!(
        pub_after["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("Public 5 = 25")),
        "{pub_after}"
    );

    // 3. Async hover cancellation (`$/cancelRequest` -> `-32800`), stale generation discard on
    //    `didChange`, and subsequent query with sufficient `maxSteps` budget.
    let huge = fixture.replace("Spin 20000", "Spin 50000000");
    server.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path), "version": 3 },
            "contentChanges": [{ "text": huge }]
        }),
    );
    settle(&mut server);
    written.0.lock().expect("not poisoned").clear();

    let (spin_line, spin_col) = line_col_utf16(&huge, "Spin 50000000", "Spin");
    server.start_hover(
        &json!(77),
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path) },
            "position": { "line": spin_line, "character": spin_col + 1 },
            "maxSteps": 100_000_000
        }),
    );
    assert!(
        server.has_active_hover(),
        "expensive hover should run in background"
    );
    server.cancel_request(&json!({ "id": 77 }));
    let cancel_out = written_text(&written);
    assert!(
        cancel_out.contains("\"id\":77") && cancel_out.contains("-32800"),
        "expected REQUEST_CANCELLED (-32800) for id 77: {cancel_out}"
    );
    let deadline = Instant::now() + Duration::from_secs(10);
    while server.has_active_hover() {
        assert!(
            Instant::now() < deadline,
            "cancelled hover worker did not exit promptly"
        );
        thread::sleep(Duration::from_millis(2));
        server.poll_hover();
    }
    assert_eq!(
        written_text(&written).matches("\"id\":77").count(),
        1,
        "cancelled hover must reply exactly once"
    );

    // Stale generation discard: start hover 78, immediately edit back to `fixture` (`Spin 8000`).
    written.0.lock().expect("not poisoned").clear();
    server.start_hover(
        &json!(78),
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path) },
            "position": { "line": spin_line, "character": spin_col + 1 },
            "maxSteps": 100_000_000
        }),
    );
    server.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path), "version": 4 },
            "contentChanges": [{ "text": fixture }]
        }),
    );
    let stale_out = written_text(&written);
    assert!(
        stale_out.contains("\"id\":78") && stale_out.contains("\"result\":null"),
        "didChange must discard stale in-flight hover: {stale_out}"
    );
    while server.has_active_hover() {
        thread::sleep(Duration::from_millis(2));
        server.poll_hover();
    }
    settle(&mut server);

    // Re-query `Spin 20000` on the settled fixture: default budget (10_000) exhausts, `maxSteps: 50_000` computes `0`.
    let (spin20k_line, spin20k_col) = line_col_utf16(&fixture, "Spin 20000", "Spin");
    let default_spin = server
        .request(
            "textDocument/hover",
            &json!({
                "textDocument": { "uri": protocol::uri_of(&path) },
                "position": { "line": spin20k_line, "character": spin20k_col + 1 }
            }),
        )
        .expect("Spin 20000 default budget hover");
    assert!(
        default_spin["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("exceeded interactive budget")),
        "{default_spin}"
    );

    written.0.lock().expect("not poisoned").clear();
    server.start_hover(
        &json!(79),
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path) },
            "position": { "line": spin20k_line, "character": spin20k_col + 1 },
            "maxSteps": 50_000
        }),
    );
    while server.has_active_hover() {
        thread::sleep(Duration::from_millis(2));
        server.poll_hover();
    }
    let sufficient_out = written_text(&written);
    assert!(
        sufficient_out.contains("\"id\":79") && sufficient_out.contains("Spin 20000 = 0"),
        "expected computed Spin 20000 with sufficient budget: {sufficient_out}"
    );
}
