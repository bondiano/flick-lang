use std::io::Cursor;

use flick_core::ir::memory;
use flick_core::repl::{PrintOptions, Session as CoreSession};
use flick_core::types::show_signature;
use serde_json::Value;

use super::ReplSession;
use crate::ide::signature_help_json;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

fn decode_base64(input: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len() * 3 / 4);
    let mut buf: u32 = 0;
    let mut bits: u32 = 0;
    for byte in input.bytes() {
        let val = match byte {
            b'A'..=b'Z' => u32::from(byte - b'A'),
            b'a'..=b'z' => u32::from(byte - b'a' + 26),
            b'0'..=b'9' => u32::from(byte - b'0' + 52),
            b'+' => 62,
            b'/' => 63,
            b'=' | b'\n' | b'\r' | b' ' => continue,
            other => panic!("unexpected base64 byte {other}"),
        };
        buf = (buf << 6) | val;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(((buf >> bits) & 0xff) as u8);
        }
    }
    out
}

fn decode_memory_ir(payload: &Value) -> memory::Program {
    let b64 = payload["vm"]["memory_ir_cbor_b64"]
        .as_str()
        .expect("memory_ir_cbor_b64 string");
    let bytes = decode_base64(b64);
    ciborium::from_reader(Cursor::new(bytes)).expect("valid memory IR CBOR")
}

#[test]
fn three_phrases_shadowing_it_and_byte_identical_inspect_outputs() {
    let p1 = "type Color = Red | Blue";
    let p2 = "let paint c = match c with\n  | Red -> \"red\"\n  | Blue -> \"blue\"";
    let p3 = "let! paint = paint Red";
    let p4 = "paint ++ \"!\"";

    let mut wasm = ReplSession::new();
    let mut core = CoreSession::with_target("vm");

    // Phrase 1: type declaration (no runtime value globals -> memory IR omitted, JS emitted).
    let r1 = json(&wasm.submit(p1));
    assert_eq!(r1["ok"], true, "{r1}");
    assert_eq!(r1["diagnostics"], Value::Array(Vec::new()));
    assert_eq!(r1["phrase"]["module"], "Repl.P1");
    assert_eq!(r1["phrase"]["expression"], false);
    assert!(r1["vm"]["memory_ir_cbor_b64"].is_null());
    assert_eq!(r1["js"]["module"], "Repl.P1");
    assert!(r1["js"]["code"].as_str().is_some_and(|c| c.contains("Red")));
    assert!(core.enter(p1).is_ok());

    // Phrase 2: function using the type from phrase 1.
    let r2 = json(&wasm.submit(p2));
    assert_eq!(r2["ok"], true, "{r2}");
    assert_eq!(r2["diagnostics"], Value::Array(Vec::new()));
    assert_eq!(r2["phrase"]["module"], "Repl.P2");
    let prog2 = decode_memory_ir(&r2);
    assert!(
        prog2
            .globals
            .iter()
            .any(|g| g.name.module == "Repl.P2" && g.name.name == "paint"),
        "VM memory IR should contain Repl.P2.paint"
    );
    assert_eq!(r2["js"]["module"], "Repl.P2");
    assert!(
        r2["js"]["code"]
            .as_str()
            .is_some_and(|c| c.contains("export const paint")),
        "JS chunk should export paint: {}",
        r2["js"]
    );
    assert!(core.enter(p2).is_ok());

    assert_inspect_parity_before_shadowing(&mut wasm, &mut core);

    // Phrase 3: shadows `paint` (previously `Color -> String`, now `String`).
    let r3 = json(&wasm.submit(p3));
    assert_eq!(r3["ok"], true, "{r3}");
    assert_eq!(r3["phrase"]["module"], "Repl.P3");
    assert!(
        r3["js"]["imports"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "Repl.P1") && a.iter().any(|v| v == "Repl.P2")),
        "JS chunk for phrase 3 should import Repl.P1 and Repl.P2: {}",
        r3["js"]
    );
    assert!(core.enter(p3).is_ok());

    // Phrase 4: expression using shadowed `paint`, binding `it : String`.
    let r4 = json(&wasm.submit(p4));
    assert_eq!(r4["ok"], true, "{r4}");
    assert_eq!(r4["phrase"]["expression"], true);
    assert_eq!(r4["phrase"]["value_type"], "String");
    assert_eq!(r4["vm"]["entry"]["module"], "Repl.P4");
    assert_eq!(r4["vm"]["entry"]["name"], "it");
    let prog4 = decode_memory_ir(&r4);
    assert!(
        prog4
            .globals
            .iter()
            .any(|g| g.name.module == "Repl.P4" && g.name.name == "it")
    );
    assert!(
        r4["js"]["imports"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "Repl.P3")),
        "JS chunk for phrase 4 should import shadowed Repl.P3: {}",
        r4["js"]
    );
    assert_eq!(r4["js"]["entry_symbol"], "__repl_eval_it");
    assert!(
        r4["js"]["code"]
            .as_str()
            .is_some_and(|c| c.contains("export let it;") && c.contains("__repl_eval_it"))
    );
    assert!(core.enter(p4).is_ok());

    assert_inspect_parity_after_shadowing(&mut wasm, &mut core);

    // Error diagnostics use `flick check --diagnostics json` format with UTF-16 positions.
    let bad = json(&wasm.submit("\"😀\" + 1"));
    assert_eq!(bad["ok"], false, "{bad}");
    let diag = &bad["diagnostics"][0];
    assert_eq!(diag["type"], "diagnostic");
    assert!(
        diag["code"]
            .as_str()
            .is_some_and(|c| c.starts_with("FLICK-"))
    );
    assert!(diag["from"].is_u64() && diag["to"].is_u64());
    assert!(
        diag["at"].as_str().is_some_and(|at| at.starts_with("1:")),
        "{diag}"
    );
}

fn assert_inspect_parity_before_shadowing(wasm: &mut ReplSession, core: &mut CoreSession) {
    let t_before = json(&wasm.type_of("paint"));
    let expected_t_before = show_signature(&core.type_of_expr("paint").expect("core :t paint"));
    assert_eq!(t_before["ok"], true, "{t_before}");
    assert_eq!(t_before["text"].as_str(), Some(expected_t_before.as_str()));
    assert!(
        t_before["links"]
            .as_array()
            .is_some_and(|links| links.iter().any(|l| l["target"] == "Color")),
        "`:t paint` should link `Color` for `:doc`: {t_before}"
    );

    let k_color = json(&wasm.kind_of("Color"));
    let expected_k_color = core
        .kind_of_type("Color")
        .expect("core :k Color")
        .to_string();
    assert_eq!(k_color["ok"], true, "{k_color}");
    assert_eq!(k_color["text"].as_str(), Some(expected_k_color.as_str()));

    let k_option = json(&wasm.kind_of("Option"));
    let expected_k_option = core
        .kind_of_type("Option")
        .expect("core :k Option")
        .to_string();
    assert_eq!(k_option["text"].as_str(), Some(expected_k_option.as_str()));
}

fn assert_inspect_parity_after_shadowing(wasm: &mut ReplSession, core: &mut CoreSession) {
    let t_after = json(&wasm.type_of("paint"));
    let expected_t_after = show_signature(&core.type_of_expr("paint").expect("core :t paint"));
    assert_eq!(t_after["text"].as_str(), Some(expected_t_after.as_str()));
    assert_eq!(t_after["text"], "String");

    let t_it = json(&wasm.type_of("it"));
    let expected_t_it = show_signature(&core.type_of_expr("it").expect("core :t it"));
    assert_eq!(t_it["text"].as_str(), Some(expected_t_it.as_str()));

    let i_paint = json(&wasm.info_of("paint"));
    let expected_i_paint = core.info_of("paint").expect("core :i paint");
    assert_eq!(i_paint["text"].as_str(), Some(expected_i_paint.as_str()));
    assert!(
        expected_i_paint.contains("shadows earlier binding"),
        "{expected_i_paint}"
    );

    let browse_repl = json(&wasm.browse(""));
    let expected_browse = core.browse_module("").expect("core :browse");
    assert_eq!(browse_repl["text"].as_str(), Some(expected_browse.as_str()));

    let doc_color = json(&wasm.doc_of("Color", None));
    let expected_doc_color = core
        .doc_of("Color", &PrintOptions::plain())
        .expect("core :doc Color");
    assert_eq!(
        doc_color["text"].as_str(),
        Some(expected_doc_color.as_str())
    );
}

#[test]
fn ide_queries_cover_earlier_phrases_commands_let_bang_and_utf16() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.submit("type Color = Red | Blue"))["ok"], true);
    assert_eq!(
        json(&wasm.submit(
            "paint_color : Color -> String\nlet paint_color c = match c with\n  | Red -> \"red\"\n  | Blue -> \"blue\""
        ))["ok"],
        true
    );

    // Completion in a later phrase offers earlier declarations.
    let pending = "paint_";
    let items = json(&wasm.complete(pending, u32::try_from(pending.len()).expect("len"), false));
    assert!(
        items
            .as_array()
            .is_some_and(|arr| arr.iter().any(|it| it["label"] == "paint_color")),
        "expected paint_color in completions: {items}"
    );
    assert!(
        items
            .as_array()
            .is_some_and(|arr| arr.iter().any(|it| it["label"] == "Red")),
        "expected Red constructor in completions: {items}"
    );

    // Completion on `:` offers REPL commands.
    let cmd_items = json(&wasm.complete(":", 1, false));
    assert!(
        cmd_items.as_array().is_some_and(|arr| {
            arr.iter()
                .any(|it| it["label"] == ":t" && it["kind"] == "command")
                && arr.iter().any(|it| it["label"] == ":doc")
                && arr.iter().any(|it| it["label"] == ":browse")
        }),
        "expected REPL commands: {cmd_items}"
    );

    // Hover resolves earlier phrase binding with UTF-16 offsets after emoji.
    let hover_src = "\"😀\" ++ paint_color Red";
    let fn_byte = hover_src.find("paint_color").expect("paint_color");
    let fn_u16 = u32::try_from(hover_src[..fn_byte].encode_utf16().count()).expect("u16");
    let hover = json(&wasm.hover(hover_src, fn_u16 + 2));
    assert_eq!(hover["from"], fn_u16, "{hover}");
    assert_eq!(hover["to"], fn_u16 + 11, "{hover}");
    assert!(
        hover["text"]
            .as_str()
            .is_some_and(|t| t.contains("Color -> String")),
        "{hover}"
    );

    // Signature help works against earlier phrase functions.
    let sig_src = "paint_color Red";
    let arg_pos = u32::try_from(sig_src.find("Red").expect("Red")).expect("pos");
    let sig = json(&wasm.signature_help(sig_src, arg_pos + 1));
    assert!(
        sig["label"]
            .as_str()
            .is_some_and(|l| l.contains("paint_color") && l.contains("Color -> String")),
        "{sig}"
    );
    assert_eq!(sig["active"], 0, "{sig}");

    // Semantic tokens cover REPL `:` commands and their arguments.
    let cmd_tokens = json(&wasm.semantic_tokens(":t paint_color Red"));
    let tokens_arr = cmd_tokens["tokens"].as_array().expect("tokens");
    assert!(
        tokens_arr
            .iter()
            .any(|t| t["from"] == 0 && t["to"] == 2 && t["type"] == "command"),
        "expected `:t` command token: {cmd_tokens}"
    );
    assert!(
        tokens_arr
            .iter()
            .any(|t| t["from"] == 3 && t["to"] == 14 && t["type"] == "function"),
        "expected `paint_color` function token: {cmd_tokens}"
    );
    assert!(
        tokens_arr
            .iter()
            .any(|t| t["from"] == 15 && t["to"] == 18 && t["type"] == "enumMember"),
        "expected `Red` constructor token: {cmd_tokens}"
    );

    // Semantic tokens cover `let!` and earlier phrase names inside its RHS.
    let lb_tokens = json(&wasm.semantic_tokens("let! out = paint_color Blue"));
    let lb_arr = lb_tokens["tokens"].as_array().expect("tokens");
    assert!(
        lb_arr
            .iter()
            .any(|t| t["from"] == 0 && t["to"] == 4 && t["type"] == "keyword"),
        "expected `let!` keyword token: {lb_tokens}"
    );
    assert!(
        lb_arr
            .iter()
            .any(|t| t["from"] == 11 && t["to"] == 22 && t["type"] == "function"),
        "expected `paint_color` function token in `let!`: {lb_tokens}"
    );
}

#[test]
fn classify_reports_incomplete_phrases_not_errors() {
    let wasm = ReplSession::new();
    for incomplete in [
        "let f x =",
        "let f x =\n  let y = x + 1",
        "(1 + 2",
        "[1, 2",
        "{ a = 1",
        "\"unterminated",
        "/* unclosed comment",
        "match x with",
        ":t 1 +",
    ] {
        let res = json(&wasm.classify(incomplete));
        assert_eq!(
            res["status"], "incomplete",
            "input: {incomplete:?} -> {res}"
        );
    }
    for complete in [
        "let x = 42",
        "let f x =\n  x + 1",
        "(1 + 2)",
        "1 + )",
        ":t 1 + 2",
        ":help",
    ] {
        let res = json(&wasm.classify(complete));
        assert_eq!(res["status"], "complete", "input: {complete:?} -> {res}");
    }
    assert_eq!(wasm.continuation_indent("let f x =", 9), "  ");
}
#[test]
fn bytecode_view_of_generic_record_spread_does_not_commit_a_phrase() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.submit("let anchor = 7"))["ok"], true);
    let count = wasm.phrase_count();
    let source = "(fun () ->\n  let merge a b = { ...a; ...b }\n  merge { value = anchor; kept = true } { value = \"right\" }) ()";
    for release in [false, true] {
        let payload = json(&wasm.compile_bytecode_view(source, release));
        assert_eq!(payload["ok"], true, "{payload}");
        let signature = payload["signature"].as_str().expect("record signature");
        assert!(signature.contains("value : String"), "{signature}");
        assert!(signature.contains("kept : Bool"), "{signature}");
        let program = decode_memory_ir(&serde_json::json!({"vm": payload}));
        assert_eq!(memory::validate_program(&program), Ok(()));
        if !release {
            assert!(
                program.functions.values().any(|function| {
                    function.body.instructions.iter().any(|instruction| {
                        matches!(
                            instruction,
                            memory::Instruction::Let {
                                value: memory::Operation::Intrinsic {
                                    kind: memory::Intrinsic::RecordOverlay,
                                    ..
                                },
                                ..
                            }
                        )
                    })
                }),
                "generic merge must retain the erased overlay"
            );
        }
        assert_eq!(wasm.phrase_count(), count);
        assert_eq!(json(&wasm.type_of("anchor"))["ok"], true);
        assert_eq!(json(&wasm.type_of("merge"))["ok"], false);
        assert_eq!(json(&wasm.type_of("it"))["ok"], false);
    }
}

#[test]
fn compile_bytecode_view_and_doc_sections_preserve_session_and_markdown() {
    let mut wasm = ReplSession::new();
    let decl = "/// Doubles an integer.\n///\n/// ```flick\n/// double 21\n/// ```\ndouble : Int -> Int\nlet double x = x + x";
    assert_eq!(json(&wasm.submit(decl))["ok"], true);

    let doc = json(&wasm.doc_of("double", None));
    assert_eq!(doc["ok"], true, "{doc}");
    let sections = doc["sections"].as_array().expect("doc sections array");
    assert_eq!(sections.len(), 1, "{doc}");
    assert!(
        sections[0]["header"]
            .as_str()
            .is_some_and(|h| h.contains("double : Int -> Int")),
        "{doc}"
    );
    assert!(
        sections[0]["links"]
            .as_array()
            .is_some_and(|links| links.iter().any(|l| l["target"] == "Int")),
        "{doc}"
    );
    assert!(
        sections[0]["markdown"]
            .as_str()
            .is_some_and(|m| m.contains("Doubles an integer.") && m.contains("```flick")),
        "{doc}"
    );

    let bc_dbg = json(&wasm.compile_bytecode_view("double 21", false));
    assert_eq!(bc_dbg["ok"], true, "{bc_dbg}");
    assert_eq!(bc_dbg["is_task"], false);
    assert_eq!(bc_dbg["expression"], true);
    assert_eq!(bc_dbg["signature"], "Int");
    assert_eq!(bc_dbg["entry"]["name"], "it");
    assert!(
        bc_dbg["memory_ir_cbor_b64"]
            .as_str()
            .is_some_and(|s| !s.is_empty())
    );

    let bc_rel = json(&wasm.compile_bytecode_view("double 21", true));
    assert_eq!(bc_rel["ok"], true, "{bc_rel}");
    assert_ne!(
        bc_dbg["memory_ir_cbor_b64"], bc_rel["memory_ir_cbor_b64"],
        "release lowering must optimize double 21 relative to debug"
    );

    // `:bc` must never commit `it` into the live REPL session.
    let it_lookup = json(&wasm.type_of("it"));
    assert_eq!(
        it_lookup["ok"], false,
        "`:bc` must not bind `it`: {it_lookup}"
    );

    let bc_err = json(&wasm.compile_bytecode_view("\"bad\" + 1", false));
    assert_eq!(bc_err["ok"], false, "{bc_err}");
    assert!(
        bc_err["diagnostics"]
            .as_array()
            .is_some_and(|d| !d.is_empty()),
        "{bc_err}"
    );
}

#[test]
fn typed_holes_fix_preview_let_bang_drop_last_and_reset() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.submit("let answer = 42"))["ok"], true);

    // Typed hole reports T024 with valid fits and leaves session unchanged.
    let hole = json(&wasm.submit("1 + _"));
    assert_eq!(hole["ok"], false, "{hole}");
    assert_eq!(hole["diagnostics"][0]["code"], "FLICK-T024");
    assert!(
        hole["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|m| m.contains("found hole : Int")),
        "{hole}"
    );
    assert_eq!(wasm.phrase_count(), 1);

    // Failed phrase with a safe fix populates both `submit.fix` and `preview_fix()`.
    let typo = json(&wasm.submit("let result = anser + 1"));
    assert_eq!(typo["ok"], false, "{typo}");
    let preview = json(&wasm.preview_fix());
    assert_eq!(typo["fix"], preview);
    if let Some(rewritten) = preview["rewritten"].as_str() {
        assert!(rewritten.contains("answer"), "{preview}");
        let fixed = json(&wasm.submit(rewritten));
        assert_eq!(fixed["ok"], true, "{fixed}");
        assert_eq!(json(&wasm.preview_fix()), Value::Null);
    }

    // `let!` compiles both VM memory IR and JS commit chunk.
    let lb = json(&wasm.submit("let! doubled = answer * 2"));
    assert_eq!(lb["ok"], true, "{lb}");
    assert_eq!(
        lb["phrase"]["let_bang"]["binders"],
        serde_json::json!(["doubled"])
    );
    assert!(lb["vm"]["let_bang"]["rhs_entry"]["name"].is_string());
    let lb_prog = decode_memory_ir(&lb);
    assert!(!lb_prog.globals.is_empty());
    assert!(
        lb["js"]["code"]
            .as_str()
            .is_some_and(|c| c.contains("__repl_let_bang_commit"))
    );

    // `drop_last()` drops the last committed phrase repeatedly; `reset()` clears all.
    let count_before = wasm.phrase_count();
    assert!(wasm.drop_last());
    assert_eq!(wasm.phrase_count(), count_before - 1);
    assert_eq!(json(&wasm.type_of("doubled"))["ok"], false);

    wasm.reset();
    assert_eq!(wasm.phrase_count(), 0);
    assert!(!wasm.drop_last());
    assert_eq!(json(&wasm.type_of("answer"))["ok"], false);
}

#[test]
fn a_session_prepared_before_its_first_phrase_still_starts_at_p1() {
    let mut wasm = ReplSession::new();
    let mut step = 0;
    while ReplSession::prepare(step) {
        step += 1;
    }
    assert!(step > 0);
    assert_eq!(wasm.phrase_count(), 0);
    let first = json(&wasm.submit("1 + 2"));
    assert_eq!(first["ok"], true, "{first}");
    assert_eq!(first["phrase"]["module"], "Repl.P1");
}

#[test]
fn signature_parameters_use_utf16_offsets_in_the_label() {
    let encoded = signature_help_json("🐝 : Int -> Int".to_owned(), vec![(7, 10)], 0);
    let sig = json(&encoded);
    assert_eq!(sig["params"][0]["from"], 5);
    assert_eq!(sig["params"][0]["to"], 8);
}
