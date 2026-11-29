//! Unit and `insta` snapshot tests for REPL code views (`:js`, `:go`, `:lua`,
//! `:ir`, `:ir --opt`, `:bc`), prelude folding, flag parsing, and ANSI
//! highlighting.

use flick_core::repl::Session;

use super::engine::EngineResponse;
use super::view::{
    CodeViewKind, CodeViewOptions, IrStage, ViewProfile, ViewScope, parse_view_args,
    render_code_view,
};
use super::view_highlight::highlight;

const CLOSURE_PHRASE: &str = "List.map (fun x -> x + 1) [1, 2]";
const MATCH_PHRASE: &str = "match Some 41 with | Some n -> n + 1 | None -> 0";
const EFFECT_DECL: &str = "effect Ask =\n  ask : Unit ->{} Int";
const HANDLER_PHRASE: &str = "try Ask.ask () + 1 with | Ask.ask () -> 41";

fn render_plain(
    session: &mut Session,
    kind: CodeViewKind,
    expr: &str,
    options: CodeViewOptions,
) -> Result<String, String> {
    match render_code_view(session, kind, expr, options, false, false) {
        EngineResponse::Output {
            result: Some(text), ..
        } => {
            assert!(
                !text.contains('\x1b'),
                "plain code view must contain zero ANSI escapes:\n{text}"
            );
            Ok(text)
        }
        EngineResponse::Output { result: None, .. } => Err("<empty output>".to_owned()),
        EngineResponse::Error { message, .. } => Err(message),
        other => panic!("unexpected code-view response: {other:?}"),
    }
}

fn session_with_effect() -> Session {
    let mut session = Session::new();
    session
        .enter(EFFECT_DECL)
        .expect("effect declaration should check");
    session
}

#[test]
fn parse_view_args_flags_and_errors() {
    let (expr, opts) = parse_view_args(CodeViewKind::Ir, "--opt --all 1 + 1").expect("valid");
    assert_eq!(expr, "1 + 1");
    assert_eq!(opts.ir_stage, IrStage::Optimized);
    assert_eq!(opts.scope, ViewScope::All);
    assert_eq!(opts.profile, ViewProfile::Session);

    let (expr, opts) = parse_view_args(CodeViewKind::Js, "--release fun x -> x").expect("valid");
    assert_eq!(expr, "fun x -> x");
    assert_eq!(opts.profile, ViewProfile::Release);
    assert_eq!(opts.scope, ViewScope::PhraseOnly);

    assert!(parse_view_args(CodeViewKind::Js, "--opt 1 + 1").is_err());
    assert!(parse_view_args(CodeViewKind::Js, "--debug --release 1 + 1").is_err());
    assert!(parse_view_args(CodeViewKind::Go, "--bogus 1 + 1").is_err());
    assert!(parse_view_args(CodeViewKind::Bytecode, "").is_err());
    assert!(parse_view_args(CodeViewKind::Lua, "--all").is_err());
}

#[test]
fn highlight_emits_ansi_only_when_color_enabled() {
    let sample = "… 3 lines of session code\nexport const it = (x) => x + 1; // note";
    let plain = highlight(CodeViewKind::Js, sample, false);
    assert_eq!(plain, sample);
    assert!(!plain.contains('\x1b'));

    let colored = highlight(CodeViewKind::Js, sample, true);
    assert!(colored.contains("\x1b["));
    assert!(colored.contains("export"));
    assert!(colored.contains("… 3 lines of session code"));

    let bc = "fn f0() [slots=1] ; [native-region: candidate]\n  0000: compute r0, +, r0, 1 ; [fused: compute]";
    let bc_plain = highlight(CodeViewKind::Bytecode, bc, false);
    assert!(!bc_plain.contains('\x1b'));
    let bc_colored = highlight(CodeViewKind::Bytecode, bc, true);
    assert!(bc_colored.contains("\x1b[1;35m; [fused: compute]\x1b[0m"));
}

#[test]
fn snapshot_ir_views() {
    let mut session = Session::new();
    let opts = CodeViewOptions::default();
    let opt_opts = CodeViewOptions {
        ir_stage: IrStage::Optimized,
        ..CodeViewOptions::default()
    };

    let closure = render_plain(&mut session, CodeViewKind::Ir, CLOSURE_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_closure", closure);

    let closure_opt = render_plain(&mut session, CodeViewKind::Ir, CLOSURE_PHRASE, opt_opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_opt_closure", closure_opt);

    let matched = render_plain(&mut session, CodeViewKind::Ir, MATCH_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_match", matched);

    let matched_opt = render_plain(&mut session, CodeViewKind::Ir, MATCH_PHRASE, opt_opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_opt_match", matched_opt);

    let mut eff_session = session_with_effect();
    let handler = render_plain(&mut eff_session, CodeViewKind::Ir, HANDLER_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_handler", handler);

    let handler_opt = render_plain(&mut eff_session, CodeViewKind::Ir, HANDLER_PHRASE, opt_opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("ir_opt_handler", handler_opt);
}

#[cfg(feature = "vm")]
#[test]
fn snapshot_bytecode_views() {
    let mut session = Session::with_target("vm");
    let opts = CodeViewOptions::default();

    let closure = render_plain(&mut session, CodeViewKind::Bytecode, CLOSURE_PHRASE, opts)
        .expect("code view should succeed");
    assert!(closure.contains("[native-region:"), "got:\n{closure}");
    assert!(closure.contains("[fused:"), "got:\n{closure}");
    insta::assert_snapshot!("bc_closure", closure);

    let matched = render_plain(&mut session, CodeViewKind::Bytecode, MATCH_PHRASE, opts)
        .expect("code view should succeed");
    assert!(matched.contains("[fused:"), "got:\n{matched}");
    insta::assert_snapshot!("bc_match", matched);

    let mut eff_session = Session::with_target("vm");
    eff_session
        .enter(EFFECT_DECL)
        .expect("effect declaration should check");
    let handler = render_plain(
        &mut eff_session,
        CodeViewKind::Bytecode,
        HANDLER_PHRASE,
        opts,
    )
    .expect("code view should succeed");
    assert!(
        handler.contains("[native-region: vm-only (effects)]"),
        "got:\n{handler}"
    );
    insta::assert_snapshot!("bc_handler", handler);
}

#[cfg(feature = "wasm-backends")]
#[test]
fn snapshot_js_views() {
    let mut session = Session::new();
    let opts = CodeViewOptions::default();

    let closure = render_plain(&mut session, CodeViewKind::Js, CLOSURE_PHRASE, opts)
        .expect("code view should succeed");
    assert!(
        closure.starts_with("… "),
        "expected folded JS prelude:\n{closure}"
    );
    insta::assert_snapshot!("js_closure", closure);

    let matched = render_plain(&mut session, CodeViewKind::Js, MATCH_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("js_match", matched);

    let mut eff_session = session_with_effect();
    let handler = render_plain(&mut eff_session, CodeViewKind::Js, HANDLER_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("js_handler", handler);
}

#[cfg(feature = "wasm-backends")]
#[test]
fn snapshot_go_views() {
    let mut session = Session::new();
    let opts = CodeViewOptions::default();

    let closure = render_plain(&mut session, CodeViewKind::Go, CLOSURE_PHRASE, opts)
        .expect("code view should succeed");
    assert!(
        closure.starts_with("… "),
        "expected folded Go prelude:\n{closure}"
    );
    insta::assert_snapshot!("go_closure", closure);

    let matched = render_plain(&mut session, CodeViewKind::Go, MATCH_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("go_match", matched);

    let mut eff_session = session_with_effect();
    let handler = render_plain(&mut eff_session, CodeViewKind::Go, HANDLER_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("go_handler", handler);
}

#[cfg(feature = "wasm-backends")]
#[test]
fn snapshot_lua_views() {
    let mut session = Session::new();
    let opts = CodeViewOptions::default();

    let closure = render_plain(&mut session, CodeViewKind::Lua, CLOSURE_PHRASE, opts)
        .expect("code view should succeed");
    assert!(
        closure.starts_with("… "),
        "expected folded Lua prelude:\n{closure}"
    );
    insta::assert_snapshot!("lua_closure", closure);

    let matched = render_plain(&mut session, CodeViewKind::Lua, MATCH_PHRASE, opts)
        .expect("code view should succeed");
    insta::assert_snapshot!("lua_match", matched);

    let mut eff_session = session_with_effect();
    let handler = match render_plain(&mut eff_session, CodeViewKind::Lua, HANDLER_PHRASE, opts) {
        Ok(code) => code,
        Err(diag) => redact_component_sha256(&diag),
    };
    insta::assert_snapshot!("lua_handler", handler);
}

#[cfg(feature = "wasm-backends")]
fn redact_component_sha256(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(pos) = rest.find('#') {
        out.push_str(&rest[..=pos]);
        let after = &rest[pos + 1..];
        if after.len() >= 64
            && after[..64]
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            out.push_str("<sha256>");
            rest = &after[64..];
        } else {
            rest = after;
        }
    }
    out.push_str(rest);
    out
}
