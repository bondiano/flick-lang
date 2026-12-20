//! Unit tests for grouped `foreign` blocks with shared source, mode,
//! metadata merging, opt-outs (`no catch` / `no cancel`), doc comments,
//! IR lowering, and exact error spans (`#2284`).

use crate::diagnostics::codes;
use crate::doc::comments;
use crate::ir::tests::lower_text;
use crate::types::lint_tests::{HEAD, check};
use flick_ir::{Binding, ForeignMode, ItemKind};

#[test]
#[allow(clippy::too_many_lines)]
fn grouped_foreign_elaborates_and_lowers_identically_to_standalone() {
    let text = format!(
        "{HEAD}{}",
        r#"type error JsErr = JsErr String

from_js : JsValue -> JsErr
let from_js _ = JsErr "boom"

foreign from "./compiler.ts"
  catch from_js
  retention call
{
  /// Checks Flick source.
  check : String ->{Async; JsErr} Int "check"
    arity 1
    cancel signal
  /// Compiles Flick source.
  compile : String -> String ->{Async; JsErr} String
    arity 2
  pure version : Unit -> String "getVersion"
    no catch
    arity 0
}

foreign pure from global "Math"
  retention call
{
  sin : Float -> Float
  cos : Float -> Float "cos"
}

use_all : Unit ->{Async; JsErr} (Int, String, String, Float)
let use_all () =
  let a = check "x"
  let b = compile "x" "y"
  let v = version ()
  (a, b, v, sin 1.0 + cos 1.0)
"#
    );
    let diags = check(&text);
    assert!(diags.is_empty(), "expected clean check, got {diags:?}");

    let docs = comments(&text);
    assert_eq!(
        docs.get("check").map(String::as_str),
        Some("Checks Flick source.")
    );
    assert_eq!(
        docs.get("compile").map(String::as_str),
        Some("Compiles Flick source.")
    );

    let module = lower_text("App", &text).expect("lowers cleanly");
    let foreigns: Vec<_> = module
        .items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Foreign(f) => Some(f),
            _ => None,
        })
        .collect();
    assert_eq!(foreigns.len(), 5, "expected 5 lowered Foreign items");

    let check_f = foreigns.iter().find(|f| f.name == "check").expect("check");
    assert_eq!(check_f.mode, ForeignMode::Async);
    assert_eq!(check_f.arity, 1);
    assert!(check_f.catch.is_some());
    assert!(check_f.adapter.has_word("cancel"));
    assert_eq!(
        check_f.binding,
        Binding::Module {
            from: "./compiler.ts".into(),
            name: "check".into(),
        }
    );

    let compile_f = foreigns
        .iter()
        .find(|f| f.name == "compile")
        .expect("compile");
    assert_eq!(compile_f.arity, 2);
    assert!(compile_f.catch.is_some());
    assert!(!compile_f.adapter.has_word("cancel"));
    assert_eq!(
        compile_f.binding,
        Binding::Module {
            from: "./compiler.ts".into(),
            name: "compile".into(),
        }
    );

    let version_f = foreigns
        .iter()
        .find(|f| f.name == "version")
        .expect("version");
    assert_eq!(version_f.mode, ForeignMode::Pure);
    assert_eq!(version_f.arity, 0);
    assert!(version_f.catch.is_none());
    assert_eq!(
        version_f.binding,
        Binding::Module {
            from: "./compiler.ts".into(),
            name: "getVersion".into(),
        }
    );

    let sin_f = foreigns.iter().find(|f| f.name == "sin").expect("sin");
    assert_eq!(sin_f.mode, ForeignMode::Pure);
    assert_eq!(
        sin_f.binding,
        Binding::Global {
            name: "Math.sin".into(),
        }
    );
}

#[test]
fn grouped_foreign_reports_inherited_catch_on_pure_entry_with_related_span() {
    let text = format!(
        "{HEAD}{}",
        r#"type error JsErr = JsErr String

from_js : JsValue -> JsErr
let from_js _ = JsErr "boom"

foreign from "./compiler.ts"
  catch from_js
{
  pure version : Unit -> String "getVersion"
}
"#
    );
    let diags = check(&text);
    let err = diags
        .iter()
        .find(|d| d.code == codes::F001)
        .expect("expected FLICK-F001 for inherited catch on pure entry");
    assert!(
        !err.related.is_empty(),
        "expected related span pointing to shared block metadata: {err:?}"
    );
}

#[test]
fn grouped_foreign_entry_overrides_shared_catch_and_rejects_header_duplicates() {
    let text = format!(
        "{HEAD}{}",
        r#"type error ErrA = ErrA String
type error ErrB = ErrB String

from_a : JsValue -> ErrA
let from_a _ = ErrA "a"

from_b : JsValue -> ErrB
let from_b _ = ErrB "b"

foreign from "./mod.ts"
  catch from_a
{
  first : Unit ->{IO; ErrA} Unit
  second : Unit ->{IO; ErrB} Unit
    catch from_b
}
"#
    );
    let diags = check(&text);
    assert!(
        diags.is_empty(),
        "entry catch override should replace block catch cleanly, got {diags:?}"
    );

    let dup_header = format!(
        "{HEAD}{}",
        r#"foreign pure from "./mod.ts"
  retention call
  retention owner
{
  first : Int -> Int
  second : Int -> Int
}
"#
    );
    let dup_diags = check(&dup_header);
    let f001_count = dup_diags.iter().filter(|d| d.code == codes::F001).count();
    assert_eq!(
        f001_count, 1,
        "duplicate shared header metadata should be reported once, got {dup_diags:?}"
    );
}

#[test]
fn grouped_foreign_formats_idempotently() {
    use crate::fmt;
    use crate::source::FileId;

    let src = r#"module App exposing (check, version)

type error JsErr = JsErr String

from_js : JsValue -> JsErr
let from_js _ = JsErr "boom"

foreign from "./compiler.ts"
  catch from_js
{
  /// Checks source.
  check : String ->{Async; JsErr} Int "check"
    arity 1
    cancel signal
  pure version : Unit -> String "getVersion"
    no catch
    arity 0
}
"#;
    let formatted = fmt::format(src, FileId::new(0)).expect("formats");
    assert_eq!(formatted, src, "grouped foreign formatting must round-trip");
}
