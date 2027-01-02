//! A guard that is the bounds check of `List.get` becomes one checked
//! read; with any other guard the read keeps its own check.

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
use flick_backend_support::opt::eval::EvalConfig;

/// The code of `f i xs = body` in a release build.
fn code(body: &str) -> String {
    let text = format!(
        "module App exposing (..)\n\nimport List\n\n\
         f : Int -> Int -> List Int -> Int\nlet f i j xs = {body}\n"
    );
    let js = emit_js_with_reviewed_primitives(&text, &EvalConfig::default()).0;
    let start = js.find("export const f =").expect("the function");
    let rest = &js[start..];
    rest[..rest.find("\n};").unwrap_or(rest.len())].to_owned()
}

#[test]
fn a_guarded_read_checks_its_bounds_once() {
    for body in [
        "if i >= 0 && i < List.length xs then List.get i xs else j",
        "if i >= 0 && i < List.length xs then xs[i] else j",
        "if List.length xs > i && 0 <= i then List.get i xs else j",
        "\n  let n = List.length xs\n  if i >= 0 && i < n then List.get i xs else j",
        "if i >= 0 && i < List.length xs then List.get i xs + List.get i xs else j",
        "if i >= 0 && i < List.length xs then (if j > 3 then List.get i xs else j) else j",
    ] {
        let js = code(body);
        assert!(!js.contains("$m_List$Core.get("), "{body}\n{js}");
        assert_eq!(js.matches("i < ").count(), 1, "{body}\n{js}");
        assert_eq!(js.matches("xs[i]").count(), 1, "{body}\n{js}");
    }
}

#[test]
fn a_guard_of_another_form_keeps_the_check_of_the_read() {
    for body in [
        // one more condition, a stricter bound
        "if i >= 0 && i < List.length xs && j > 0 then List.get i xs else j",
        "if i >= 1 && i < List.length xs then List.get i xs else j",
        // two conditions, one after another
        "if i < 0 then j else if i < List.length xs then List.get i xs else j",
    ] {
        let js = code(body);
        assert!(js.contains("$m_List$Core.get("), "{body}\n{js}");
    }
}
