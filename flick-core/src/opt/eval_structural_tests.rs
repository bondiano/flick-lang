//! The release evaluator shows a known tuple or record through its
//! structural `Show` instance, as both runtimes do.

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
use flick_backend_support::opt::eval::EvalConfig;

const SOURCE: &str = "\
module App exposing (pair, nested, record, inner, empty_part)

import List

pair : String
let pair = show (Some 2, 0)

nested : String
let nested = show (Some (1, \"a b\"))

record : String
let record = show { name = \"Ada\"; age = 36; email = (None : Option String) }

inner : String
let inner = show ((1, 2), { b = [1, 2]; a = (Ok 3 : Result String Int) })

empty_part : String
let empty_part = show (List.head ([] : List Int), ())
";

#[test]
fn show_of_a_known_tuple_or_record_is_its_text() {
    let (js, counters) = emit_js_with_reviewed_primitives(SOURCE, &EvalConfig::default());
    for text in [
        r#""(Some 2, 0)""#,
        r#""Some (1, \"a b\")""#,
        r#""{ age = 36, email = None, name = \"Ada\" }""#,
        r#""((1, 2), { a = Ok 3, b = [1, 2] })""#,
        r#""(None, ())""#,
    ] {
        assert!(js.contains(text), "{text} is not folded in:\n{js}");
    }
    assert!(
        !js.contains("structural"),
        "a structural show is left in:\n{js}"
    );
    assert!(counters.success >= 5, "{counters:?}");
}
