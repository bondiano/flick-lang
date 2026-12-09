//! The release evaluator runs methods of built-in instances that call what
//! their module keeps: `show` of `Result` and `Option` calls `show_arg`,
//! which `Instances` does not export.

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
use flick_backend_support::opt::eval::EvalConfig;

const SOURCE: &str = "\
module App exposing (adult, negative, word, empty, nested)

import Int
import List

age : String -> Result String Int
let age text =
  match Int.parse text with
  | Some n when n >= 0 -> Ok n
  | Some _ -> Err \"an age is not negative\"
  | None -> Err \"not a number: \\{text}\"

adult : String
let adult = show (age \"36\")

negative : String
let negative = show (age \"-1\")

word : String
let word = show (age \"ada\")

empty : String
let empty = show (List.head ([] : List Int))

nested : String
let nested = show (Some (Some 1))
";

#[test]
fn show_of_a_known_result_or_option_is_its_text() {
    let (js, counters) = emit_js_with_reviewed_primitives(SOURCE, &EvalConfig::default());
    for text in [
        r#""Ok 36""#,
        r#""Err \"an age is not negative\"""#,
        r#""Err \"not a number: ada\"""#,
        r#""None""#,
        r#""Some (Some 1)""#,
    ] {
        assert!(js.contains(text), "{text} is not folded in:\n{js}");
    }
    assert!(!js.contains("show"), "a show call is left in:\n{js}");
    assert!(counters.success >= 5, "{counters:?}");
}
