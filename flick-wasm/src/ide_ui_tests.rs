use serde_json::Value;

use super::json;
use crate::Session;

#[test]
fn clause_action_uses_the_effects_of_the_expanded_playground_guard() {
    let source = r#"module Main exposing (main, log)

import Host
import Platform
import Ui exposing (plugin ui)

log : Int ->{Host.Console} String
let log n =
  Platform.stdout_line (show n)
  "seen"

accept : a -> Bool
let accept _ = true

pick : Option Int ->{Host.Console} Int
let pick opt =
  match opt with
  | Some n when accept (ui { text (log n) }) -> n
  | _ -> 0

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (pick (Some 8)))
"#;
    let pure = source.replace("text (log n)", "text (show n)");
    let mut session = Session::new();
    // `ui { }` is a head of the `ui` package's external plugin
    session.register_test_ui();
    session.select_packages(vec!["std".to_owned(), "ui".to_owned()]);
    for (text, expected) in [(source, false), (pure.as_str(), true), (source, false)] {
        assert_eq!(json(&session.update(text)), Value::Array(Vec::new()));
        let at = u32::try_from(text.find("match opt").expect("match")).expect("ASCII offset");
        let actions = json(&session.code_actions(at, at));
        let offered = actions
            .as_array()
            .expect("actions")
            .iter()
            .any(|a| a["title"] == "Convert match to function clauses");
        assert_eq!(offered, expected, "{actions}");
    }
}
