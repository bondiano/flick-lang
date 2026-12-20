//! `:promote` in a project session: the preview, apply writing the promoted
//! definition with the session definition it used, a fresh process calling
//! it, and the previews apply refuses, which leave the file byte for byte.

use std::fs;

use crate::common::{APP, project};
use crate::repl_test_command::Repl;

const MAIN: &str = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";
const LIB: &str = "module App.Lib exposing (greeting)\n\n// greetings stay as they are\ngreeting : String\nlet greeting = \"hi\"\n";

#[test]
fn a_promoted_definition_keeps_the_value_it_was_defined_with() {
    let dir = project(
        "repl_promote",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("src/App/Lib.fl", LIB),
        ],
    );
    let lib = dir.join("src/App/Lib.fl");
    let main = dir.join("src/App/Main.fl");
    let mut repl = Repl::start(&dir);
    repl.run("let x = 1", "x", "1 : Int");
    repl.run("let unrelated = 5", "unrelated", "5 : Int");
    repl.run("let chosen () = x", "chosen ()", "1 : Int");
    repl.run("let x = 2", "chosen ()", "1 : Int");

    let preview = repl.run(":promote chosen App.Lib", "x", "2 : Int");
    assert!(
        preview.contains(
            "promote `chosen` to App.Lib (src/App/Lib.fl) with `x`\n--- src/App/Lib.fl\n+++ src/App/Lib.fl (promoted)\n@@ -1,5 +1,11 @@\n-module App.Lib exposing (greeting)\n+module App.Lib exposing (greeting, chosen)\n \n // greetings stay as they are\n greeting : String\n let greeting = \"hi\"\n+\n+x : Int\n+let x = 1\n+\n+chosen : Unit -> Int\n+let chosen () = x\n`:promote apply` writes it while the file stays as it is\n"
        ),
        "{preview}"
    );
    assert_eq!(
        fs::read_to_string(&lib).expect("lib"),
        LIB,
        "a preview writes nothing"
    );
    let applied = repl.run(":promote apply", "x", "2 : Int");
    assert!(
        applied.contains("promoted `chosen` to App.Lib (src/App/Lib.fl); `:reload` loads it\n"),
        "{applied}"
    );
    let promoted = format!(
        "{}\nx : Int\nlet x = 1\n\nchosen : Unit -> Int\nlet chosen () = x\n",
        LIB.replace("(greeting)", "(greeting, chosen)")
    );
    assert_eq!(fs::read_to_string(&lib).expect("lib"), promoted);
    let mut fresh = Repl::start(&dir);
    fresh.run("let probe = 0", "App.Lib.chosen ()", "1 : Int");
    fresh.quit();

    // a file edited after the preview is left as it is
    repl.run("let later = x + 10", "later", "12 : Int");
    repl.run(":promote later App.Main", "x", "2 : Int");
    let edited = format!("{MAIN}\n// edited after the preview\n");
    fs::write(&main, &edited).expect("edit main");
    repl.run(":promote apply", "x", "2 : Int");
    assert_eq!(fs::read_to_string(&main).expect("main"), edited);

    // a live let! binding is not promoted, and apply refuses
    repl.run("let! n = task { 3 }", "n", "3 : Int");
    repl.run("let uses = n + 1", "uses", "4 : Int");
    let live = repl.run(":promote uses App.Main", "x", "2 : Int");
    assert!(
        live.contains("apply is disabled:\n  `n` of <repl:")
            && live.contains(" is a live let! binding: its value came from running effects, which promotion never repeats\n")
            && !live.contains("does not check"),
        "{live}"
    );
    repl.run(":promote apply", "x", "2 : Int");
    assert_eq!(fs::read_to_string(&main).expect("main"), edited);

    let (_, stderr) = repl.quit();
    assert!(
        stderr.contains("src/App/Main.fl changed since the preview: nothing written; `:promote later App.Main` previews it again"),
        "{stderr}"
    );
    assert!(
        stderr.contains("apply is disabled: `n` of <repl:"),
        "{stderr}"
    );
}
