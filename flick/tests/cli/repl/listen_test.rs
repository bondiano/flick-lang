//! `:test` over `flick repl --listen stdio`: the eval router runs it as the
//! terminal REPL does, on the test files the accepted revision pinned.

use std::fs;

use serde_json::json;

use super::listen_check::Repl;

const CALC: &str =
    "module App.Calc exposing (double)\n\ndouble : Int -> Int\nlet double n = n * 2\n";

const SUITE: &str = "\
module App.CalcTest exposing (tests)

import App.Calc
import Test

tests : List Test.Test
let tests = [Test.test \"doubles\" (fun () -> Test.equal 4 (App.Calc.double 2))]
";

/// What `text` printed, which an evaluation returns beside its value.
fn printed(repl: &mut Repl, text: &str) -> String {
    let (resp, _) = repl.call("eval", &json!({ "text": text }));
    resp["result"]["stdout"]
        .as_str()
        .expect("stdout")
        .to_owned()
}

#[test]
fn test_command_runs_over_listen_once_reload_accepts_the_tests() {
    let (dir, child, mut repl) = Repl::start("listen_test", &[("App/Calc.fl", CALC)]);
    // answered only once the session accepted the project, without tests
    assert_eq!(repl.eval("App.Calc.double 2"), "4 : Int");
    fs::create_dir_all(dir.join("test/App")).expect("mkdir test");
    fs::write(dir.join("test/App/CalcTest.fl"), SUITE).expect("write the suite");
    assert_eq!(printed(&mut repl, ":test --list"), "tests of rev 1\n");
    repl.eval(":reload");
    assert_eq!(
        printed(&mut repl, ":test --list"),
        "tests of rev 2\nApp.CalcTest > doubles\n"
    );
    repl.stop(child);
}
