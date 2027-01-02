//! A large function that takes an argument apart is expanded at a call that
//! names the case, when little of it is left, and stays a call elsewhere.

use super::list_shape_tests::{decl, js};

const DECIDE: &str = "\
type Phase =\n  | Writing\n  | Sealed\n  | Sent\n\n\
type Event =\n  | Append Int\n  | Seal\n  | Send\n  | Cancel\n\n\
type Input =\n  | Asked Event\n  | Told Int\n\n\
type Answer =\n  | Next Phase Int (List Int)\n  | Guarded\n  | Unhandled\n\n\
decide : Phase -> Int -> Input -> Answer\nlet decide phase bytes input =\n\
\x20 match (phase, input) with\n\
\x20 | (Writing, Asked (Append count)) ->\n\
\x20   if count > 0 && count <= 4 - bytes then Next Writing (bytes + count) [] else Guarded\n\
\x20 | (Writing, Asked Seal) -> if bytes > 0 then Next Sealed bytes [] else Guarded\n\
\x20 | (Writing, Asked Cancel) -> Next Sent 0 [bytes, 1]\n\
\x20 | (Sealed, Asked Send) -> Next Sent bytes [1, bytes]\n\
\x20 | (Sealed, Asked Cancel) -> Next Writing 0 [bytes, 2]\n\
\x20 | (Sent, Told n) -> Next Sent (bytes - n) [n]\n\
\x20 | _ -> Unhandled\n\n\
send : Phase -> Int -> Answer\nlet send phase bytes = decide phase bytes (Asked Send)\n\n\
step : Phase -> Int -> Event -> Answer\nlet step phase bytes event = decide phase bytes (Asked event)\n\n\
any : Phase -> Int -> Input -> Answer\nlet any phase bytes input = decide phase bytes input\n\n\
twice : Phase -> Int -> (Int, Input)\nlet twice phase bytes =\n\
\x20 let input = Told bytes\n\
\x20 let n = match (phase, input) with\n\
\x20   | (Writing, Told n) -> n + 1\n\
\x20   | (_, Told n) -> n\n\
\x20   | _ -> 0\n\
\x20 (n, input)\n";

#[test]
fn a_known_case_leaves_the_tests_of_what_is_not_known() {
    let js = js(DECIDE);
    let send = decl(&js, "send");
    assert!(!send.contains("decide"), "{send}");
    // the phase alone is tested, without the pair and the wrapped event
    assert_eq!(send.matches("._tag").count(), 1, "{send}");
    assert!(!send.contains("Asked"), "{send}");
    assert!(send.contains("[1, bytes]"), "{send}");
    for name in ["step", "any"] {
        let text = decl(&js, name);
        assert!(text.contains("decide$3("), "{text}");
    }
}

/// The value is still made once when something else reads it too.
#[test]
fn a_value_that_is_read_again_is_built_once() {
    let js = js(DECIDE);
    let twice = decl(&js, "twice");
    assert_eq!(twice.matches("_tag: \"Told").count(), 1, "{twice}");
}

/// Recursion ends the expansion: each call names a case again.
#[test]
fn a_function_that_calls_itself_stays_a_call() {
    let js = js("\
type Side =\n  | Left\n  | Right\n\n\
count : Side -> Int -> Int\nlet count side n =\n  match side with\n\
\x20 | Left -> if n <= 0 then 0 else other Right (n - 1)\n\
\x20 | Right -> if n <= 0 then 1 else other Left (n - 2)\n\n\
other : Side -> Int -> Int\nlet other side n =\n  match side with\n\
\x20 | Left -> if n <= 0 then 2 else count Right (n - 3)\n\
\x20 | Right -> if n <= 0 then 3 else count Left (n - 4)\n\n\
start : Int -> Int\nlet start n = count Left n\n");
    let start = decl(&js, "start");
    assert!(start.contains("count$2(Left, n)"), "{start}");
}

#[test]
fn a_constructor_mapped_over_a_literal_is_a_literal() {
    let js = js("\
type Task =\n  | Hear Int\n  | Pair Int Int\n\n\
tasks : Int -> List Task\nlet tasks n = List.map Hear [n, n + 1]\n\n\
parts : Int -> List (Int -> Task)\nlet parts n = List.map Pair [n, n + 1]\n\n\
noted : Int ->{Host.Console} List Task\nlet noted n = List.map Hear [note n, note (n + 1)]\n");
    let tasks = decl(&js, "tasks");
    assert!(!tasks.contains("map"), "{tasks}");
    assert_eq!(tasks.matches("\"Hear").count(), 2, "{tasks}");
    // a constructor of two arguments is still a function there
    assert!(decl(&js, "parts").contains("map"), "{js}");
    // what the elements do stays, in order
    let noted = decl(&js, "noted");
    let [first, second] = ["note(n)", "note(n + 1"].map(|call| noted.find(call).expect(call));
    assert!(first < second && !noted.contains("map"), "{noted}");
}

/// A record that holds a large function leaves only the call of it: the
/// pattern that took the record apart surely matches it.
#[test]
fn a_record_taken_apart_where_it_is_built_leaves_nothing() {
    let js = js("\
type Box = Box { run : Int -> Int; name : String }\n\n\
large : Int -> Int\nlet large n =\n\
\x20 if n > 10 then n * 2 + 7 - scale n else n * n * n + n * 5 - 3 + scale (n + 1)\n\n\
scale : Int -> Int\nlet scale n = if n > 5 then n * 3 + 1 else scale (n + 2)\n\n\
start : Int -> Int\nlet start n =\n  let (Box box) = Box { run = large; name = \"t\" }\n  box.run (n + 3)\n");
    let start = decl(&js, "start");
    assert!(start.contains("=> large(n + 3 | 0)"), "{start}");
}
