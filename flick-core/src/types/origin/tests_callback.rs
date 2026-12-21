//! An error on a call can explain the value that determines its result.
//! Check the exact source ranges, including the primary range before the note.

use crate::diagnostics::codes;
use crate::types::lint_tests::{HEAD, check};

const RUN: &str = "run : (Unit -> a) -> a\nlet run f = f ()\n\n";
const PAIR: &str = "pair : (Unit -> a) -> (a, String)\nlet pair f = (f (), \"fixed\")\n\n";

fn notes(body: &str, primary: &str) -> Vec<(String, String)> {
    let source = format!("{HEAD}{RUN}{body}\n");
    let diagnostics = check(&source);
    let [error] = &diagnostics[..] else {
        panic!("{body}: {diagnostics:?}")
    };
    assert_eq!(error.code, codes::T003, "{body}: {error:?}");
    assert_eq!(
        &source[error.span.expect("located error").range()],
        primary,
        "{body}"
    );
    error
        .related
        .iter()
        .map(|note| (source[note.span.range()].to_owned(), note.message.clone()))
        .collect()
}

fn returns_string(body: &str, primary: &str, value: &str) {
    assert_eq!(
        notes(body, primary),
        [(
            value.to_owned(),
            "this callback returns `String` here".to_owned()
        )],
        "{body}"
    );
}

#[test]
fn nested_use_reaches_the_last_value_once() {
    let call = "run\n  use <- run\n  \"oops\"";
    returns_string(
        &format!("bad : Unit -> Int\nlet bad () =\n  use <- {call}"),
        call,
        "\"oops\"",
    );
}

#[test]
fn written_callback_points_past_local_declarations() {
    let call = "run (fun () ->\n    let name = \"oops\"\n    name ++ \"!\"\n  )";
    returns_string(
        &format!("bad : Unit -> Int\nlet bad () =\n  {call}"),
        call,
        "name ++ \"!\"",
    );
}

#[test]
fn a_let_else_can_return_before_the_end_of_the_callback() {
    let call = "run\n  let Some _ = value else \"fallback\"\n  \"oops\"";
    let body = format!("bad : Option Int -> Int\nlet bad value =\n  use <- {call}");
    assert!(notes(&body, call).is_empty());
}

#[test]
fn an_impossible_let_pattern_returns_only_the_fallback() {
    let text = format!(
        "{HEAD}{RUN}type Expr a =\n  | IntLit Int : Expr Int\n  | BoolLit Bool : Expr Bool\n\nbad : Expr Int -> Int\nlet bad e =\n  use <- run\n  let BoolLit _ = e else \"oops\"\n  42\n"
    );
    let diagnostics = check(&text);
    assert!(diagnostics.iter().any(|d| d.code == codes::T010));
    let error = diagnostics
        .iter()
        .find(|d| d.code == codes::T003)
        .expect("return type mismatch");
    let [note] = &error.related[..] else {
        panic!("{diagnostics:?}");
    };
    assert_eq!(&text[note.span.range()], "\"oops\"");
}

#[test]
fn a_callback_can_determine_the_element_of_a_list() {
    let call = "wrap\n  \"oops\"";
    returns_string(
        &format!(
            "wrap : (Unit -> a) -> List a\nlet wrap f = [f ()]\n\nbad : Unit -> List Int\nlet bad () =\n  use <- {call}"
        ),
        call,
        "\"oops\"",
    );
}

#[test]
fn map_finds_the_callback_of_the_last_application() {
    for call in [
        "List.map (fun _ -> \"oops\") xs",
        "(List.map (fun _ -> \"oops\")) xs",
        "xs |> List.map (fun _ -> \"oops\")",
        "xs |> (List.map (fun _ -> \"oops\"))",
        "xs |> List.map (fun _ -> \"first\") |> List.map (fun _ -> \"oops\")",
    ] {
        returns_string(
            &format!("bad : List Int -> List Int\nlet bad xs = {call}"),
            call,
            "\"oops\"",
        );
    }
}

#[test]
fn either_pipe_can_supply_the_callback_itself() {
    for call in ["(fun () -> \"oops\") |> run", "run <| fun () -> \"oops\""] {
        returns_string(
            &format!("bad : Unit -> Int\nlet bad () = {call}"),
            call,
            "\"oops\"",
        );
    }
}

#[test]
fn use_can_end_in_a_pipeline() {
    let call = "run\n  xs |> List.map (fun _ -> \"oops\")";
    returns_string(
        &format!("bad : List Int -> List Int\nlet bad xs =\n  use <- {call}"),
        call,
        "\"oops\"",
    );
}

#[test]
fn a_callback_can_have_several_parameters_and_an_alias() {
    let call = "apply (fun _ _ -> \"oops\")";
    let body = format!(
        "type alias Step a = Unit -> Int -> a\napply : Step a -> a\nlet apply f = f () 0\n\nbad : Unit -> Int\nlet bad () = {call}"
    );
    returns_string(&body, call, "\"oops\"");
}

#[test]
fn a_repeated_result_variable_must_have_one_consistent_replacement() {
    let call = "repeat (fun () -> \"oops\")";
    let body = |ty: &str| {
        format!(
            "repeat : (Unit -> a) -> (a, a)\nlet repeat f = (f (), f ())\n\nbad : Unit -> (Int, {ty})\nlet bad () = {call}"
        )
    };
    returns_string(&body("Int"), call, "\"oops\"");
    assert!(notes(&body("Bool"), call).is_empty());
}

#[test]
fn only_the_callback_that_explains_the_whole_mismatch_is_named() {
    let pair = "both : (Unit -> a) -> (Unit -> b) -> (a, b)\nlet both f g = (f (), g ())\n";
    let call = "both (fun () -> \"first\") (fun () -> \"oops\")";
    let body = |ty: &str| format!("{pair}\nbad : Unit -> ({ty}, Int)\nlet bad () = {call}");
    returns_string(&body("String"), call, "\"oops\"");
    assert!(notes(&body("Int"), call).is_empty());
}

#[test]
fn a_fixed_callback_result_already_points_at_the_literal() {
    let body = "fixed : (Unit -> Int) -> Int\nlet fixed f = f ()\n\nbad : Unit -> Int\nlet bad () =\n  use <- fixed\n  \"oops\"";
    assert!(notes(body, "\"oops\"").is_empty());
}

#[test]
fn a_second_argument_can_also_determine_the_result() {
    let shared = "same : a -> (Unit -> a) -> a\nlet same _ f = f ()\n";
    let call = "same \"first\" (fun () -> \"oops\")";
    assert!(
        notes(
            &format!("{shared}\nbad : Unit -> Int\nlet bad () = {call}"),
            call
        )
        .is_empty()
    );
}

#[test]
fn two_callbacks_sharing_one_result_do_not_single_each_other_out() {
    let call = "tied (fun _ -> \"first\") (fun _ -> \"oops\")";
    let body = format!(
        "tied : (Unit -> a) -> (Unit -> a) -> a\nlet tied _ f = f ()\n\nbad : Unit -> Int\nlet bad () = {call}"
    );
    assert!(notes(&body, call).is_empty());
}

#[test]
fn an_annotated_callback_input_can_fix_its_output() {
    let call = "keep (fun (x : String) -> x ++ \"!\")";
    let body = format!(
        "keep : (a -> a) -> List a\nlet keep _ = []\n\nbad : Unit -> List Int\nlet bad () = {call}"
    );
    assert!(notes(&body, call).is_empty());
}

#[test]
fn a_fixed_tuple_component_is_independent_of_the_callback() {
    let call = "pair\n  42";
    assert!(
        notes(
            &format!("{PAIR}bad : Unit -> (Int, Int)\nlet bad () =\n  use <- {call}"),
            call
        )
        .is_empty()
    );
}

#[test]
fn bind_does_not_blame_the_success_value_for_the_input_error_type() {
    for call in [
        "Result.bind (fun x -> Ok (x + 1)) xs",
        "xs |> Result.bind (fun x -> Ok (x + 1))",
    ] {
        let body = format!("bad : Result String Int -> Result Bool Int\nlet bad xs = {call}");
        assert!(notes(&body, call).is_empty(), "{body}");
    }
}

#[test]
fn bind_can_still_explain_a_mismatch_on_the_success_side() {
    let call = "xs |> Result.bind (fun _ -> Ok \"oops\")";
    let body = format!("bad : Result String Int -> Result String Int\nlet bad xs = {call}");
    assert_eq!(
        notes(&body, call),
        [(
            "Ok \"oops\"".to_owned(),
            "this callback returns `Result String String` here".to_owned()
        )]
    );
}

#[test]
fn nested_use_stops_at_the_call_with_the_wrong_fixed_component() {
    let call = "run\n  use <- pair\n  42";
    let body = format!("{PAIR}bad : Unit -> (Int, Int)\nlet bad () =\n  use <- {call}");
    let related = notes(&body, call);
    let [(at, _)] = &related[..] else {
        panic!("{related:?}")
    };
    assert_eq!(at, "use <- pair", "{related:?}");
}

#[test]
fn named_and_ascribed_callbacks_keep_their_own_result_types() {
    for call in ["run named", "run ((fun () -> \"oops\") : Unit -> String)"] {
        let body = format!(
            "named : Unit -> String\nlet named () = \"oops\"\n\nbad : Unit -> Int\nlet bad () = {call}"
        );
        assert!(notes(&body, call).is_empty(), "{body}");
    }
}

#[test]
fn matching_returns_remain_diagnostic_free() {
    let text =
        format!("{HEAD}{RUN}good : Unit -> Int\nlet good () =\n  use <- run\n  use <- run\n  42\n");
    let diagnostics = check(&text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}
