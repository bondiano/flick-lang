//! One selection of official packages serves a session's check, its editor
//! queries, its emit and the REPL's phrases; sessions keep their own.

use serde_json::Value;

use crate::{ReplSession, Session};

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("JSON")
}

fn names(packages: &[&str]) -> Vec<String> {
    packages.iter().map(|p| (*p).to_owned()).collect()
}

/// The codes of the errors among `events`.
fn errors(events: &Value) -> Vec<String> {
    (events.as_array().expect("events").iter())
        .filter(|e| e["severity"] == "error")
        .map(|e| e["code"].as_str().expect("a code").to_owned())
        .collect()
}

const LIST: &str =
    "module Main exposing (doubled)\ndoubled : List Int\nlet doubled = List.map (* 2) [1, 2]\n";

const METHOD: &str = "module Main exposing (main)\nimport Http.Method exposing (Method(..))\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (Http.Method.to_string GET)\n";

#[test]
fn a_session_with_the_prelude_only_has_no_std() {
    let mut session = Session::new();
    assert_eq!(session.select_packages(Vec::new()), Vec::<String>::new());
    let events = json(&session.update(LIST));
    assert_eq!(errors(&events), ["FLICK-R021"], "{events}");
    let fixes = &events[0]["fixes"][0];
    assert!(
        fixes["message"]
            .as_str()
            .is_some_and(|m| m.contains("package picker")),
        "the fix points to the picker: {events}"
    );
    assert_eq!(session.select_packages(names(&["std"])), ["std"]);
    assert_eq!(json(&session.update(LIST)), serde_json::json!([]));
}

#[test]
fn an_optional_package_is_seen_once_selected_by_check_completion_and_emit() {
    let mut session = Session::new();
    let events = json(&session.update(METHOD));
    assert!(
        errors(&events).contains(&"FLICK-R021".to_owned()),
        "{events}"
    );
    let built = json(&session.emit("debug"));
    assert!(
        errors(&built["diagnostics"]).contains(&"FLICK-R021".to_owned()),
        "the build agrees with the check: {built}"
    );

    // a selection names what it adds; the packages it uses come with it
    assert_eq!(
        session.select_packages(names(&["http"])),
        ["std", "stream", "http"]
    );
    assert_eq!(json(&session.update(METHOD)), serde_json::json!([]));
    let at = u32::try_from(METHOD.find(".to_string").expect("a use")).expect("offset");
    let completions = json(&session.complete(at, true));
    assert!(
        (completions.as_array().expect("completions").iter()).any(|c| c["label"] == "to_string"),
        "{completions}"
    );
    let built = json(&session.emit("debug"));
    assert!(
        built["js"].as_str().is_some_and(|js| js.contains("Http")),
        "{built}"
    );

    // a package the playground does not offer stays out
    assert_eq!(
        session.select_packages(names(&["process"])),
        Vec::<String>::new()
    );
    assert!(errors(&json(&session.update(METHOD))).contains(&"FLICK-R021".to_owned()));
}

#[test]
fn two_sessions_keep_their_own_selection() {
    let mut with_http = Session::new();
    with_http.select_packages(names(&["std", "http"]));
    let mut without = Session::new();
    assert_eq!(json(&with_http.update(METHOD)), serde_json::json!([]));
    assert!(errors(&json(&without.update(METHOD))).contains(&"FLICK-R021".to_owned()));
    // and the first again, after the second analysed the same text
    assert_eq!(json(&with_http.update(METHOD)), serde_json::json!([]));
}

/// Whether `reply` of a REPL submission failed with `code`.
fn rejected_with(reply: &str, code: &str) -> bool {
    let reply = json(reply);
    reply["ok"] == false && errors(&reply["diagnostics"]).iter().any(|c| c == code)
}

#[test]
fn a_repl_session_sees_its_selection_and_keeps_it_on_reset() {
    let mut session = ReplSession::new();
    let ok = json(&session.submit("List.map (* 2) [1, 2]"));
    assert_eq!(ok["ok"], true, "{ok}");
    assert!(rejected_with(
        &session.submit("import Http.Method"),
        "FLICK-R021"
    ));

    assert_eq!(
        session.select_packages(names(&["http"])),
        ["std", "stream", "http"]
    );
    let imported = json(&session.submit("import Http.Method"));
    assert_eq!(imported["ok"], true, "{imported}");
    session.reset();
    let again = json(&session.submit("import Http.Method"));
    assert_eq!(again["ok"], true, "the selection outlives a reset: {again}");

    // the REPL runs on the VM, where `ui` does not hold
    assert_eq!(
        session.select_packages(names(&["ui"])),
        Vec::<String>::new()
    );
    assert!(rejected_with(
        &session.submit("List.map (* 2) [1]"),
        "FLICK-R021"
    ));

    let mut other = ReplSession::new();
    assert!(rejected_with(
        &other.submit("import Http.Method"),
        "FLICK-R021"
    ));
}

/// Whether a REPL session offers the module `module` to complete an empty input.
fn offers(session: &ReplSession, module: &str) -> bool {
    let items = json(&session.complete("", 0, false));
    (items.as_array().expect("completions").iter()).any(|item| item["label"] == module)
}

#[test]
fn a_repl_session_completes_the_modules_of_its_selection_only() {
    let mut session = ReplSession::new();
    assert!(offers(&session, "HashMap"));
    assert!(!offers(&session, "HttpApi"));

    session.select_packages(names(&["http"]));
    assert!(offers(&session, "HttpApi"));
    assert!(offers(&session, "Stream"), "with the packages http uses");

    session.select_packages(Vec::new());
    assert!(!offers(&session, "HashMap"));
}

#[test]
fn a_ui_block_needs_ui_in_the_selection() {
    let source = "module Main exposing (greeting)\nimport Ui exposing (plugin ui)\nlet greeting = ui { text \"hi\" }\n";
    let mut session = Session::new();
    let events = json(&session.update(source));
    assert!(
        errors(&events).contains(&"FLICK-R021".to_owned()),
        "{events}"
    );
    assert!(
        events.to_string().contains("in the package picker"),
        "{events}"
    );
    session.register_test_ui();
    session.select_packages(names(&["ui"]));
    assert_eq!(json(&session.update(source)), serde_json::json!([]));
}
