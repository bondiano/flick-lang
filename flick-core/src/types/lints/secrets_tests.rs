use crate::diagnostics::Severity;
use crate::source::Span;
use crate::types::lint_tests::check;

/// Each `FLICK-T143` of `body` in a module that imports both modules: the
/// text at its span, then the text at each related span.
fn flows(body: &str) -> Vec<Vec<String>> {
    let src = format!(
        "module App.A exposing (..)\n\nimport Log exposing (Log)\nimport Redacted\n\n{body}"
    );
    let at = |span: Span| src[span.start as usize..span.end as usize].to_owned();
    let found = check(&src);
    assert!(
        found.iter().all(|d| d.severity != Severity::Error),
        "{found:?}"
    );
    (found.into_iter())
        .filter(|d| d.code.to_string() == "FLICK-T143")
        .map(|d| {
            assert_eq!(d.severity, Severity::Warning);
            assert!(
                d.fixes.iter().all(|fix| fix.edits.is_empty()),
                "no edit is safe here"
            );
            let related = d.related.iter().map(|related| at(related.span));
            [at(d.span.expect("a span"))]
                .into_iter()
                .chain(related)
                .collect()
        })
        .collect()
}

#[test]
fn a_secret_is_followed_from_its_reveal_to_the_message() {
    assert_eq!(
        flows(
            r#"report : Redacted String ->{Log} Unit
let report secret =
  let token = Redacted.reveal secret
  let message = "Authorization: Bearer \{token}"
  Log.info message
"#
        ),
        [["message", "Redacted.reveal secret", "token", "message"]]
    );
}

#[test]
fn every_way_to_write_the_call_is_seen() {
    for (line, message) in [
        (
            "Log.warn (Redacted.reveal secret)",
            "(Redacted.reveal secret)",
        ),
        (
            "Log.debug (\"t=\" ++ Redacted.reveal secret ++ \";\")",
            "(\"t=\" ++ Redacted.reveal secret ++ \";\")",
        ),
        (
            "secret |> Redacted.reveal |> Log.error",
            "secret |> Redacted.reveal",
        ),
        (
            "Log.Log.write \"info\" (Redacted.reveal secret)",
            "(Redacted.reveal secret)",
        ),
        (
            "Log.Log.write \"info\" <| Redacted.reveal secret",
            "Redacted.reveal secret",
        ),
    ] {
        let found = flows(&format!(
            "f : Redacted String ->{{Log}} Unit\nlet f secret = {line}\n"
        ));
        assert_eq!(found.len(), 1, "{line}");
        assert_eq!(found[0][0], message, "{line}");
        assert!(found[0][1].contains("Redacted.reveal"), "{line}");
    }
}

#[test]
fn a_renamed_import_is_seen() {
    let src = "module App.A exposing (..)\n\nimport Log exposing (Log, info)\nimport Redacted as Secret\n\nf : Redacted String ->{Log} Unit\nlet f secret = info (Secret.reveal secret)\n";
    let found = check(src);
    assert!(
        found.iter().any(|d| d.code.to_string() == "FLICK-T143"),
        "{found:?}"
    );
}

#[test]
fn what_is_not_a_revealed_secret_is_left_alone() {
    let none: Vec<Vec<String>> = Vec::new();
    for body in [
        // masked, constant, and used outside a log
        "f : Redacted String ->{Log} Unit\nlet f secret = Log.info (show secret)\n",
        "f : Redacted String ->{Log} Unit\nlet f _ = Log.info \"signed in\"\n",
        "f : Redacted String -> String\nlet f secret = \"Bearer \" ++ Redacted.reveal secret\n",
        // the level is no message
        "f : Redacted String ->{Log} Unit\nlet f secret = Log.Log.write (Redacted.reveal secret) \"text\"\n",
        // another function of that name
        "reveal : String -> String\nlet reveal x = x ++ \"!\"\n\nf : String ->{Log} Unit\nlet f name = Log.info (reveal name)\n",
        // a shadowed name
        "f : Redacted String -> Option String ->{Log} Unit\nlet f secret name =\n  let token = Redacted.reveal secret\n  match name with\n  | Some token -> Log.info token\n  | None -> Log.info (show (String.length token))\n",
    ] {
        assert_eq!(flows(body), none, "{body}");
    }
}

#[test]
fn the_report_does_not_hold_the_secret() {
    let src = "module App.A exposing (..)\n\nimport Log exposing (Log)\nimport Redacted\n\nf : Unit ->{Log} Unit\nlet f () =\n  let token = Redacted.reveal (Redacted.make \"hunter2-canary\")\n  Log.info \"token \\{token}\"\n";
    let found = check(src);
    let warning = (found.iter()).find(|d| d.code.to_string() == "FLICK-T143");
    let shown = format!("{:?}", warning.expect("the warning"));
    assert!(!shown.contains("canary"), "{shown}");
}

#[test]
fn a_long_chain_of_names_is_looked_at_once() {
    let names: Vec<String> = (1..40)
        .map(|i| format!("  let a{i} = a{p} ++ a{p}", p = i - 1))
        .collect();
    let body = format!(
        "f : String ->{{Log}} Unit\nlet f a0 =\n{}\n  Log.info a39\n",
        names.join("\n")
    );
    assert_eq!(flows(&body), Vec::<Vec<String>>::new());
}
