use super::super::{
    Session, collapse_repeated_notes, format_fix_diff, format_fix_report, render_diagnostics,
};
use super::{accept, reject, shown, type_of};
use crate::diagnostics::{Code, Diagnostic, Edit, Severity, codes};
use crate::source::{FileId, Span};

fn error_snippets<'a>(input: &'a str, diagnostics: &[Diagnostic]) -> Vec<(Code, &'a str)> {
    let mut errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.span.expect("phrase error span")))
        .collect();
    errors.sort_by_key(|(_, span)| span.start);
    errors
        .into_iter()
        .map(|(code, span)| (code, &input[span.range()]))
        .collect()
}

#[test]
fn function_body_errors_leave_out_inference_noise() {
    let mut session = Session::with_target("vm");
    let input = "let test x =\n  let mut a = 10\n  for i <- [2, 3, 3] do a + i\n  i";
    let diags = reject(&mut session, input);
    assert_eq!(
        error_snippets(input, &diags),
        [(codes::T003, "a + i"), (codes::T001, "i")]
    );
    assert!(diags.iter().any(|d| d.code == codes::R013));
    assert!(diags.iter().any(|d| d.code == codes::R020));
    assert!(session.value("test").is_none());

    accept(
        &mut session,
        "let test x =\n  let mut a = x\n  for i <- [2, 3, 3] do a = a + i\n  a",
    );
    assert_eq!(type_of(&session, "test"), "Int -> Int");
}

#[test]
fn function_body_errors_keep_local_and_unrelated_signature_errors() {
    let mut session = Session::with_target("vm");
    let foreign = "foreign pure parse from global \"Number.parseFloat\"\n  retry 3";
    let input = format!("{foreign}\nlet broken x = missing");
    let diags = reject(&mut session, &input);
    assert_eq!(
        error_snippets(&input, &diags),
        [
            (codes::T004, foreign),
            (codes::S011, "retry"),
            (codes::T001, "missing")
        ]
    );

    let input =
        "let good x = x + 1\nlet poly () =\n  value : a\n  let mut value = 1\n  value = 2\n  value";
    let diags = reject(&mut session, input);
    assert_eq!(error_snippets(input, &diags), [(codes::T013, "a")]);

    let input = "let broken (UnknownCtor x) = x";
    let diags = reject(&mut session, input);
    assert_eq!(
        error_snippets(input, &diags),
        [(codes::T001, "UnknownCtor")]
    );

    let input = "fun x -> missing";
    let diags = reject(&mut session, input);
    assert_eq!(error_snippets(input, &diags), [(codes::T001, "missing")]);

    let input = "let unsigned x = x + 1.0\n  @native \"Math.abs\" when js";
    let diags = reject(&mut session, input);
    assert_eq!(
        error_snippets(input, &diags),
        [(codes::T004, "let unsigned")]
    );
}

#[test]
fn input_mapped_diagnostic_renders_repl_source_not_generated_module() {
    let mut session = Session::with_target("vm");
    let diags = reject(&mut session, "1 + \"a\"");
    let rendered = render_diagnostics(session.sources(), &diags, false);

    assert!(
        rendered.contains("<repl:1>"),
        "missing <repl:1>:\n{rendered}"
    );
    assert!(
        rendered.contains("FLICK-T003"),
        "missing FLICK-T003:\n{rendered}"
    );
    assert!(
        rendered.contains("1 + \"a\""),
        "missing typed snippet:\n{rendered}"
    );
    assert!(
        rendered.contains("^^^"),
        "missing underline under \"a\":\n{rendered}"
    );
    assert!(
        !rendered.contains("Repl.P1") && !rendered.contains("Repl/P1.fl"),
        "generated module leaked into diagnostic:\n{rendered}"
    );
}

#[test]
fn multi_phrase_error_shows_call_and_earlier_definition_label() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let a = 1");
    accept(&mut session, "let b = 2");
    accept(&mut session, "let f = (+ 1)");

    let diags = reject(&mut session, "f \"hello\"");
    let rendered = render_diagnostics(session.sources(), &diags, false);

    assert!(
        rendered.contains("<repl:4>"),
        "missing <repl:4>:\n{rendered}"
    );
    assert!(
        rendered.contains("<repl:3>"),
        "missing <repl:3>:\n{rendered}"
    );
    assert!(
        rendered.contains("f \"hello\""),
        "missing call snippet:\n{rendered}"
    );
    assert!(
        rendered.contains("let f = (+ 1)"),
        "missing definition snippet:\n{rendered}"
    );
    assert!(
        !rendered.contains("Repl/P3") && !rendered.contains("Repl/P4"),
        "generated module paths leaked:\n{rendered}"
    );

    // Piped call also links back to `<repl:3>`.
    let piped = reject(&mut session, "\"hello\" |> f");
    let piped_rendered = render_diagnostics(session.sources(), &piped, false);
    assert!(
        piped_rendered.contains("<repl:4>") && piped_rendered.contains("<repl:3>"),
        "expected both <repl:4> and <repl:3> for piped call:\n{piped_rendered}"
    );
}

#[test]
fn repeated_notes_collapse_without_truncating_long_diagnostics() {
    let file = FileId::new(0);
    let span = Span::new(file, 0, 1);
    let long_body = (0..40)
        .map(|i| format!("detail line {i}: explanation text that must remain intact"))
        .collect::<Vec<_>>()
        .join("\n");
    let safe_edit = Edit {
        span,
        replacement: "fixed".to_owned(),
    };
    let d1 = Diagnostic::error(codes::T003, long_body.clone(), span)
        .with_related(span, "same label")
        .with_related(span, "same label")
        .with_fix(|| ("repeated help note", Vec::new()))
        .with_fix(|| ("repeated help note", Vec::new()))
        .with_safe_fix(|| ("apply safe fix", vec![safe_edit.clone()]));
    let d2 = Diagnostic::error(codes::T003, "second error", span)
        .with_fix(|| ("repeated help note", Vec::new()));
    let n1 = Diagnostic::new(codes::T003, Severity::Note, "identical note").with_span(span);
    let n2 = Diagnostic::new(codes::T003, Severity::Note, "identical note").with_span(span);
    let n3 = Diagnostic::new(codes::T003, Severity::Note, "identical note").with_span(span);

    let collapsed = collapse_repeated_notes(&[d1, d2, n1, n2, n3]);
    assert_eq!(collapsed.len(), 3, "3 identical notes should collapse to 1");
    assert_eq!(
        collapsed[0].message, long_body,
        "long diagnostic message must never be truncated"
    );
    assert_eq!(
        collapsed[0].related.len(),
        1,
        "duplicate related labels should collapse"
    );
    assert_eq!(
        collapsed[0].fixes.len(),
        2,
        "one help note plus intact safe fix"
    );
    assert!(collapsed[0].fixes[1].safe);
    assert_eq!(collapsed[0].fixes[1].edits, [safe_edit]);
    assert!(
        collapsed[1].fixes.is_empty(),
        "repeated edit-less help note on second diagnostic should collapse"
    );
    assert_eq!(collapsed[2].message, "identical note (repeated 3 times)");
}

#[test]
fn typed_hole_reports_expected_type_ranks_locals_session_imports_and_never_commits() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "import List");
    accept(&mut session, "let double = (* 2)");
    accept(&mut session, "let greet = (\"hi \" ++)");

    let diags = reject(&mut session, "List.map _ [1, 2]");
    let rendered = render_diagnostics(session.sources(), &diags, false);

    assert_eq!(
        session.phrases().len(),
        3,
        "hole phrase must never be committed"
    );
    assert!(
        diags.iter().any(|d| d.code == codes::T024),
        "expected FLICK-T024: {}",
        shown(&diags)
    );
    assert!(
        rendered.contains("found hole : Int -> "),
        "expected `found hole : Int -> <var>`:\n{rendered}"
    );
    assert!(
        rendered.contains("double : Int -> Int"),
        "expected session fit `double : Int -> Int`:\n{rendered}"
    );
    assert!(
        !rendered.contains("greet :"),
        "non-matching `greet : String -> String` must not be listed:\n{rendered}"
    );

    // Locals rank before earlier REPL phrases, which rank before open imports.
    let local_diags = reject(
        &mut session,
        "fun (local_fn : Int -> Int) -> List.map _ [1, 2]",
    );
    let local_rendered = render_diagnostics(session.sources(), &local_diags, false);
    let pos_local = local_rendered
        .find("local_fn : Int -> Int")
        .unwrap_or_else(|| panic!("missing local fit:\n{local_rendered}"));
    let pos_session = local_rendered
        .find("double : Int -> Int")
        .unwrap_or_else(|| panic!("missing session fit:\n{local_rendered}"));
    assert!(
        pos_local < pos_session,
        "local fit should rank before session fit:\n{local_rendered}"
    );
    if let Some(pos_prelude) = local_rendered.find("show :") {
        assert!(
            pos_session < pos_prelude,
            "session fit should rank before Prelude open import:\n{local_rendered}"
        );
    }

    // Non-application hole: `1 + _` reports `found hole : Int`.
    accept(&mut session, "let answer = 42");
    let add_diags = reject(&mut session, "1 + _");
    let add_rendered = render_diagnostics(session.sources(), &add_diags, false);
    assert!(
        add_rendered.contains("found hole : Int"),
        "expected `found hole : Int` for `1 + _`:\n{add_rendered}"
    );
    assert!(
        add_rendered.contains("answer : Int"),
        "expected `answer : Int` fit:\n{add_rendered}"
    );

    // Multiple holes report each hole independently.
    let multi = reject(&mut session, "List.map _ _");
    let t024_count = multi.iter().filter(|d| d.code == codes::T024).count();
    assert_eq!(
        t024_count,
        2,
        "expected 2 hole diagnostics: {}",
        shown(&multi)
    );

    // Wildcard patterns are NOT treated as expression holes.
    accept(
        &mut session,
        "type Tag = Tag Int\ninstance Show Tag =\n  let show _ = \"<tag>\"",
    );

    // Parenthesized application sections like `(show _)` are valid lambdas, not typed holes.
    accept(&mut session, "let apply_int f = f 42");
    accept(&mut session, "apply_int (show _)");
    assert_eq!(type_of(&session, "it"), "String");

    // Signed partial-application declarations like `let doubled = List.map (* 2) _` check cleanly.
    accept(
        &mut session,
        "doubled : List Int -> List Int\nlet doubled = List.map (* 2) _",
    );
    accept(&mut session, "doubled [1, 2, 3]");
    assert_eq!(type_of(&session, "it"), "List Int");
}

#[test]
fn fix_plan_applies_safe_fixes_formats_diff_and_refuses_unsafe() {
    let mut session = Session::with_target("vm");
    assert!(session.plan_last_fix().is_none());

    // Safe fix: ambiguous record in braces of `if` branch (`FLICK-T074`) when
    // a field name collides with an in-scope `let mut` binding.
    let bad = "if true then { let mut a = 0; ignore a; if true then { a = 1 } else ({ a = 2 }) } else ({ a = 3 })";
    let fixed = "if true then { let mut a = 0; ignore a; if true then ({ a = 1 }) else ({ a = 2 }) } else ({ a = 3 })";
    let diags = reject(&mut session, bad);
    assert!(
        diags.iter().any(|d| d.code == codes::T074),
        "expected T074: {}",
        shown(&diags)
    );
    let plan = session.plan_last_fix().expect("failed phrase recorded");
    assert_eq!(plan.rewritten.as_deref(), Some(fixed));
    assert!(!plan.applied_safe.is_empty());
    let diff = format_fix_diff(
        &plan.original,
        plan.rewritten.as_deref().expect("rewritten phrase"),
        false,
    );
    assert!(
        diff.contains(&format!("- {bad}")) && diff.contains(&format!("+ {fixed}")),
        "unexpected diff:\n{diff}"
    );

    // Resubmitting rewritten phrase succeeds and clears `last_failed`.
    let fixed_src = plan.rewritten.expect("rewritten phrase");
    accept(&mut session, &fixed_src);
    assert_eq!(type_of(&session, "it"), "{ a : Int }");
    assert!(session.plan_last_fix().is_none());

    // Unsafe-only fix (`did you mean total?`) must NEVER be auto-applied.
    accept(&mut session, "let total = 10");
    let typo_diags = reject(&mut session, "totl + 1");
    assert!(
        typo_diags.iter().any(|d| d.code == codes::T001),
        "expected T001: {}",
        shown(&typo_diags)
    );
    let unsafe_plan = session.plan_last_fix().expect("typo recorded");
    assert!(
        unsafe_plan.rewritten.is_none(),
        "unsafe fix must never produce rewritten text"
    );
    assert!(
        unsafe_plan
            .unsafe_fixes
            .iter()
            .any(|u| u.code == "FLICK-T001" && u.message.contains("total")),
        "expected unsafe fix listing: {unsafe_plan:?}"
    );
    let report = format_fix_report(&unsafe_plan, false);
    assert!(
        report.contains("no safe fixes") && report.contains("unsafe fixes (not applied)"),
        "unexpected unsafe report:\n{report}"
    );
}
