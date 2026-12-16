use std::collections::BTreeMap;

use super::super::{PrintableValue, Session, SessionPhraseKind};
use super::{accept, reject};
use crate::diagnostics::Severity;
use crate::source::SourceMap;
use crate::types::show_signature;

#[test]
fn phrase_log_classifies_every_kind_and_rolls_back_cleanly() {
    let mut session = Session::new();

    accept(&mut session, "import OrderedMap");
    accept(&mut session, "let base = 40");
    accept(&mut session, "let! xs = task { [1, 2, 3] }");
    accept(&mut session, "base + 2");
    accept(&mut session, "effect Ask =\n  ask : Unit ->{} Int");
    session
        .enter_handle("(try _ () with | Ask.ask () -> 7)")
        .expect("handle");
    accept(&mut session, "service Cfg =\n  port : Unit ->{} Int");
    session
        .enter_provide("Layer.succeed Cfg { port = fun () -> 8080 }")
        .expect("provide");

    // Failed phrase must not appear in phrase_log.
    let _ = reject(&mut session, "1 + \"nope\"");

    let kinds: Vec<(usize, SessionPhraseKind)> = session
        .phrase_log()
        .iter()
        .map(|entry| (entry.id, entry.kind))
        .collect();
    assert_eq!(
        kinds,
        vec![
            (1, SessionPhraseKind::Import),
            (2, SessionPhraseKind::Declaration),
            (3, SessionPhraseKind::LetBang),
            (4, SessionPhraseKind::Expression),
            (5, SessionPhraseKind::Declaration),
            (6, SessionPhraseKind::Handle),
            (7, SessionPhraseKind::Declaration),
            (8, SessionPhraseKind::Provide),
        ]
    );

    session.set_let_bang_snapshots(
        "Repl.P3",
        vec![(
            "xs".to_owned(),
            Some(PrintableValue::List {
                items: vec![
                    PrintableValue::Number("1".to_owned()),
                    PrintableValue::Number("2".to_owned()),
                    PrintableValue::Number("3".to_owned()),
                ],
                truncated: 0,
            }),
        )],
    );
    let lb = session.phrase_by_id(3).expect("phrase 3");
    assert_eq!(lb.let_bang_binders.len(), 1);
    assert_eq!(lb.let_bang_binders[0].name, "xs");
    assert!(lb.let_bang_binders[0].value.is_some());

    // Rolling back pops the last entry from phrase_log too.
    assert!(session.rollback_last());
    assert_eq!(session.phrase_log().len(), 7);
    assert!(session.phrase_by_id(8).is_none());
}

#[test]
fn lost_bindings_preserve_type_info_completion_and_fail_at_use_with_rerun_hint() {
    let mut session = Session::new();
    accept(&mut session, "import Ref");

    let mut reasons = BTreeMap::new();
    reasons.insert("r".to_owned(), "a mutable Ref".to_owned());
    let binders = session
        .enter_lost_let_bang(7, "let! r = Ref.make 10", &reasons)
        .expect("register lost let!");
    assert_eq!(binders, vec!["r"]);
    assert!(session.lost_bindings().contains_key("r"));

    // `:t r` still returns its exact original type.
    let ty = session.type_of_expr("r").expect(":t on lost binding");
    assert_eq!(show_signature(&ty), "Ref Int");

    // `:i r` still succeeds and mentions the lost status + `:rerun 7`.
    let info = session.info_of("r").expect(":i on lost binding");
    assert!(
        info.contains("Ref Int") && info.contains(":rerun 7"),
        "expected type and :rerun 7 hint in :i output:\n{info}"
    );

    // Completion still offers `r`, `:restart`, and `:rerun`.
    #[cfg(feature = "ide")]
    {
        let items = session.complete_pending("r", 1, false);
        assert!(
            items.iter().any(|c| c.label == "r"),
            "expected lost binding `r` in completion: {items:?}"
        );
        let cmds = session.complete_pending(":re", 3, false);
        assert!(
            cmds.iter().any(|c| c.label == ":restart") && cmds.iter().any(|c| c.label == ":rerun"),
            "expected :restart and :rerun in command completion: {cmds:?}"
        );
    }

    // Direct use of `r` is detected with `:rerun 7`.
    let direct = accept(&mut session, "Ref.get r");
    let direct_mod = direct.phrase.module.clone();
    let direct_comp = direct.compilation;
    let lost = session
        .check_uses_lost_binding(&direct_comp, &direct_mod)
        .expect("direct use must be detected");
    let msg = lost.diagnostic_message();
    assert!(
        msg.contains("`r`") && msg.contains(":rerun 7") && msg.contains("mutable Ref"),
        "unexpected lost diagnostic: {msg}"
    );
    session.rollback_last();

    let view = session.check_view("Ref.get r", None).expect("check view");
    let lost_in_view = session
        .check_uses_lost_binding(&view.compilation, &view.module)
        .expect("non-committing view must detect the lost binding");
    assert_eq!(lost_in_view.diagnostic_message(), msg);

    // Tainted declaration keeps `:t` intact and reports `:rerun 7` when called.
    let tainted = session
        .enter_lost_declaration(8, "let read_r () = Ref.get r", &lost)
        .expect("register tainted decl");
    assert_eq!(tainted, vec!["read_r"]);
    let read_ty = session
        .type_of_expr("read_r")
        .expect(":t on tainted declaration");
    assert!(
        show_signature(&read_ty).contains("Int"),
        "unexpected type for read_r: {}",
        show_signature(&read_ty)
    );

    let call = accept(&mut session, "read_r ()");
    let call_mod = call.phrase.module.clone();
    let call_comp = call.compilation;
    let indirect_lost = session
        .check_uses_lost_binding(&call_comp, &call_mod)
        .expect("indirect use via read_r must be detected");
    let indirect_msg = indirect_lost.diagnostic_message();
    assert!(
        indirect_msg.contains("read_r")
            && indirect_msg.contains(":rerun 7")
            && indirect_msg.contains(":rerun 8"),
        "unexpected indirect lost diagnostic: {indirect_msg}"
    );
    session.rollback_last();

    // Shadowing `r` with a fresh binding clears it from active `lost_bindings`.
    accept(&mut session, "let r = 99");
    assert!(!session.lost_bindings().contains_key("r"));
}

fn assert_saved_module_typechecks(module_name: &str, rendered: &str) {
    let mut sources = SourceMap::default();
    let file = sources.add(format!("{module_name}.fl"), rendered);
    let diags = crate::check(&sources, file);
    let errors: Vec<_> = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "saved module `{module_name}` failed typecheck with errors:\n{errors:#?}\n--- source ---\n{rendered}"
    );
}

#[test]
fn save_renders_valid_module_for_handle_arms_and_handler_without_let_bang() {
    // 1) `:handle | ...` + `let! x = task { Ask.ask () }`
    let mut session = Session::new();
    accept(&mut session, "effect Ask =\n  ask : Unit ->{} Int");
    session
        .enter_handle("| Ask.ask () -> 42")
        .expect("enter inline arm handle");
    accept(&mut session, "let! x = task { Ask.ask () }");

    let rendered = session
        .render_saved_module("HandledTask")
        .expect("render saved module with inline arms");
    assert!(
        rendered.contains("try\n") && rendered.contains("| Ask.ask () -> 42"),
        "expected `try ... with | Ask.ask () -> 42`, got:\n{rendered}"
    );
    assert!(
        rendered.contains("let x = await (task { Ask.ask () })"),
        "expected `await` on task let!, got:\n{rendered}"
    );
    assert_saved_module_typechecks("HandledTask", &rendered);

    // 2) `:handle | ...` with NO `let!` must still be preserved cleanly
    let mut no_let_bang = Session::new();
    accept(&mut no_let_bang, "effect Ask =\n  ask : Unit ->{} Int");
    no_let_bang
        .enter_handle("| Ask.ask () -> 42")
        .expect("enter inline arm handle");

    let rendered_only = no_let_bang
        .render_saved_module("HandledOnly")
        .expect("render saved module without let!");
    assert!(
        rendered_only.contains("| Ask.ask () -> 42"),
        "expected `:handle` without `let!` to be preserved, got:\n{rendered_only}"
    );
    assert_saved_module_typechecks("HandledOnly", &rendered_only);

    // 3) Handler-function expression `(try _ () with | Ask.ask () -> 42)` still works
    let mut fn_handler = Session::new();
    accept(&mut fn_handler, "effect Ask =\n  ask : Unit ->{} Int");
    fn_handler
        .enter_handle("(try _ () with | Ask.ask () -> 42)")
        .expect("enter function handle");
    accept(&mut fn_handler, "let! x = task { Ask.ask () }");
    let rendered_fn = fn_handler
        .render_saved_module("HandledFn")
        .expect("render saved module with handler expression");
    assert_saved_module_typechecks("HandledFn", &rendered_fn);
}

#[test]
fn save_keeps_let_bang_dependent_declarations_inside_session_in_order() {
    let mut session = Session::new();
    accept(&mut session, "let pure_helper n = n + 10");
    accept(&mut session, "let! x = task { 41 }");
    accept(&mut session, "let y = x + 1");
    accept(&mut session, "let z = y * 2");

    let rendered = session
        .render_saved_module("LetBangDeps")
        .expect("render saved module with let!-dependent declarations");
    let session_pos = rendered.find("let session () =").expect("session fn");
    let helper_pos = rendered.find("let pure_helper").expect("pure_helper");
    let x_pos = rendered
        .find("let x = await (task { 41 })")
        .expect("awaited let x");
    let y_pos = rendered.find("let y = x + 1").expect("let y");
    let z_pos = rendered.find("let z = y * 2").expect("let z");

    assert!(
        helper_pos < session_pos,
        "pure declaration must stay top-level:\n{rendered}"
    );
    assert!(
        session_pos < x_pos && x_pos < y_pos && y_pos < z_pos,
        "let!-dependent declarations must stay inside session () in order:\n{rendered}"
    );
    assert_saved_module_typechecks("LetBangDeps", &rendered);
}
