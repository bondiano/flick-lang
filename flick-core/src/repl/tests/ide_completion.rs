//! Unit and performance tests for live-session REPL completion (`#1007`).

use std::time::{Duration, Instant};

use crate::iface::{Decl, Entity, Export, Interface, Namespace};
use crate::repl::{ModuleOrigin, Session};
use crate::types::Type;

use super::accept;

#[test]
fn completes_earlier_phrases_shadowing_let_bang_and_docs() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let counter = 1");
    accept(&mut session, "/// Adds one to an integer.\nlet inc = (+ 1)");
    accept(&mut session, "let! answer = task { 42 }");

    let items = session.complete_pending("cou", 3, false);
    let counter = items
        .iter()
        .find(|c| c.label == "counter")
        .expect("counter candidate");
    assert_eq!(counter.kind, "value");
    assert_eq!(counter.detail.as_deref(), Some("Int"));

    let inc = items
        .iter()
        .find(|c| c.label == "inc")
        .expect("inc candidate");
    assert_eq!(inc.kind, "value");
    assert_eq!(inc.detail.as_deref(), Some("Int -> Int"));
    assert_eq!(
        inc.documentation.as_deref(),
        Some("Adds one to an integer.")
    );

    let answer = items
        .iter()
        .find(|c| c.label == "answer")
        .expect("let! answer candidate");
    assert_eq!(answer.kind, "value");
    assert_eq!(answer.detail.as_deref(), Some("Int"));

    // Synthetic phrase modules (`P1`, `P2`, ...) and uninitialized `it` must not leak.
    assert!(
        !items.iter().any(|c| c.kind == "module" && c.label == "P1"),
        "synthetic P1 leaked into completions: {items:?}"
    );
    assert!(
        !items.iter().any(|c| c.label == "it"),
        "uninitialized `it` leaked into completions: {items:?}"
    );

    // Shadowing `counter` replaces its type and appears exactly once.
    accept(&mut session, "let counter = \"hello\"");
    let after_shadow = session.complete_pending("cou", 3, false);
    let matches: Vec<_> = after_shadow
        .iter()
        .filter(|c| c.label == "counter")
        .collect();
    assert_eq!(
        matches.len(),
        1,
        "shadowed name must appear once: {matches:?}"
    );
    assert_eq!(matches[0].detail.as_deref(), Some("String"));
}

#[test]
fn completes_module_paths_records_constructors_services_and_locals() {
    let mut session = Session::with_target("vm");
    accept(
        &mut session,
        "type alias User = { name : String; age : Int }",
    );
    accept(
        &mut session,
        "user : User\nlet user = { name = \"ada\"; age = 36 }",
    );
    accept(&mut session, "let anon = { x = 1; y = true }");
    accept(&mut session, "type Shape = Circle Float | Rect Float Float");
    accept(&mut session, "effect Ask =\n  ask : Unit ->{} Int");
    accept(&mut session, "import List as L");

    // Stdlib `List.` functions with signatures and doc comments.
    let list_items = session.complete_pending("List.", 4, true);
    let map_item = list_items
        .iter()
        .find(|c| c.label == "map")
        .expect("List.map candidate");
    assert_eq!(map_item.kind, "value");
    assert!(
        map_item
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("List")),
        "expected List signature for map, got {:?}",
        map_item.detail
    );

    // Module alias `L.` resolves to `List`.
    let alias_items = session.complete_pending("L.", 1, true);
    assert!(
        alias_items.iter().any(|c| c.label == "map"),
        "alias L. should expose List.map: {alias_items:?}"
    );

    // Record alias fields after `user.`.
    let rec_fields = session.complete_pending("user.", 4, true);
    assert!(
        rec_fields.iter().any(|c| c.label == "name"
            && c.kind == "field"
            && c.detail.as_deref() == Some("String")),
        "expected name : String field: {rec_fields:?}"
    );
    assert!(
        rec_fields
            .iter()
            .any(|c| c.label == "age" && c.kind == "field" && c.detail.as_deref() == Some("Int")),
        "expected age : Int field: {rec_fields:?}"
    );

    // Anonymous record fields after `anon.`.
    let anon_fields = session.complete_pending("anon.", 4, true);
    assert!(
        anon_fields
            .iter()
            .any(|c| c.label == "x" && c.kind == "field" && c.detail.as_deref() == Some("Int")),
        "expected x : Int field: {anon_fields:?}"
    );

    // Constructors (`Some` from Prelude and user-defined `Circle`).
    let expr_items = session.complete_pending("Some", 4, false);
    let some_ctor = expr_items
        .iter()
        .find(|c| c.label == "Some")
        .expect("Some constructor");
    assert_eq!(some_ctor.kind, "constructor");
    assert!(
        some_ctor
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("Option")),
        "expected Option result type for Some, got {:?}",
        some_ctor.detail
    );
    let circle_ctor = expr_items
        .iter()
        .find(|c| c.label == "Circle")
        .expect("Circle constructor");
    assert_eq!(circle_ctor.kind, "constructor");
    assert_eq!(circle_ctor.detail.as_deref(), Some("Float -> Shape"));

    // Effect/service operations after `Ask.`.
    let ask_ops = session.complete_pending("Ask.", 3, true);
    let ask_op = ask_ops
        .iter()
        .find(|c| c.label == "ask")
        .expect("Ask.ask operation");
    assert_eq!(ask_op.kind, "operation");
    assert!(
        ask_op.detail.as_deref().is_some_and(|d| d.contains("Int")),
        "expected Ask.ask signature, got {:?}",
        ask_op.detail
    );

    // Local parameters inside a pending lambda.
    let lambda_src = "fun local_param -> local_";
    let local_items = session.complete_pending(
        lambda_src,
        u32::try_from(lambda_src.len()).expect("len"),
        false,
    );
    assert!(
        local_items
            .iter()
            .any(|c| c.label == "local_param" && c.kind == "local"),
        "expected local_param in lambda completions: {local_items:?}"
    );
}

#[test]
fn completes_alloc_and_time_flags_and_expression_arguments() {
    let mut session = Session::new();
    session.enter("let test_val = 10 - 10").expect("decl");

    let alloc_flags = session.complete_pending(":alloc --", 9, false);
    assert!(
        alloc_flags.iter().any(|c| c.label == "--check-leaks"),
        "expected --check-leaks flag: {alloc_flags:?}"
    );

    let alloc_expr = session.complete_pending(":alloc --check-leaks test_", 26, false);
    assert!(
        alloc_expr.iter().any(|c| c.label == "test_val"),
        "expected test_val after :alloc --check-leaks: {alloc_expr:?}"
    );

    let time_flags = session.complete_pending(":time --", 8, false);
    assert!(
        time_flags.iter().any(|c| c.label == "--runs"),
        "expected --runs flag: {time_flags:?}"
    );

    let time_expr = session.complete_pending(":time --runs 5 test_", 20, false);
    assert!(
        time_expr.iter().any(|c| c.label == "test_val"),
        "expected test_val after :time --runs 5: {time_expr:?}"
    );
}

#[test]
fn completes_repl_commands_and_typed_arguments() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let counter = 1");
    accept(&mut session, "type Box a = Box a");

    // Register a project module interface so `:browse` and expressions see it.
    let mut proj_iface = Interface {
        module: "App.Users".to_owned(),
        ..Interface::default()
    };
    proj_iface.exports.push(Export {
        entity: Entity {
            module: "App.Users".to_owned(),
            namespace: Namespace::Value,
            name: "find_user".to_owned(),
        },
        decl: Decl::Let,
        scheme: Some(Type::Con {
            module: "Prelude".to_owned(),
            name: "Int".to_owned(),
        }),
        definition: None,
        parent: None,
        at: None,
        blocked: None,
        via: Vec::new(),
    });
    session.set_extra_interfaces(vec![(proj_iface, ModuleOrigin::Project)]);

    // `:` lists every REPL command.
    let cmds = session.complete_pending(":", 1, false);
    for expected in [
        ":t", ":k", ":i", ":browse", ":doc", ":search", ":load", ":set", ":backend", ":compare",
        ":js", ":go", ":ir", ":bc", ":fix", ":fix!", ":handle", ":provide", ":bg", ":jobs",
        ":kill", ":output", ":paste", ":help", ":quit", ":watch", ":watches", ":unwatch",
    ] {
        assert!(
            cmds.iter()
                .any(|c| c.label == expected && c.kind == "command"),
            "missing command `{expected}` in {cmds:?}"
        );
    }

    // `:browse Li` completes module names (std + project).
    let browse_li = session.complete_pending(":browse Li", 10, false);
    assert!(
        browse_li
            .iter()
            .any(|c| c.label == "List" && c.kind == "module"),
        "expected List in `:browse Li`: {browse_li:?}"
    );
    let browse_app = session.complete_pending(":browse App", 11, false);
    assert!(
        browse_app
            .iter()
            .any(|c| c.label == "App.Users" && c.kind == "module"),
        "expected App.Users in `:browse App`: {browse_app:?}"
    );

    let list_app = session.complete_pending(":ls App.", 7, true);
    assert!(
        list_app
            .iter()
            .any(|c| c.label == "Users" && c.kind == "module"),
        "expected child namespace in `:ls App.`: {list_app:?}"
    );

    // `:set` completes options and option values.
    let set_opts = session.complete_pending(":set ", 5, false);
    for opt in [
        "editmode",
        "print-depth",
        "print-width",
        "timeout",
        "replay-effects",
    ] {
        assert!(
            set_opts.iter().any(|c| c.label == opt),
            "missing `:set` option `{opt}`: {set_opts:?}"
        );
    }
    let edit_vals = session.complete_pending(":set editmode ", 14, false);
    assert!(edit_vals.iter().any(|c| c.label == "emacs"));
    assert!(edit_vals.iter().any(|c| c.label == "vi"));

    // `:backend` completes backend names.
    let backends = session.complete_pending(":backend ", 9, false);
    for b in ["vm", "js", "go"] {
        assert!(
            backends.iter().any(|c| c.label == b),
            "missing backend `{b}`: {backends:?}"
        );
    }
}

#[test]
fn completes_inspect_kind_and_flagged_command_arguments() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let counter = 1");
    accept(&mut session, "type Box a = Box a");

    // `:i` and `:doc` carry signatures for session symbols and module members.
    let info_c = session.complete_pending(":i cou", 6, false);
    let info_counter = info_c
        .iter()
        .find(|c| c.label == "counter")
        .expect(":i counter");
    assert_eq!(info_counter.detail.as_deref(), Some("Int"));

    let doc_list = session.complete_pending(":doc List.ma", 12, false);
    let doc_map = doc_list
        .iter()
        .find(|c| c.label == "map")
        .expect(":doc List.map");
    assert!(
        doc_map
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("List")),
        "expected signature for `:doc List.map`: {doc_map:?}"
    );

    // `:k` completes types with their kind.
    let kind_b = session.complete_pending(":k Bo", 5, false);
    let kind_box = kind_b.iter().find(|c| c.label == "Box").expect(":k Box");
    assert_eq!(kind_box.kind, "type");
    assert!(kind_box.detail.is_some());

    // `:ir --` completes flags; `:t cou` completes expressions.
    let ir_flags = session.complete_pending(":ir --", 6, false);
    assert!(ir_flags.iter().any(|c| c.label == "--opt"));
    let type_c = session.complete_pending(":t cou", 6, false);
    assert!(
        type_c
            .iter()
            .any(|c| c.label == "counter" && c.detail.as_deref() == Some("Int"))
    );
}

/// Acceptance criterion: in a 200-phrase session, completion reuses the checked
/// session without re-checking any earlier phrases and stays within budget.
///
/// Debug-build budget: <= 500 ms per completion query across 200 phrases
/// (release builds complete in single-digit milliseconds).
#[test]
fn completion_in_200_phrase_session_rechecks_zero_phrases_within_budget() {
    const DEBUG_COMPLETION_BUDGET: Duration = Duration::from_millis(500);

    let mut session = Session::with_target("vm");
    for n in 1..=200 {
        accept(&mut session, &format!("let v{n} = {n}"));
    }

    // Verify zero earlier phrases are re-checked during pending analysis.
    let pending = session
        .analyze_pending_phrase("v200", false)
        .expect("pending analysis");
    assert_eq!(
        pending.rechecked_earlier, 0,
        "completion must never re-check earlier phrases"
    );

    // Warm one call to avoid cold one-time stdlib lazy init skew, then measure.
    let _ = session.complete_pending("v1", 2, false);

    let start = Instant::now();
    let items = session.complete_pending("v200", 4, false);
    let elapsed = start.elapsed();

    let v200 = items
        .iter()
        .find(|c| c.label == "v200")
        .expect("v200 candidate");
    assert_eq!(v200.detail.as_deref(), Some("Int"));
    assert!(
        items.iter().any(|c| c.label == "v1"),
        "earlier phrase v1 must remain visible"
    );
    assert!(
        elapsed <= DEBUG_COMPLETION_BUDGET,
        "200-phrase completion took {elapsed:?}, exceeding budget {DEBUG_COMPLETION_BUDGET:?}"
    );
}

#[test]
fn non_char_boundary_and_out_of_bounds_offsets_do_not_panic() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let counter = 1");

    let cyrillic = "привет";
    for at in [0, 1, 2, 3, 5, 11, 12, 999] {
        let _ = session.complete_pending(cyrillic, at, false);
        let _ = session.complete_pending(cyrillic, at, true);
        let _ = session.hover_pending(cyrillic, at);
        let _ = session.signature_help_pending(cyrillic, at);
    }

    // Command arguments with multi-byte characters and multi-byte separators/whitespace.
    for input in [
        ":t привет",
        ":k привет",
        ":doc 👍cou",
        ":ls 👍cou",
        ":set привет",
        ":ir \u{00a0}--opt",
        ":привет",
    ] {
        for at in [0, 1, 2, 4, 5, 7, 9, 999] {
            let _ = session.complete_pending(input, at, false);
            let _ = session.hover_pending(input, at);
            let _ = session.signature_help_pending(input, at);
        }
    }
}

#[test]
fn live_signatures_follow_the_cursor_across_pending_arguments() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "let join x n = x ++ show (n + 1)");
    for (input, active) in [
        ("join ", 0),
        ("join \"🐝\" ", 1),
        (":t join \"a\" ", 1),
        ("join \"a\" 2", 1),
    ] {
        let help = session
            .signature_help_pending(input, u32::MAX)
            .unwrap_or_else(|| panic!("missing help for {input:?}"));
        assert_eq!(help.active, active, "{input:?}");
        let (start, end) = help.params[active];
        assert_eq!(
            &help.label[start as usize..end as usize],
            ["String", "Int"][active]
        );
    }
    let input = "List.map (fun x -> x + 1) ";
    let help = session
        .signature_help_pending(input, u32::MAX)
        .expect("implicit std prelude");
    assert_eq!(help.active, 1);
    let (from, to) = help.params[1];
    assert_eq!(&help.label[from as usize..to as usize], "List Int");
    for input in ["join \"x\" 1 ", "// join ", "let x = 1", "1 + 2"] {
        assert_eq!(
            session.signature_help_pending(input, u32::MAX),
            None,
            "{input:?}"
        );
    }
}
