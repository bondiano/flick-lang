//! Unit tests for `:compare` flag parsing, literalization, numeric-policy
//! agreement, table formatting, and non-data / `--pure` enforcement.

use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::repl::{PrintOptions, PrintableValue, Session, TypePrintContext};
use flick_core::source::FileId;
use flick_core::syntax::parse;
use flick_core::types::Type;

use super::format::{printable_values_agree, render_compare_table, rows_agree};
use super::literal::{let_declaration_for_binder, printable_to_flick_literal};
use super::parse::{CompareArgs, expr_after_flags, parse_compare_args};
use super::{CompareOutcome, ComparePlan, CompareRow};
use crate::repl::backend_prepare::attach_graph;
use crate::repl::backend_session::TempSessionDir;
use crate::repl::backend_switch::SwitchingReplEngine;
use crate::repl::config::ProjectContext;
use crate::repl::engine::{EngineResponse, ReplEngine};
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::{LoopOptions, run_eval_phrases};

fn con(name: &str) -> Type {
    Type::Con {
        module: String::new(),
        name: name.to_owned(),
    }
}

#[test]
fn parses_compare_flags_in_any_order_and_preserves_negative_expr() {
    assert_eq!(
        parse_compare_args("1 + 2").expect("parse simple expr"),
        CompareArgs {
            backends: None,
            pure: false,
            expr: "1 + 2".to_owned(),
        }
    );
    assert_eq!(
        parse_compare_args("--backends vm,js,go,ext,js 40 + 2").expect("parse backends flag"),
        CompareArgs {
            backends: Some(vec![
                "vm".to_owned(),
                "js".to_owned(),
                "go".to_owned(),
                "ext".to_owned(),
            ]),
            pure: false,
            expr: "40 + 2".to_owned(),
        }
    );
    assert_eq!(
        parse_compare_args("--pure --backends=vm,js Console.log \"x\"").expect("parse pure flag"),
        CompareArgs {
            backends: Some(vec!["vm".to_owned(), "js".to_owned()]),
            pure: true,
            expr: "Console.log \"x\"".to_owned(),
        }
    );
    assert_eq!(
        parse_compare_args("-1 + 2")
            .expect("parse negative expr")
            .expr,
        "-1 + 2"
    );
    assert_eq!(expr_after_flags("--pure --backends vm,js 1 +"), "1 +");
    assert!(parse_compare_args("").is_err());
    assert!(parse_compare_args("--pure").is_err());
    assert!(parse_compare_args("--backends").is_err());
    assert!(parse_compare_args("--backends vm,,js 1").is_err());
    assert!(parse_compare_args("--bogus 1").is_err());
}

#[test]
fn literalizes_plain_data_and_classifies_non_data_reasons() {
    let ctx = TypePrintContext::default();
    assert_eq!(
        printable_to_flick_literal(&PrintableValue::Unit, None, &ctx).expect("unit literal"),
        "()"
    );
    assert_eq!(
        printable_to_flick_literal(&PrintableValue::String("a\nb".to_owned()), None, &ctx)
            .expect("string literal"),
        "\"a\\nb\""
    );
    assert_eq!(
        printable_to_flick_literal(
            &PrintableValue::Number("42".to_owned()),
            Some(&con("Int64")),
            &ctx,
        )
        .expect("int64 literal"),
        "42i64"
    );
    assert_eq!(
        printable_to_flick_literal(
            &PrintableValue::Number("NaN".to_owned()),
            Some(&con("Float")),
            &ctx,
        )
        .expect("nan literal"),
        "(0.0 / 0.0)"
    );
    let empty_int_list = Type::App {
        head: Box::new(con("List")),
        arg: Box::new(con("Int")),
    };
    assert_eq!(
        let_declaration_for_binder(
            "xs",
            &PrintableValue::List {
                items: Vec::new(),
                truncated: 0,
            },
            Some(&empty_int_list),
            &ctx,
        )
        .expect("typed empty list"),
        "let xs : List Int = []"
    );

    assert_eq!(
        printable_to_flick_literal(&PrintableValue::Opaque("Socket".to_owned()), None, &ctx)
            .expect_err("opaque must fail"),
        "a host resource"
    );
    assert_eq!(
        printable_to_flick_literal(
            &PrintableValue::Ref(Box::new(PrintableValue::Number("1".to_owned()))),
            None,
            &ctx,
        )
        .expect_err("ref must fail"),
        "a mutable Ref"
    );
    assert_eq!(
        printable_to_flick_literal(&PrintableValue::Function, None, &ctx)
            .expect_err("function must fail"),
        "a function closure"
    );
    assert_eq!(
        printable_to_flick_literal(
            &PrintableValue::Record {
                fields: vec![(
                    "conn".to_owned(),
                    PrintableValue::Opaque("Socket".to_owned()),
                )],
                truncated: 0,
            },
            None,
            &ctx,
        )
        .expect_err("nested opaque must fail"),
        "a host resource"
    );
}

#[test]
fn numeric_policy_equality_handles_same_value_zero_and_64bit_ints() {
    let float_ty = con("Float");
    let int64_ty = con("Int64");
    assert!(printable_values_agree(
        &PrintableValue::Number("NaN".to_owned()),
        &PrintableValue::Number("NaN".to_owned()),
        Some(&float_ty),
    ));
    assert!(printable_values_agree(
        &PrintableValue::Number("-0.0".to_owned()),
        &PrintableValue::Number("0.0".to_owned()),
        Some(&float_ty),
    ));
    assert!(printable_values_agree(
        &PrintableValue::Number("1.0".to_owned()),
        &PrintableValue::Number("1".to_owned()),
        Some(&float_ty),
    ));
    assert!(!printable_values_agree(
        &PrintableValue::Number("9007199254740993".to_owned()),
        &PrintableValue::Number("9007199254740992".to_owned()),
        Some(&int64_ty),
    ));
    assert!(printable_values_agree(
        &PrintableValue::Record {
            fields: vec![
                ("a".to_owned(), PrintableValue::Number("1".to_owned())),
                ("b".to_owned(), PrintableValue::Bool(true)),
            ],
            truncated: 0,
        },
        &PrintableValue::Record {
            fields: vec![
                ("b".to_owned(), PrintableValue::Bool(true)),
                ("a".to_owned(), PrintableValue::Number("1".to_owned())),
            ],
            truncated: 0,
        },
        None,
    ));
}

#[test]
fn renders_aligned_table_with_replay_build_time_effect_note_and_diff() {
    let plan = ComparePlan {
        expr: "Console.log \"hi\"".to_owned(),
        is_effectful: true,
        all_effects: vec!["Console".to_owned()],
        display_ty: Some(con("Int")),
        preamble: Vec::new(),
    };
    let rows = vec![
        CompareRow {
            backend: "vm".to_owned(),
            outcome: CompareOutcome::Value {
                value: PrintableValue::Number("42".to_owned()),
                formatted: "42 : Int".to_owned(),
            },
            stdout: "hi\n".to_owned(),
            elapsed_ms: 1,
            build_ms: None,
            run_ms: None,
        },
        CompareRow {
            backend: "go".to_owned(),
            outcome: CompareOutcome::Value {
                value: PrintableValue::Number("99".to_owned()),
                formatted: "99 : Int".to_owned(),
            },
            stdout: "hi\n".to_owned(),
            elapsed_ms: 285,
            build_ms: Some(280),
            run_ms: Some(5),
        },
    ];
    assert!(!rows_agree(&rows, plan.display_ty.as_ref()));
    let (table, agreed) = render_compare_table(&rows, &plan, false);
    assert!(!agreed);
    assert!(table.contains("effects run once per backend"));
    assert!(table.contains("BACKEND"));
    assert!(table.contains("5ms (build 280ms)"));
    assert!(table.contains("DIFF"));
    assert!(table.contains("difference detected across backends"));
}

#[test]
fn vm_prepare_compare_literalizes_data_let_bang_and_refuses_non_data_deps() {
    let mut vm = VmReplEngine::new();
    let interrupt = Arc::new(AtomicBool::new(false));
    assert!(matches!(
        vm.eval("let! x = 40 + 2", Arc::clone(&interrupt)),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        vm.eval("import Ref", Arc::clone(&interrupt)),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        vm.eval("let! r = Ref.make 7", Arc::clone(&interrupt)),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        vm.eval("let read_r () = Ref.get r", Arc::clone(&interrupt)),
        EngineResponse::Output { .. }
    ));

    // Depending on plain-data `let! x` succeeds and literalizes `x = 42` while
    // skipping the unused non-data `let! r` and its tainted `read_r`.
    let plan = vm
        .prepare_compare("x + 1")
        .expect("plain-data let! allowed");
    // the preamble keeps the session's `import Ref` beside the literal `x`
    assert_eq!(plan.preamble.len(), 2);

    // Direct dependency on `r` is refused naming binding, type, and phrase.
    let err = vm
        .prepare_compare("Ref.get r")
        .expect_err("non-data Ref must be refused");
    assert!(err.contains("cannot compare: r"), "got: {err}");
    assert!(err.contains("Ref Int"), "got: {err}");
    assert!(err.contains("phrase 3"), "got: {err}");
    assert!(err.contains("mutable Ref"), "got: {err}");

    // Indirect dependency through `read_r` is also caught and refused.
    let indirect = vm
        .prepare_compare("read_r ()")
        .expect_err("indirect non-data dependency must be refused");
    assert!(indirect.contains("cannot compare: r"), "got: {indirect}");
    assert!(indirect.contains("phrase 3"), "got: {indirect}");

    let _ = vm.shutdown();
}

#[test]
fn compare_pure_refuses_effectful_expression_before_running_backends() {
    let mut engine = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
    );
    let interrupt = Arc::new(AtomicBool::new(false));
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut engine,
        &[
            "import Platform".to_owned(),
            ":compare --pure --backends vm Platform.stdout_line \"x\"".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("eval phrases");
    assert!(summary.had_error, "pure refusal should mark session error");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        stderr.contains("cannot compare with `--pure`"),
        "expected pure refusal message, got: {stderr}"
    );
    assert!(
        out.is_empty(),
        "effectful expression must not run when refused by --pure"
    );
}

#[test]
fn literalizes_multi_field_and_nested_records_with_semicolon_separators() {
    let ctx = TypePrintContext::default();
    let rec = PrintableValue::Record {
        fields: vec![
            ("a".to_owned(), PrintableValue::Number("1".to_owned())),
            ("b".to_owned(), PrintableValue::Number("2".to_owned())),
        ],
        truncated: 0,
    };
    let lit = printable_to_flick_literal(&rec, None, &ctx).expect("record literal");
    assert_eq!(lit, "{ a = 1; b = 2 }");

    let nested = PrintableValue::Record {
        fields: vec![
            ("x".to_owned(), rec),
            ("y".to_owned(), PrintableValue::Number("3".to_owned())),
        ],
        truncated: 0,
    };
    let nested_decl =
        let_declaration_for_binder("r", &nested, None, &ctx).expect("nested record decl");
    assert_eq!(nested_decl, "let r = { x = { a = 1; b = 2 }; y = 3 }");
    let parsed = parse(&nested_decl, FileId::default());
    assert!(
        parsed.diagnostics.is_empty(),
        "synthesized record literal must parse cleanly, got: {:?}",
        parsed.diagnostics
    );
}

#[test]
fn let_bang_multi_field_record_survives_compare_and_restart() {
    let mut engine = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
    );
    let interrupt = Arc::new(AtomicBool::new(false));
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut engine,
        &[
            "let! r = task { { a = 1; b = 2 } }".to_owned(),
            ":compare --backends vm r.a + r.b".to_owned(),
            ":restart".to_owned(),
            "r.a + r.b".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("eval phrases");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "unexpected error.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("3 : Int"),
        "expected `3 : Int` from :compare and post-restart eval, got:\n{stdout}"
    );
}

#[test]
fn explicit_project_context_flows_into_compare_and_non_vm_sessions() {
    let outside = TempSessionDir::create("proj_outside").expect("outside dir");
    let proj_dir = TempSessionDir::create("proj_demo").expect("proj dir");
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let manifest = format!(
        "schema-version = 1\n\n[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = {{ path = {:?} }}\n",
        std_dir.display().to_string()
    );
    fs::create_dir_all(proj_dir.path().join("src/Demo")).expect("src/Demo");
    fs::write(proj_dir.path().join("flick.toml"), manifest).expect("write flick.toml");
    fs::write(
        proj_dir.path().join("src/Demo/Math.fl"),
        "module Demo.Math exposing (add)\n\nadd : Int -> Int -> Int\nlet add a b = a + b\n",
    )
    .expect("write Math.fl");

    // 1) Non-VM sessions (`js` / `go`) attached to the project root load `Demo.Math`.
    for target in ["js", "go"] {
        let mut session = Session::with_target(target);
        attach_graph(&mut session, proj_dir.path());
        assert!(
            session
                .loaded_module_names()
                .contains(&"Demo.Math".to_owned()),
            "expected {target} session to preload Demo.Math, got: {:?}",
            session.loaded_module_names()
        );
        session
            .enter("import Demo.Math exposing (add)")
            .expect("import Demo.Math");
        session.enter("add 10 20").expect("eval add 10 20");
    }

    // 2) `SwitchingReplEngine` with `--project` launched from an unrelated directory
    //    forwards `ProjectContext` into `:compare` (so even `:compare --backends vm` finds Demo.Math).
    let ctx = ProjectContext {
        start_dir: outside.path().to_path_buf(),
        explicit_project: Some(proj_dir.path().to_path_buf()),
        ..ProjectContext::default()
    };
    let mut engine = SwitchingReplEngine::new_vm_with_project(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
        ctx,
    );
    let interrupt = Arc::new(AtomicBool::new(false));
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut engine,
        &[
            "import Demo.Math exposing (add)".to_owned(),
            ":compare --backends vm add 10 20".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("eval compare in --project");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "unexpected error.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("30 : Int"),
        "expected `30 : Int` from :compare in --project, got:\n{stdout}"
    );
}
