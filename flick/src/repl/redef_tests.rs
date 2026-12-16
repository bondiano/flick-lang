use std::fs;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::PrintOptions;
use flick_test_backend::session::LiteralSession;
use reedline::Prompt;

use crate::repl::backend_session::TempSessionDir;
use crate::repl::backend_switch::SwitchingReplEngine;
use crate::repl::compare::PreambleStep;
use crate::repl::config::RedefMode;
use crate::repl::editor::FlickPrompt;
use crate::repl::engine::{EngineResponse, ReplEngine};
use crate::repl::recovery::flatten_redef_preamble;
use crate::repl::recovery_tests::open_killable_literal;
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::{LoopOptions, run_eval_phrases};

fn no_interrupt() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

fn eval_ok(engine: &mut VmReplEngine, input: &str) -> Option<String> {
    match engine.eval(input, no_interrupt()) {
        EngineResponse::Output { result, .. } => result,
        other => panic!("expected Output for `{input}`, got {other:?}"),
    }
}

#[test]
fn plain_redefinition_shadows_by_default_while_redef_updates_existing_closures() {
    let mut engine = VmReplEngine::new();
    eval_ok(&mut engine, "let greet () = \"a\"");
    eval_ok(&mut engine, "let call_greet () = greet ()");
    assert_eq!(
        eval_ok(&mut engine, "call_greet ()").as_deref(),
        Some("\"a\" : String")
    );

    // Default `shadow` mode: plain `let` shadows `greet` for future phrases only;
    // `call_greet` keeps calling the original `"a"`.
    eval_ok(&mut engine, "let greet () = \"b\"");
    assert_eq!(
        eval_ok(&mut engine, "greet ()").as_deref(),
        Some("\"b\" : String")
    );
    assert_eq!(
        eval_ok(&mut engine, "call_greet ()").as_deref(),
        Some("\"a\" : String")
    );

    // Explicit `:redef` swaps in place so existing closures observe the new body.
    let mut swap_engine = VmReplEngine::new();
    eval_ok(&mut swap_engine, "let greet () = \"a\"");
    eval_ok(&mut swap_engine, "let call_greet () = greet ()");
    assert_eq!(
        eval_ok(&mut swap_engine, "call_greet ()").as_deref(),
        Some("\"a\" : String")
    );

    let redef_out = swap_engine.redef("let greet () = \"b\"");
    match redef_out {
        EngineResponse::Output {
            result: Some(summary),
            ..
        } => {
            assert!(
                summary.contains("redefined greet")
                    && summary.contains("0 cells migrated")
                    && summary.contains("<repl:2>"),
                "unexpected :redef summary: {summary}"
            );
        }
        other => panic!("expected :redef Output, got {other:?}"),
    }
    assert_eq!(
        eval_ok(&mut swap_engine, "call_greet ()").as_deref(),
        Some("\"b\" : String")
    );
    assert_eq!(
        eval_ok(&mut swap_engine, "greet ()").as_deref(),
        Some("\"b\" : String")
    );
}

#[test]
fn redef_updates_running_bg_task_without_restarting_while_shadow_does_not() {
    // 1) Plain shadowing leaves running `:bg` task printing `"a"`.
    let mut shadow_engine = VmReplEngine::new();
    eval_ok(&mut shadow_engine, "import Platform");
    eval_ok(&mut shadow_engine, "let greet () = \"a\"");
    match shadow_engine.spawn_bg("task {\n  loop {\n    Platform.stdout_line (greet ())\n  }\n}") {
        EngineResponse::Output {
            result: Some(msg), ..
        } => assert_eq!(msg, "[1] started"),
        other => panic!("expected :bg started, got {other:?}"),
    }
    thread::sleep(Duration::from_millis(40));
    eval_ok(&mut shadow_engine, "let greet () = \"b\"");
    thread::sleep(Duration::from_millis(40));
    let shadow_stdout = match shadow_engine.kill_job(1) {
        EngineResponse::Output { stdout, .. } => stdout,
        other => panic!("expected kill_job output, got {other:?}"),
    };
    assert!(
        shadow_stdout.lines().any(|l| l == "a"),
        "expected bg task to emit 'a', got: {shadow_stdout:?}"
    );
    assert!(
        !shadow_stdout.lines().any(|l| l == "b"),
        "plain shadow must NOT change running bg task, got: {shadow_stdout:?}"
    );

    // 2) `:redef` swaps `greet` live while `:bg` keeps running without restarting.
    // How soon the running task reaches its next call of `greet` depends on the
    // machine, so a run that has not printed `b` yet is repeated with twice the
    // time; a swap that never reaches the task fails every run.
    let mut wait = Duration::from_millis(50);
    let lines = loop {
        let lines = redef_running_task(wait);
        if lines.iter().any(|line| line == "b") || wait >= Duration::from_millis(800) {
            break lines;
        }
        wait *= 2;
    };
    assert!(
        lines.iter().any(|line| line == "a") && lines.iter().any(|line| line == "b"),
        "expected bg task stdout to transition from 'a' to 'b' without restart, got {} lines (first 5: {:?}, last 5: {:?})",
        lines.len(),
        &lines[..lines.len().min(5)],
        &lines[lines.len().saturating_sub(5)..]
    );
}

/// What a `:bg` task printing `greet ()` in a loop printed, when `:redef`
/// changed `greet` from `a` to `b` while it ran and `wait` later it was
/// killed, still running.
fn redef_running_task(wait: Duration) -> Vec<String> {
    let mut live_engine = VmReplEngine::new();
    eval_ok(&mut live_engine, "import Platform");
    eval_ok(&mut live_engine, "let greet () = \"a\"");
    match live_engine.spawn_bg("task {\n  loop {\n    Platform.stdout_line (greet ())\n  }\n}") {
        EngineResponse::Output {
            result: Some(msg), ..
        } => assert_eq!(msg, "[1] started"),
        other => panic!("expected :bg started, got {other:?}"),
    }
    thread::sleep(Duration::from_millis(40));
    match live_engine.redef("let greet () = \"b\"") {
        EngineResponse::Output { .. } => {}
        other => panic!("expected live :redef to succeed, got {other:?}"),
    }
    thread::sleep(wait);
    let jobs = live_engine.list_jobs();
    assert!(
        jobs.iter()
            .any(|j| j.contains("[1]") && j.contains("running")),
        "bg task should still be running without restart: {jobs:?}"
    );
    match live_engine.kill_job(1) {
        EngineResponse::Output { stdout, .. } => stdout.lines().map(str::to_owned).collect(),
        other => panic!("expected kill_job output, got {other:?}"),
    }
}

#[test]
fn incompatible_redef_refuses_cleanly_and_lists_dependents() {
    let mut engine = VmReplEngine::new();
    eval_ok(&mut engine, "let greet () = \"a\"");
    eval_ok(&mut engine, "let call_greet () = greet ()");

    match engine.redef("let greet () = 1") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("refused `:redef` for `greet`"),
                "expected refusal header, got:\n{message}"
            );
            assert!(
                message.contains("<repl:2>"),
                "expected dependent phrase <repl:2>, got:\n{message}"
            );
            assert!(
                message.contains("shadow") || message.contains("migration"),
                "expected shadow/migration hint, got:\n{message}"
            );
        }
        other => panic!("expected incompatible :redef to be refused, got {other:?}"),
    }

    // Session and live VM definitions must be untouched.
    assert_eq!(
        eval_ok(&mut engine, "greet ()").as_deref(),
        Some("\"a\" : String")
    );
    assert_eq!(
        eval_ok(&mut engine, "call_greet ()").as_deref(),
        Some("\"a\" : String")
    );
}

#[test]
fn redef_mode_hotswap_routes_existing_bindings_and_renders_prompt_marker() {
    let mut engine = VmReplEngine::new();
    eval_ok(&mut engine, "let greet () = \"a\"");
    eval_ok(&mut engine, "let call_greet () = greet ()");

    engine.set_redef_mode(RedefMode::Hotswap);
    assert_eq!(engine.redef_mode(), RedefMode::Hotswap);

    // Plain redefinition in hotswap mode updates existing closures in place.
    match engine.eval("let greet () = \"c\"", no_interrupt()) {
        EngineResponse::Output {
            result: Some(msg), ..
        } => assert!(
            msg.contains("redefined greet"),
            "expected hotswap summary, got {msg}"
        ),
        other => panic!("expected hotswap Output, got {other:?}"),
    }
    assert_eq!(
        eval_ok(&mut engine, "call_greet ()").as_deref(),
        Some("\"c\" : String")
    );

    // Brand-new names still define normally while in hotswap mode.
    eval_ok(&mut engine, "let fresh = 99");
    assert_eq!(eval_ok(&mut engine, "fresh").as_deref(), Some("99 : Int"));

    // Switching back to shadow restores shadowing.
    engine.set_redef_mode(RedefMode::Shadow);
    eval_ok(&mut engine, "let greet () = \"d\"");
    assert_eq!(
        eval_ok(&mut engine, "greet ()").as_deref(),
        Some("\"d\" : String")
    );
    assert_eq!(
        eval_ok(&mut engine, "call_greet ()").as_deref(),
        Some("\"c\" : String")
    );

    // Prompt renders `[redef]` / `[Mod|redef]` when active.
    let mod_slot = Arc::new(Mutex::new(None));
    let redef_slot = Arc::new(AtomicBool::new(false));
    let prompt = FlickPrompt::with_slots(false, Arc::clone(&mod_slot), Arc::clone(&redef_slot));
    assert_eq!(prompt.render_prompt_left(), "flick");
    redef_slot.store(true, Ordering::Release);
    assert_eq!(prompt.render_prompt_left(), "flick[redef]");
    *mod_slot.lock().expect("lock") = Some("App.Plan".to_owned());
    assert_eq!(prompt.render_prompt_left(), "flick[App.Plan|redef]");
}

#[test]
fn typed_state_migration_succeeds_once_and_rolls_back_atomically_on_failure() {
    let mut engine = VmReplEngine::new();
    eval_ok(
        &mut engine,
        "import Int\nimport Ref\ntype alias State = { count : Int }",
    );
    eval_ok(&mut engine, "let! state = Ref.make { count = 1 }");
    assert_eq!(
        eval_ok(&mut engine, "(Ref.get state).count").as_deref(),
        Some("1 : Int")
    );
    let initial_cell = MemoryName::new("Repl.P2", "state");
    assert_eq!(engine.host.state_cell_version(&initial_cell), Some(0));

    // 1) Failing migration (runtime defect `todo`) compiles cleanly, fails during
    //    VM migration execution, and rolls back atomically with old State & cell intact.
    match engine.redef("type alias State = { count : Int; tag : String } with fun _ -> todo") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("rolled back"),
                "expected atomic rollback error, got:\n{message}"
            );
        }
        other => panic!("expected failing migration to be rejected, got {other:?}"),
    }
    assert_eq!(engine.host.state_cell_version(&initial_cell), Some(0));
    assert_eq!(
        eval_ok(&mut engine, "(Ref.get state).count").as_deref(),
        Some("1 : Int")
    );

    // 2) Succeeding migration converts the live Ref cell exactly once.
    match engine.redef(
        "type alias State = { count : Int; tag : String } with ({ count = _.count + 10; tag = \"v2\" })",
    ) {
        EngineResponse::Output {
            result: Some(summary),
            ..
        } => {
            assert!(
                summary.contains("redefined type State") && summary.contains("1 cell migrated"),
                "unexpected migration summary: {summary}"
            );
        }
        other => panic!("expected migration to succeed, got {other:?}"),
    }
    assert_eq!(engine.host.state_cell_version(&initial_cell), Some(1));
    assert_eq!(
        eval_ok(&mut engine, "(Ref.get state).count").as_deref(),
        Some("11 : Int")
    );
    assert_eq!(
        eval_ok(&mut engine, "(Ref.get state).tag").as_deref(),
        Some("\"v2\" : String")
    );

    // 3) Direct `:migrate <cell> <fn>` works on live `Ref` cells too and rolls back on fuel exhaustion.
    eval_ok(&mut engine, "let! counter = Ref.make 5");
    eval_ok(
        &mut engine,
        "diverge : Int -> String\nlet rec diverge x = diverge (x + 1)",
    );
    match engine.migrate("counter", "diverge") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("rolled back"),
                "expected atomic rollback error, got:\n{message}"
            );
        }
        other => panic!("expected failing :migrate error, got {other:?}"),
    }
    assert_eq!(
        eval_ok(&mut engine, "Ref.get counter").as_deref(),
        Some("5 : Int")
    );
    match engine.migrate("counter", "fun n -> Int.to_string (n + 1)") {
        EngineResponse::Output {
            result: Some(summary),
            ..
        } => {
            assert!(
                summary.contains("migrated counter") && summary.contains("1 cell migrated"),
                "unexpected :migrate summary: {summary}"
            );
        }
        other => panic!("expected :migrate to succeed, got {other:?}"),
    }
    assert_eq!(
        eval_ok(&mut engine, "Ref.get counter").as_deref(),
        Some("\"6\" : String")
    );
}

#[test]
fn redef_and_hotswap_survive_save_compare_restart_and_backend_switch() {
    let dir = TempSessionDir::create("redef_save").expect("tempdir");
    let redef_save_path = dir.path().join("SavedRedef.fl");
    let hotswap_save_path = dir.path().join("SavedHotswap.fl");

    let mut host = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected resolver call for `{name}`"))),
    );
    let interrupt = no_interrupt();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let summary = run_eval_phrases(
        &mut host,
        &[
            "let f x = x + 1".to_owned(),
            "let g y = f y".to_owned(),
            ":redef let f x = x + 100".to_owned(),
            "g 1".to_owned(),
            format!(":save {}", redef_save_path.display()),
            ":compare --backends vm g 1".to_owned(),
            ":restart".to_owned(),
            "g 1".to_owned(),
            ":set redef-mode hotswap".to_owned(),
            "let f x = x + 200".to_owned(),
            "g 1".to_owned(),
            format!(":save {}", hotswap_save_path.display()),
            ":compare --backends vm g 1".to_owned(),
            ":restart".to_owned(),
            "g 1".to_owned(),
        ],
        &mut out,
        &mut err,
        &LoopOptions::default(),
        &interrupt,
    )
    .expect("eval :redef + hotswap phrases");
    let stdout = String::from_utf8(out).expect("utf8 stdout");
    let stderr = String::from_utf8(err).expect("utf8 stderr");
    assert!(
        !summary.had_error,
        "unexpected error.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.matches("101 : Int").count() >= 3,
        "expected `101 : Int` from live eval, :compare, and post-:restart eval, got:\n{stdout}"
    );
    assert!(
        stdout.matches("201 : Int").count() >= 3,
        "expected `201 : Int` from hotswap live eval, :compare, and post-:restart eval, got:\n{stdout}"
    );
    assert_eq!(host.redef_mode(), RedefMode::Hotswap);

    let saved = fs::read_to_string(&redef_save_path).expect("read SavedRedef.fl");
    assert!(
        saved.contains("let f x = x + 100"),
        "expected :save to contain redefined f, got:\n{saved}"
    );
    assert!(
        !saved.contains("let f x = x + 1\n"),
        "expected :save to drop old f definition, got:\n{saved}"
    );

    let saved2 = fs::read_to_string(&hotswap_save_path).expect("read SavedHotswap.fl");
    assert!(
        saved2.contains("let f x = x + 200"),
        "expected :save to contain hotswapped f, got:\n{saved2}"
    );

    // Shadow-replay flattening (used by `:backend js`/`go` and non-VM `:compare` rows):
    // (a) in-place replacement when redefined body doesn't reference later bindings
    let flattened_simple = flatten_redef_preamble(&[
        PreambleStep::Decl("let f x = x + 1".to_owned()),
        PreambleStep::Decl("let g y = f y".to_owned()),
        PreambleStep::Redef("let f x = x + 100".to_owned()),
    ]);
    assert_eq!(
        flattened_simple,
        vec![
            PreambleStep::Decl("let f x = x + 100".to_owned()),
            PreambleStep::Decl("let g y = f y".to_owned()),
        ]
    );
    // (b) dependent re-emission when redefined body references a later binding `k`
    let flattened_dep = flatten_redef_preamble(&[
        PreambleStep::Decl("let f x = x + 1".to_owned()),
        PreambleStep::Decl("let g y = f y".to_owned()),
        PreambleStep::Decl("let k = 100".to_owned()),
        PreambleStep::Redef("let f x = x + k".to_owned()),
    ]);
    assert_eq!(
        flattened_dep,
        vec![
            PreambleStep::Decl("let f x = x + 1".to_owned()),
            PreambleStep::Decl("let g y = f y".to_owned()),
            PreambleStep::Decl("let k = 100".to_owned()),
            PreambleStep::Decl("let f x = x + k".to_owned()),
            PreambleStep::Decl("let g y = f y".to_owned()),
        ]
    );
}

#[test]
fn redef_replays_updated_body_onto_mock_non_vm_backend_on_switch() {
    let mut host = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _opts| {
            if name != "lit" {
                return Err(format!("unknown backend {name}"));
            }
            let (engine, _killed) = open_killable_literal(
                "lit",
                LiteralSession::live(),
                false,
                Duration::from_secs(1),
            )?;
            Ok(Box::new(engine))
        }),
    );

    assert!(matches!(
        host.eval("let f x = x + 1", no_interrupt()),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        host.eval("let g y = f y", no_interrupt()),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        host.redef("let f x = x + 100"),
        EngineResponse::Output { .. }
    ));
    // Verify switching onto a non-VM backend replays the flattened redef without error/warnings.
    match host.switch_backend("lit") {
        EngineResponse::Output {
            result: Some(summary),
            ..
        } => {
            assert!(
                summary.contains("switched backend to lit")
                    && summary.contains("restored 2 declarations, 0 values"),
                "unexpected switch summary: {summary}"
            );
        }
        other => panic!("expected clean backend switch after :redef, got {other:?}"),
    }
    assert!(
        host.replay_notices().is_empty(),
        "expected no restore warnings after :redef switch, got: {:?}",
        host.replay_notices()
    );
    let saved = host
        .render_saved_module("AfterSwitch")
        .expect("render_saved_module on non-VM backend");
    assert!(
        saved.contains("let f x = x + 100"),
        "expected non-VM backend to have received redefined f, got:\n{saved}"
    );
    assert!(
        !saved.contains("let f x = x + 1\n"),
        "expected non-VM backend not to keep old f, got:\n{saved}"
    );
}
