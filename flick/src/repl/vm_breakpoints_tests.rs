use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::repl::PrintOptions;

use crate::repl::backend_switch::SwitchingReplEngine;
use crate::repl::debug_command::{BreakTarget, DebugCommand, Resume, parse};
use crate::repl::engine::{EngineResponse, ReplEngine};
use crate::repl::tui::DebugAction;
use crate::repl::vm_engine::VmReplEngine;

fn no_interrupt() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

/// The result line of a phrase or command that succeeds.
fn ok(engine: &mut VmReplEngine, input: &str) -> String {
    let response = match input.strip_prefix(':') {
        Some(_) => {
            let (cmd, rest) = input.split_once(' ').unwrap_or((input, ""));
            let command = parse(cmd, rest)
                .expect("a debugger command")
                .expect("valid");
            engine.debugger(command, no_interrupt())
        }
        None => engine.eval(input, no_interrupt()),
    };
    match response {
        EngineResponse::Output { result, .. } => result.unwrap_or_default(),
        other => panic!("`{input}` failed: {other:?}"),
    }
}

const FACT: &str = "let rec fact n = if n <= 1 then 1 else n * fact (n - 1)";

#[test]
fn a_function_breakpoint_stops_each_call_with_typed_values() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, FACT);
    assert_eq!(
        ok(&mut engine, ":break fact"),
        "breakpoint 1 at Repl.P1.fact"
    );
    let stop = ok(&mut engine, "fact 3");
    assert!(
        stop.starts_with("stopped at breakpoint 1 in Repl.P1.fact"),
        "{stop}"
    );
    assert!(stop.ends_with("\n  n = 3 : Int"), "{stop}");
    assert_eq!(engine.debug_location().as_deref(), Some("Repl.P1.fact:1"));
    let stop = ok(&mut engine, ":continue");
    assert!(stop.ends_with("\n  n = 2 : Int"), "{stop}");
    assert_eq!(
        ok(&mut engine, "n * 10"),
        "20 : Int",
        "a phrase sees the frame"
    );
    let stack = ok(&mut engine, ":stack");
    assert_eq!(stack.lines().count(), 2, "{stack}");
    assert_eq!(
        ok(&mut engine, ":frame 1").lines().nth(1),
        Some("  n = 3 : Int")
    );
    assert_eq!(
        ok(&mut engine, "n"),
        "3 : Int",
        "a phrase sees the selected frame"
    );
    assert_eq!(ok(&mut engine, ":breaks"), "1  at Repl.P1.fact");
    // The paused phrase holds the session: its own value is not ready, and
    // what would change the session waits.
    let own = engine.eval("it", no_interrupt());
    assert!(
        matches!(&own, EngineResponse::Error { message, .. } if message.contains("is still being computed")),
        "{own:?}"
    );
    let handle = engine.handle("fun thunk -> thunk ()", no_interrupt());
    assert!(
        matches!(&handle, EngineResponse::Error { message, .. } if message.starts_with("a phrase is paused")),
        "{handle:?}"
    );
    ok(&mut engine, ":delete 1");
    assert_eq!(ok(&mut engine, ":continue"), "6 : Int");
    assert_eq!(engine.debug_location(), None);
    assert_eq!(
        ok(&mut engine, "fact 4"),
        "24 : Int",
        "no breakpoint, no debugger"
    );
    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn next_steps_over_a_call_step_enters_it_and_finish_prints_the_result() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, FACT);
    ok(&mut engine, "let twice n = fact n + fact n");
    ok(&mut engine, ":break twice");
    ok(&mut engine, "twice 3");
    let next = ok(&mut engine, ":next");
    assert!(next.starts_with("stopped in Repl.P2.twice"), "{next}");
    let step = ok(&mut engine, ":step");
    assert!(step.starts_with("stopped in Repl.P1.fact"), "{step}");
    assert!(step.ends_with("n = 3 : Int"), "{step}");
    let finish = ok(&mut engine, ":finish");
    assert!(finish.starts_with("stopped in Repl.P2.twice"), "{finish}");
    assert!(finish.contains("\nreturned 6 : Int\n"), "{finish}");
    assert_eq!(ok(&mut engine, ":finish"), "12 : Int");
    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn break_error_stops_inside_a_handler_and_the_stack_lists_it() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "effect Ask =\n  ask : Unit ->{} Int");
    ok(&mut engine, "type error Oops = Oops Int");
    ok(
        &mut engine,
        "let check () = if Ask.ask () > 0 then Fail.fail (Oops 1) else 0",
    );
    ok(
        &mut engine,
        "let run_check () = try check () with | Ask.ask () -> 42",
    );
    assert_eq!(
        ok(&mut engine, ":break error"),
        "breakpoint 1 on a raised error or defect"
    );
    let stop = ok(&mut engine, "run_check ()");
    assert!(stop.starts_with("stopped on a raised error"), "{stop}");
    assert!(stop.contains("under handlers of Repl.P1.Ask.ask"), "{stop}");
    assert!(
        engine.debug_location().is_some(),
        "the prompt shows the stop"
    );
    let stack = ok(&mut engine, ":stack --handlers");
    assert!(
        stack.contains("Repl.P4.run_check") && stack.contains("handles Repl.P1.Ask.ask"),
        "{stack}"
    );
    assert!(matches!(
        engine.debugger(DebugCommand::Resume(Resume::Continue), no_interrupt()),
        EngineResponse::TypedError { .. }
    ));
    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn abort_inside_a_scope_runs_its_finalizers_exactly_once() {
    let mut engine = VmReplEngine::new();
    // `Ref` is a module of `std` that its prelude does not bring
    ok(&mut engine, "import Ref");
    ok(&mut engine, "let! log = Ref.make []");
    ok(&mut engine, FACT);
    ok(
        &mut engine,
        "guarded : Ref (List String) ->{State} Int\nlet guarded l = scope {\n  Scope.add_finalizer (task { Ref.set l (Ref.get l ++ [\"finalized\"]) })\n  fact 3\n}",
    );
    ok(&mut engine, ":break fact");
    assert!(ok(&mut engine, "guarded log").contains("n = 3 : Int"));
    let before = ok(&mut engine, "Ref.get log");
    assert!(
        before.starts_with("[] : List"),
        "not finalized yet: {before}"
    );
    // Stepping is on, yet the finalizers run through without a stop.
    assert!(ok(&mut engine, ":step").starts_with("stopped in Repl.P3.fact"));
    assert!(matches!(
        engine.debugger(DebugCommand::Abort, no_interrupt()),
        EngineResponse::Interrupted { .. }
    ));
    assert_eq!(engine.debug_location(), None);
    let after = ok(&mut engine, "Ref.get log");
    assert!(after.starts_with("[\"finalized\"] : List"), "once: {after}");
    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn a_line_breakpoint_and_an_operation_breakpoint_stop() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "import Host");
    ok(&mut engine, FACT);
    ok(&mut engine, ":break op Console.stdout_line");
    let stop = ok(&mut engine, "Host.Console.stdout_line (show (fact 2))");
    assert!(stop.starts_with("stopped at breakpoint 1"), "{stop}");
    assert!(matches!(
        engine.debugger(DebugCommand::Resume(Resume::Continue), no_interrupt()),
        EngineResponse::Output { ref stdout, .. } if stdout == "2\n"
    ));
    let missing = engine.debugger(
        DebugCommand::Break(BreakTarget::Line {
            file: "Missing.fl".to_owned(),
            line: 3,
        }),
        no_interrupt(),
    );
    assert!(matches!(missing, EngineResponse::Error { .. }));
    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn breakpoints_survive_a_reload_or_are_reported_dropped() {
    use std::{env, fs, process};

    use flick_core::repl::PrintOptions;

    use crate::repl::engine::{ReloadMode, ReloadOutcome};
    use crate::repl::vm_project::ProjectContext;

    let dir = env::temp_dir().join(format!("flick-repl-breaks-{}", process::id()));
    fs::create_dir_all(&dir).expect("a temp dir");
    let file = dir.join("Calc.fl");
    let source = "module Calc exposing (sum_to)\n\nsum_to : Int -> Int\nlet rec sum_to n =\n  if n <= 0 then 0\n  else n + sum_to (n - 1)\n";
    fs::write(&file, source).expect("write Calc.fl");
    let project = ProjectContext {
        start_dir: dir.clone(),
        ..ProjectContext::default()
    };
    let mut engine = VmReplEngine::with_project(PrintOptions::plain(), project);
    let loaded = engine.load_file(&file.to_string_lossy());
    assert!(
        matches!(loaded, EngineResponse::Output { .. }),
        "{loaded:?}"
    );
    assert_eq!(
        ok(&mut engine, ":break Calc.fl:5"),
        "breakpoint 1 at Calc.fl:5"
    );
    assert_eq!(
        ok(&mut engine, ":break Calc.sum_to"),
        "breakpoint 2 at Calc.sum_to"
    );
    let stop = ok(&mut engine, "Calc.sum_to 2");
    assert!(stop.starts_with("stopped at breakpoint 2"), "{stop}");
    let stop = ok(&mut engine, ":continue");
    assert!(
        stop.starts_with("stopped at breakpoint 1 in Calc.sum_to (") && stop.contains("Calc.fl:5)"),
        "{stop}"
    );
    assert!(matches!(
        engine.debugger(DebugCommand::Abort, no_interrupt()),
        EngineResponse::Interrupted { .. }
    ));

    // The same lines in a changed body: both stay.
    let changed = source.replace("else n + sum_to (n - 1)", "else sum_to (n - 1) + n");
    fs::write(&file, changed).expect("rewrite");
    let outcome = engine.reload(ReloadMode::HotSwap);
    assert!(
        matches!(outcome, ReloadOutcome::HotSwapped { .. }),
        "{outcome:?}"
    );
    assert_eq!(
        ok(&mut engine, ":breaks"),
        "1  at Calc.fl:5\n2  at Calc.sum_to"
    );

    // Neither the line nor the function exists any more.
    fs::write(
        &file,
        "module Calc exposing (one)\n\none : Int\nlet one = 1\n",
    )
    .expect("rewrite");
    let outcome = match engine.reload(ReloadMode::HotSwap) {
        ReloadOutcome::NeedsConfirmation { .. } => engine.reload(ReloadMode::ForceFull),
        other => other,
    };
    let ReloadOutcome::FullReloaded { notices, .. } = outcome else {
        panic!("a full reload: {outcome:?}");
    };
    assert!(
        notices
            .iter()
            .any(|n| n.starts_with("dropped breakpoint 1 at Calc.fl:5")),
        "{notices:?}"
    );
    assert!(
        notices
            .iter()
            .any(|n| n.starts_with("dropped breakpoint 2 at Calc.sum_to")),
        "{notices:?}"
    );
    assert_eq!(ok(&mut engine, ":breaks"), "no breakpoints");
    engine.shutdown().expect("no leaked VM roots");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn breakpoint_pauses_inside_let_declaration_and_commits_or_rolls_back() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "let f x = x + 10");
    assert!(ok(&mut engine, ":break f").starts_with("breakpoint 1 at "));

    let stop = ok(&mut engine, "let y = f 5");
    assert!(
        stop.contains("stopped at breakpoint 1") && stop.contains(".f"),
        "expected breakpoint stop inside let declaration: {stop}"
    );
    assert!(engine.debug_location().is_some());
    assert_eq!(ok(&mut engine, "x"), "5 : Int");

    let resumed = engine.debugger(DebugCommand::Resume(Resume::Continue), no_interrupt());
    assert!(
        matches!(
            resumed,
            EngineResponse::Output {
                ref stdout,
                result: None
            } if stdout.is_empty()
        ),
        "expected declaration completion on :continue, got {resumed:?}"
    );
    assert!(engine.debug_location().is_none());
    assert_eq!(ok(&mut engine, "y"), "15 : Int");

    // Aborting a paused `let` declaration must roll back its binding cleanly.
    let stop2 = ok(&mut engine, "let y2 = f 6");
    assert!(stop2.contains("stopped at breakpoint 1"), "{stop2}");
    let aborted = engine.debugger(DebugCommand::Abort, no_interrupt());
    assert!(matches!(aborted, EngineResponse::Interrupted { .. }));
    assert!(engine.debug_location().is_none());
    assert!(
        matches!(
            engine.eval("y2", no_interrupt()),
            EngineResponse::Error { .. }
        ),
        "aborted let binding `y2` must not remain in scope"
    );

    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn breakpoint_pauses_inside_let_bang_and_commits_or_rolls_back() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "let f x = x + 10");
    assert!(ok(&mut engine, ":break f").starts_with("breakpoint 1 at "));

    let stop = ok(&mut engine, "let! z = task { f 5 }");
    assert!(
        stop.contains("stopped at breakpoint 1") && stop.contains(".f"),
        "expected breakpoint stop inside let! task: {stop}"
    );
    assert!(engine.debug_location().is_some());
    assert_eq!(ok(&mut engine, "x"), "5 : Int");

    let resumed = engine.debugger(DebugCommand::Resume(Resume::Continue), no_interrupt());
    assert!(
        matches!(
            resumed,
            EngineResponse::Output {
                ref stdout,
                result: None
            } if stdout.is_empty()
        ),
        "expected let! completion on :continue, got {resumed:?}"
    );
    assert!(engine.debug_location().is_none());
    assert_eq!(ok(&mut engine, "z"), "15 : Int");

    // Aborting a paused `let!` binding must roll back its binding cleanly.
    let stop2 = ok(&mut engine, "let! z2 = task { f 6 }");
    assert!(stop2.contains("stopped at breakpoint 1"), "{stop2}");
    let aborted = engine.debugger(DebugCommand::Abort, no_interrupt());
    assert!(matches!(aborted, EngineResponse::Interrupted { .. }));
    assert!(engine.debug_location().is_none());
    assert!(
        matches!(
            engine.eval("z2", no_interrupt()),
            EngineResponse::Error { .. }
        ),
        "aborted let! binding `z2` must not remain in scope"
    );

    engine.shutdown().expect("no leaked VM roots");
}

#[test]
fn paused_session_refuses_debug_save_compare_restart_and_backend() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "let f x = x + 10");
    assert!(ok(&mut engine, ":break f").starts_with("breakpoint 1 at "));
    let _ = ok(&mut engine, "f 5");
    assert!(engine.debug_location().is_some());

    let debug_err = engine
        .debug_action(DebugAction::Start("1 + 1".to_owned()))
        .expect_err(":debug <expr> must be refused while paused");
    assert!(debug_err.starts_with("a phrase is paused"), "{debug_err}");

    let save_err = engine
        .render_saved_module("Saved")
        .expect_err(":save must be refused while paused");
    assert!(save_err.starts_with("a phrase is paused"), "{save_err}");

    let cmp_err = engine
        .prepare_compare("1 + 1")
        .expect_err(":compare prepare must be refused while paused");
    assert!(cmp_err.starts_with("a phrase is paused"), "{cmp_err}");

    let _ = engine.debugger(DebugCommand::Abort, no_interrupt());
    engine.shutdown().expect("no leaked VM roots");

    let mut switching = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|_, _| Err("no external backend".to_owned())),
    );
    let _ = switching.eval("let f x = x + 10", no_interrupt());
    let _ = switching.debugger(
        DebugCommand::Break(BreakTarget::Function("f".to_owned())),
        no_interrupt(),
    );
    let _ = switching.eval("f 5", no_interrupt());
    assert!(switching.debug_location().is_some());

    let restart = switching.restart();
    assert!(
        matches!(&restart, EngineResponse::Error { message, .. } if message.starts_with("a phrase is paused")),
        ":restart must be refused while paused: {restart:?}"
    );
    assert!(
        switching.debug_location().is_some(),
        ":restart refusal must keep the paused phrase intact"
    );

    let backend = switching.switch_backend("vm");
    assert!(
        matches!(&backend, EngineResponse::Error { message, .. } if message.starts_with("a phrase is paused")),
        ":backend must be refused while paused: {backend:?}"
    );
    assert!(
        switching.debug_location().is_some(),
        ":backend refusal must keep the paused phrase intact"
    );

    let compare = switching.compare("1 + 1", no_interrupt());
    assert!(
        matches!(&compare, EngineResponse::Error { message, .. } if message.starts_with("a phrase is paused")),
        ":compare must be refused while paused: {compare:?}"
    );

    let _ = switching.debugger(DebugCommand::Abort, no_interrupt());
    switching.shutdown().expect("no leaked VM roots");
}

#[test]
fn paused_frame_eval_rejects_declarations_and_hides_synthetic_wrapper() {
    let mut engine = VmReplEngine::new();
    ok(&mut engine, "let f x = x + 10");
    assert!(ok(&mut engine, ":break f").starts_with("breakpoint 1 at "));
    let _ = ok(&mut engine, "f 5");

    let decl_resp = engine.eval("let z_in_frame = 99", no_interrupt());
    let EngineResponse::Error { message, .. } = decl_resp else {
        panic!("expected declaration error while paused, got {decl_resp:?}");
    };
    assert!(
        message.contains("cannot evaluate declarations while paused at a breakpoint"),
        "{message}"
    );
    assert!(
        !message.contains("fun (") && !message.contains("-> ("),
        "synthetic wrapper must not leak: {message}"
    );
    assert!(
        !message.contains("FLICK-R013") && !message.contains("never used"),
        "synthetic unused frame-binder warning must not leak: {message}"
    );

    let lb_resp = engine.eval("let! z_in_frame = task { 99 }", no_interrupt());
    let EngineResponse::Error {
        message: lb_msg, ..
    } = lb_resp
    else {
        panic!("expected let! error while paused, got {lb_resp:?}");
    };
    assert!(
        lb_msg.contains("cannot evaluate declarations while paused at a breakpoint"),
        "{lb_msg}"
    );
    assert!(
        !lb_msg.contains("fun (") && !lb_msg.contains("FLICK-R013"),
        "{lb_msg}"
    );

    let expr_err = engine.eval(r#"1 + "a""#, no_interrupt());
    let EngineResponse::Error {
        message: expr_msg, ..
    } = expr_err
    else {
        panic!("expected type error while paused, got {expr_err:?}");
    };
    assert!(
        !expr_msg.contains("fun (") && !expr_msg.contains("-> ("),
        "synthetic wrapper must not leak in expression diagnostics: {expr_msg}"
    );
    assert!(
        !expr_msg.contains("FLICK-R013") && !expr_msg.contains("never used"),
        "unused synthetic frame parameter warning must be suppressed: {expr_msg}"
    );

    assert_eq!(ok(&mut engine, "x + 1"), "6 : Int");
    assert_eq!(ok(&mut engine, ":continue"), "15 : Int");
    engine.shutdown().expect("no leaked VM roots");
}
