use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use flick_core::repl::{CheckedBuffer, PrintOptions, SearchLimit};

use super::SessionWorker;
use crate::repl::engine::{EngineResponse, ReplEngine, notify_execution_start};
#[cfg(feature = "vm")]
use crate::repl::vm_engine::VmReplEngine;

#[derive(Default)]
struct MockEngine {
    bindings: BTreeMap<String, String>,
}

impl ReplEngine for MockEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Some(rest) = input.strip_prefix("let ")
            && let Some((name, val)) = rest.split_once('=')
        {
            self.bindings
                .insert(name.trim().to_owned(), val.trim().to_owned());
            return EngineResponse::Output {
                stdout: String::new(),
                result: None,
            };
        }
        assert!(input != "panic_now", "boom in printer");
        if input == "spin_forever" {
            while !interrupt.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(5));
            }
            return EngineResponse::Interrupted {
                stdout: "finalizer ran\n".to_owned(),
            };
        }
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(input.to_owned()),
        }
    }

    fn handle(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn provide(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn spawn_bg(&mut self, _expr: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn list_jobs(&self) -> Vec<String> {
        Vec::new()
    }

    fn kill_job(&mut self, _id: u64) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        if self.bindings.contains_key(expr.trim()) {
            EngineResponse::Output {
                stdout: String::new(),
                result: Some("Int".to_owned()),
            }
        } else {
            EngineResponse::Error {
                stdout: String::new(),
                message: format!("unknown `{expr}`"),
            }
        }
    }

    fn kind_of(&mut self, _ty: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("Type".to_owned()),
        }
    }

    fn info_of(&mut self, _name: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn browse(&mut self, _module: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn list_scope(&mut self, _query: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn doc_of(&mut self, _name: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn search(&mut self, _query: &str, _limit: SearchLimit) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn check_buffer(&mut self, _path: &Path, text: &str) -> Result<CheckedBuffer, String> {
        assert!(text != "panic_now", "boom in checker");
        Err(format!("cannot check {text}"))
    }

    fn shutdown(&mut self) -> Result<(), String> {
        Ok(())
    }
}

#[test]
fn panic_restarts_worker_and_restores_declarations() {
    let mut worker = SessionWorker::new(MockEngine::default, PrintOptions::plain(), 65_536);
    let flag = Arc::new(AtomicBool::new(false));

    let decl = worker.eval("let answer = 42", Arc::clone(&flag));
    assert!(matches!(decl, EngineResponse::Output { result: None, .. }));

    let crashed = worker.eval("panic_now", Arc::clone(&flag));
    match crashed {
        EngineResponse::Error { message, .. } => {
            assert!(message.contains("panic_now"), "missing phrase: {message}");
            assert!(
                message.contains("boom in printer"),
                "missing panic msg: {message}"
            );
            assert!(
                message.contains("RUST_BACKTRACE=1"),
                "missing backtrace hint: {message}"
            );
        }
        other => panic!("expected Error after panic, got {other:?}"),
    }

    let ty = worker.type_of("answer");
    assert_eq!(
        ty,
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("Int".to_owned()),
        }
    );
    worker.shutdown().expect("clean shutdown");
}

#[test]
fn timeout_interrupts_worker_and_preserves_finalizer_stdout() {
    let mut worker = SessionWorker::new(MockEngine::default, PrintOptions::plain(), 65_536);
    worker.set_timeout(Some(Duration::from_millis(50)));
    let flag = Arc::new(AtomicBool::new(false));

    let resp = worker.eval("spin_forever", Arc::clone(&flag));
    match resp {
        EngineResponse::Error { stdout, message } => {
            assert_eq!(stdout, "finalizer ran\n");
            assert!(message.contains("timed out"), "got: {message}");
        }
        other => panic!("expected timeout Error, got {other:?}"),
    }

    let after = worker.eval("ok", Arc::new(AtomicBool::new(false)));
    assert_eq!(
        after,
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("ok".to_owned()),
        }
    );
    worker.shutdown().expect("clean shutdown");
}

#[test]
fn engines_without_a_debugger_refuse_its_commands() {
    use crate::repl::debug_command::{BreakTarget, DebugCommand, NEEDS_VM};
    let mut engine = MockEngine::default();
    let command = DebugCommand::Break(BreakTarget::Function("fact".to_owned()));
    let response = engine.debugger(command, Arc::new(AtomicBool::new(false)));
    assert!(
        matches!(response, EngineResponse::Error { ref message, .. } if message == NEEDS_VM),
        "{response:?}"
    );
}

#[derive(Default)]
struct DeferredCompileEngine;

impl ReplEngine for DeferredCompileEngine {
    fn defers_timeout_until_execution(&self) -> bool {
        true
    }

    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        // Simulate slow cold compilation that exceeds the configured execution timeout.
        thread::sleep(Duration::from_millis(120));
        if input == "compile_error" {
            return EngineResponse::Error {
                stdout: String::new(),
                message: "simulated compile error".to_owned(),
            };
        }
        notify_execution_start();
        if input == "spin_forever" {
            while !interrupt.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(5));
            }
            return EngineResponse::Interrupted {
                stdout: String::new(),
            };
        }
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn handle(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn provide(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn spawn_bg(&mut self, _expr: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn list_jobs(&self) -> Vec<String> {
        Vec::new()
    }

    fn kill_job(&mut self, _id: u64) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn type_of(&mut self, _expr: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn kind_of(&mut self, _ty: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn info_of(&mut self, _name: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn browse(&mut self, _module: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn list_scope(&mut self, _query: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn doc_of(&mut self, _name: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn search(&mut self, _query: &str, _limit: SearchLimit) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    }

    fn shutdown(&mut self) -> Result<(), String> {
        Ok(())
    }
}

#[test]
fn timeout_excludes_compilation_and_still_interrupts_execution() {
    let mut worker = SessionWorker::new(
        DeferredCompileEngine::default,
        PrintOptions::plain(),
        65_536,
    );
    worker.set_timeout(Some(Duration::from_millis(50)));

    // Slow compilation (120ms) exceeds the 50ms timeout, yet succeeds because
    // the deadline starts only when runtime execution begins.
    let decl = worker.eval(
        "let rec spin n = spin (n + 1)",
        Arc::new(AtomicBool::new(false)),
    );
    assert_eq!(
        decl,
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );

    // Slow compile errors never falsely report a timeout either.
    let compile_err = worker.eval("compile_error", Arc::new(AtomicBool::new(false)));
    assert_eq!(
        compile_err,
        EngineResponse::Error {
            stdout: String::new(),
            message: "simulated compile error".to_owned(),
        }
    );

    // An actual infinite loop after execution starts is interrupted on schedule.
    let timed_out = worker.eval("spin_forever", Arc::new(AtomicBool::new(false)));
    match timed_out {
        EngineResponse::Error { message, .. } => {
            assert!(message.contains("timed out after 50ms"), "got: {message}");
        }
        other => panic!("expected timeout error, got {other:?}"),
    }

    worker.shutdown().expect("clean shutdown");
}

#[cfg(feature = "vm")]
#[test]
fn vm_timeout_allows_pure_declaration_and_interrupts_infinite_loop() {
    let mut worker = SessionWorker::new(
        || VmReplEngine::with_print_options(PrintOptions::plain()),
        PrintOptions::plain(),
        65_536,
    );
    worker.set_timeout(Some(Duration::from_millis(100)));

    let decl = worker.eval(
        "spin : Int -> Int\nlet rec spin n = spin (n + 1)",
        Arc::new(AtomicBool::new(false)),
    );
    assert_eq!(
        decl,
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );

    let timed_out = worker.eval("spin 0", Arc::new(AtomicBool::new(false)));
    match timed_out {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("timed out after 100ms"),
                "expected 100ms timeout error, got: {message}"
            );
        }
        other => panic!("expected timeout error for `spin 0`, got {other:?}"),
    }

    let after = worker.eval("1 + 2", Arc::new(AtomicBool::new(false)));
    assert_eq!(
        after,
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("3 : Int".to_owned()),
        }
    );
    worker.shutdown().expect("clean shutdown");
}

#[test]
fn failed_buffer_checks_reach_the_caller_and_keep_the_session() {
    let mut worker = SessionWorker::new(MockEngine::default, PrintOptions::plain(), 65_536);
    let decl = worker.eval("let answer = 42", Arc::new(AtomicBool::new(false)));
    assert!(matches!(decl, EngineResponse::Output { result: None, .. }));
    let path = Path::new("/project/src/Main.fl");

    assert_eq!(
        worker.check_buffer(path, "draft"),
        Err("cannot check draft".to_owned())
    );
    // a panicking check is an error answer; as after any guarded query, the
    // request after it restarts the worker with the declarations replayed
    assert_eq!(
        worker.check_buffer(path, "panic_now"),
        Err("the REPL session worker did not answer".to_owned())
    );
    let _restart = worker.type_of("answer");
    assert_eq!(
        worker.type_of("answer"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("Int".to_owned()),
        }
    );
    worker.shutdown().expect("clean shutdown");
}
