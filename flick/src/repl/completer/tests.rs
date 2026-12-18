//! Unit tests for `FlickCompleter`, `IdeMenu` formatting, `:load` file path
//! completion, and non-blocking stale-result behavior.

use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{env, process, thread};

use flick_core::repl::{PrintOptions, ReplCompletion, Session};
use reedline::{
    Completer, CompletionResult, CompletionStatus, KeyCode, KeyModifiers, Menu, ReedlineEvent,
    Span, default_emacs_keybindings, default_vi_insert_keybindings,
};

use super::{
    COMPLETION_MENU_NAME, FlickCompleter, build_completion_menu, format_suggestion, kind_badge,
};
use crate::repl::editor::configure_completion_bindings;
use crate::repl::engine::{CompletionHandle, EngineResponse, ReplEngine};
use crate::repl::output::DEFAULT_MAX_VALUE_BYTES;
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::worker::SessionWorker;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_project_dir(label: &str) -> PathBuf {
    let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-repl-comp-{label}-{}-{id}", process::id()));
    fs::create_dir_all(&dir).expect("create temp project dir");
    dir
}

fn spawn_vm_worker() -> SessionWorker<VmReplEngine, fn() -> VmReplEngine> {
    SessionWorker::new(
        VmReplEngine::new,
        PrintOptions::plain(),
        DEFAULT_MAX_VALUE_BYTES,
    )
}

fn eval_ok(engine: &mut impl ReplEngine, input: &str, epoch: &AtomicU64) {
    let interrupt = Arc::new(AtomicBool::new(false));
    let resp = engine.eval(input, interrupt);
    assert!(
        matches!(resp, EngineResponse::Output { .. }),
        "expected `{input}` to succeed, got {resp:?}"
    );
    epoch.fetch_add(1, Ordering::Release);
}

fn complete_fresh(completer: &mut FlickCompleter, line: &str, pos: usize) -> CompletionResult {
    let first = completer.complete(line, pos);
    if !first.is_provisional() {
        return first;
    }
    let deadline = Instant::now() + Duration::from_secs(15);
    while Instant::now() < deadline {
        if completer.poll_completion() == CompletionStatus::Ready {
            return completer.complete(line, pos);
        }
        thread::sleep(Duration::from_millis(10));
    }
    completer.complete(line, pos)
}

#[test]
fn live_session_completes_earlier_phrases_list_records_and_constructors() {
    let mut worker = spawn_vm_worker();
    let epoch = Arc::new(AtomicU64::new(0));

    eval_ok(&mut worker, "let counter = 1", &epoch);
    eval_ok(
        &mut worker,
        "let user = { name = \"ada\"; age = 36 }",
        &epoch,
    );

    let mut completer = FlickCompleter::with_wait_budget(
        worker.completion_handle(),
        None,
        Arc::clone(&epoch),
        Duration::from_secs(2),
    );

    // AC 1: `cou<Tab>` completes `counter` and shows `Int`.
    let res = completer.complete("cou", 3);
    assert!(!res.is_provisional(), "expected fresh result: {res:?}");
    let counter = res
        .suggestions()
        .iter()
        .find(|s| s.value == "counter")
        .expect("counter suggestion");
    assert_eq!(counter.span, Span::new(0, 3));
    assert!(
        counter.display_value().contains("[val]")
            && counter.display_value().contains("counter")
            && counter.display_value().contains("Int"),
        "unexpected display_override: {:?}",
        counter.display_override
    );

    // AC 2a: `List.<Tab>` lists std `List` functions with signatures; `List.ma` narrows.
    let list_res = completer.complete("List.", 5);
    let list_map = list_res
        .suggestions()
        .iter()
        .find(|s| s.value == "map")
        .expect("List.map suggestion");
    assert_eq!(list_map.span, Span::new(5, 5));
    assert!(
        list_map.display_value().contains("List"),
        "expected List signature: {:?}",
        list_map.display_override
    );
    let list_ma = completer.complete("List.ma", 7);
    let narrowed_map = list_ma
        .suggestions()
        .iter()
        .find(|s| s.value == "map")
        .expect("narrowed map");
    assert_eq!(narrowed_map.span, Span::new(5, 7));

    // AC 2b: `user.<Tab>` lists record fields; `user.na<Tab>` narrows to `name`.
    let rec_res = completer.complete("user.", 5);
    assert!(rec_res.suggestions().iter().any(|s| {
        s.value == "name"
            && s.display_value().contains("[fld]")
            && s.display_value().contains("String")
    }));
    assert!(rec_res.suggestions().iter().any(|s| {
        s.value == "age" && s.display_value().contains("[fld]") && s.display_value().contains("Int")
    }));
    let rec_na = completer.complete("user.na", 7);
    assert_eq!(rec_na.suggestions().len(), 1);
    assert_eq!(rec_na.suggestions()[0].value, "name");
    assert_eq!(rec_na.suggestions()[0].span, Span::new(5, 7));

    // AC 4: `Some<Tab>` shows constructors with their result types.
    let some_res = completer.complete("Some", 4);
    let some = some_res
        .suggestions()
        .iter()
        .find(|s| s.value == "Some")
        .expect("Some constructor");
    assert!(some.display_value().contains("[con]"));
    assert!(some.display_value().contains("Option"));

    // Shadowing + epoch bump invalidates the cache and shows the newest type.
    eval_ok(&mut worker, "let counter = \"shadowed\"", &epoch);
    let shadowed = completer.complete("cou", 3);
    let counter_after: Vec<_> = shadowed
        .suggestions()
        .iter()
        .filter(|s| s.value == "counter")
        .collect();
    assert_eq!(counter_after.len(), 1);
    assert!(counter_after[0].display_value().contains("String"));

    let _ = worker.shutdown();
}

#[test]
fn live_session_completes_commands_browse_and_load_paths() {
    let mut worker = spawn_vm_worker();
    let epoch = Arc::new(AtomicU64::new(0));
    let project = temp_project_dir("live");
    fs::create_dir_all(project.join("src/nested")).expect("create src");
    fs::write(project.join("src/Main.fl"), "module Main exposing (..)\n").expect("write Main.fl");
    fs::write(project.join("src/Utils.fl"), "module Utils exposing (..)\n")
        .expect("write Utils.fl");
    fs::write(project.join("src/README.md"), "not flick\n").expect("write readme");

    let mut completer = FlickCompleter::with_wait_budget(
        worker.completion_handle(),
        Some(project.clone()),
        Arc::clone(&epoch),
        Duration::from_secs(2),
    );

    // AC 3a: `:<Tab>` lists every REPL command.
    let cmds = complete_fresh(&mut completer, ":", 1);
    for cmd in [
        ":t", ":k", ":i", ":browse", ":doc", ":load", ":set", ":backend", ":quit",
    ] {
        assert!(
            cmds.suggestions()
                .iter()
                .any(|s| s.value == cmd && s.display_value().contains("[cmd]")),
            "missing {cmd} in {:?}",
            cmds.suggestions()
        );
    }

    // AC 3b: `:browse Li<Tab>` completes module names.
    let browse = complete_fresh(&mut completer, ":browse Li", 10);
    let list_mod = browse
        .suggestions()
        .iter()
        .find(|s| s.value == "List")
        .expect(":browse List");
    assert_eq!(list_mod.span, Span::new(8, 10));
    assert!(list_mod.display_value().contains("[mod]"));

    // AC 3c: `:load src/<Tab>` lists `.fl` files and subdirectories, excluding non-`.fl` files.
    let load_src = complete_fresh(&mut completer, ":load src/", 10);
    let values: Vec<&str> = load_src
        .suggestions()
        .iter()
        .map(|s| s.value.as_str())
        .collect();
    assert_eq!(values, ["nested/", "Main.fl", "Utils.fl"]);
    assert_eq!(load_src.suggestions()[1].span, Span::new(10, 10));

    let load_main = complete_fresh(&mut completer, ":load src/Ma", 12);
    assert_eq!(load_main.suggestions().len(), 1);
    assert_eq!(load_main.suggestions()[0].value, "Main.fl");
    assert_eq!(load_main.suggestions()[0].span, Span::new(10, 12));

    let _ = worker.shutdown();
    let _ = fs::remove_dir_all(&project);
}

#[test]
fn slow_completion_returns_stale_or_pending_without_blocking_and_refreshes_on_poll() {
    let epoch = Arc::new(AtomicU64::new(0));
    let slow_handle: CompletionHandle = Arc::new(|input, _, _| {
        if input == "slow" {
            thread::sleep(Duration::from_millis(80));
        }
        vec![ReplCompletion {
            label: format!("{input}_done"),
            kind: "value",
            detail: Some("Int".to_owned()),
            documentation: Some("Computed asynchronously.".to_owned()),
        }]
    });

    let mut completer = FlickCompleter::with_wait_budget(
        Some(slow_handle),
        None,
        Arc::clone(&epoch),
        Duration::from_millis(10),
    );

    // Seed cache with a fast completion.
    let fast = complete_fresh(&mut completer, "fast", 4);
    assert!(matches!(fast, CompletionResult::Fresh { .. }));

    // Trigger slow completion: must return within bounded wait budget as Stale (never blocking 80ms).
    let start = Instant::now();
    let first = completer.complete("slow", 4);
    let elapsed = start.elapsed();
    assert!(
        matches!(first, CompletionResult::Stale { .. }),
        "expected Stale fallback while slow completion runs, got {first:?}"
    );
    assert!(
        elapsed < Duration::from_millis(60),
        "completer blocked for {elapsed:?} instead of returning stale result"
    );

    // Poll until background completion finishes and reports Ready.
    let deadline = Instant::now() + Duration::from_secs(1);
    let mut became_ready = false;
    while Instant::now() < deadline {
        if completer.poll_completion() == CompletionStatus::Ready {
            became_ready = true;
            break;
        }
        thread::sleep(Duration::from_millis(5));
    }
    assert!(became_ready, "background completion never reported Ready");

    // Re-querying now returns Fresh immediately from cache.
    let fresh = completer.complete("slow", 4);
    assert!(matches!(fresh, CompletionResult::Fresh { .. }));
    assert_eq!(fresh.suggestions()[0].value, "slow_done");
    assert_eq!(
        fresh.suggestions()[0].description.as_deref(),
        Some("Int — Computed asynchronously.")
    );
}

#[test]
fn suggestion_formatting_badges_menu_and_tab_bindings() {
    let sug = format_suggestion(
        ReplCompletion {
            label: "map".to_owned(),
            kind: "value",
            detail: Some("(a -> b) -> List a -> List b".to_owned()),
            documentation: Some("Apply a function to every element.".to_owned()),
        },
        Span::new(5, 7),
    );
    assert_eq!(sug.value, "map");
    assert_eq!(
        sug.display_override.as_deref(),
        Some("[val] map  (a -> b) -> List a -> List b")
    );
    assert_eq!(
        sug.description.as_deref(),
        Some("(a -> b) -> List a -> List b — Apply a function to every element.")
    );
    assert_eq!(kind_badge("constructor"), "[con]");
    assert_eq!(kind_badge("field"), "[fld]");
    assert_eq!(kind_badge("operation"), "[op] ");
    assert_eq!(kind_badge("module"), "[mod]");

    let menu = build_completion_menu(false);
    assert_eq!(menu.name(), COMPLETION_MENU_NAME);

    for mut kb in [default_emacs_keybindings(), default_vi_insert_keybindings()] {
        configure_completion_bindings(&mut kb);
        assert_eq!(
            kb.find_binding(KeyModifiers::NONE, KeyCode::Tab),
            Some(ReedlineEvent::UntilFound(vec![
                ReedlineEvent::Menu(COMPLETION_MENU_NAME.to_owned()),
                ReedlineEvent::MenuNext,
            ]))
        );
        assert_eq!(
            kb.find_binding(KeyModifiers::SHIFT, KeyCode::BackTab),
            Some(ReedlineEvent::MenuPrevious)
        );
    }
}

#[test]
fn measure_and_stack_flag_completions_replace_leading_dashes() {
    let mut session = Session::new();
    let _ = session.enter("let x = 1");
    let session = Arc::new(session);
    let handle: CompletionHandle =
        Arc::new(move |input, at, dotted| session.complete_pending(input, at, dotted));
    let epoch = Arc::new(AtomicU64::new(0));
    let mut completer =
        FlickCompleter::with_wait_budget(Some(handle), None, epoch, Duration::from_secs(2));

    for (line, expected_flags) in [
        (":time --", &["--runs"][..]),
        (":alloc --", &["--check-leaks"][..]),
        (":profile --", &["--folded", "--interval"][..]),
        (":stack --", &["--handlers"][..]),
    ] {
        let res = complete_fresh(&mut completer, line, line.len());
        let values: Vec<&str> = res.suggestions().iter().map(|s| s.value.as_str()).collect();
        for flag in expected_flags {
            let sug = res
                .suggestions()
                .iter()
                .find(|s| s.value == *flag)
                .unwrap_or_else(|| panic!("expected `{flag}` for `{line}`, got {values:?}"));
            let dash_start = line.rfind("--").expect("has --");
            assert_eq!(
                sug.span,
                Span::new(dash_start, line.len()),
                "span for `{line}` must replace `--`, not append after it"
            );
            let replaced = format!("{}{}", &line[..sug.span.start], sug.value);
            assert!(
                !replaced.contains("----"),
                "corrupted flag replacement for `{line}`: {replaced}"
            );
        }
    }
}
