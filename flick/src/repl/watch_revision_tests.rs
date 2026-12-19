use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{PrintOptions, ProjectRevision};

use super::{TempProject, eval_result};
use crate::repl::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::vm_project::ProjectContext;
use crate::repl::watch::{ReloadKind, ReplWatcher, WatchEvent};
use crate::repl::worker::SessionWorker;

fn assert_accepted_event(
    event: WatchEvent,
    expected_rev: u64,
    expected_changed: &[&str],
    expected_reused: &str,
) {
    match event {
        WatchEvent::Accepted {
            revision,
            kind,
            changed_modules,
            reused_modules,
            summary,
            ..
        } => {
            assert_eq!(revision, ProjectRevision::new(expected_rev));
            assert_eq!(kind, ReloadKind::HotSwap);
            let want_changed: Vec<String> = expected_changed.iter().map(|s| (*s).into()).collect();
            assert_eq!(changed_modules, want_changed);
            assert!(
                reused_modules.iter().any(|m| m == expected_reused),
                "expected {expected_reused} reused, got {reused_modules:?}"
            );
            assert!(
                summary.contains(&format!("rev {expected_rev}")),
                "{summary}"
            );
        }
        other => panic!("expected WatchEvent::Accepted, got {other:?}"),
    }
}

fn wait_for_event_count(events: &Mutex<Vec<WatchEvent>>, count: usize) -> WatchEvent {
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let guard = events.lock().expect("lock events");
        if guard.len() >= count {
            assert_eq!(guard.len(), count, "{guard:?}");
            return guard[count - 1].clone();
        }
        drop(guard);
        thread::sleep(Duration::from_millis(25));
    }
    panic!(
        "timed out waiting for {count} watch event(s), got {:?}",
        events.lock().expect("lock events")
    );
}

type EventRecorder = (
    Arc<AtomicU64>,
    Arc<Mutex<Vec<String>>>,
    Arc<Mutex<Vec<WatchEvent>>>,
    ReplWatcher,
);

fn spawn_recording_watcher(
    proj: &TempProject,
    worker: &SessionWorker<VmReplEngine, impl Fn() -> VmReplEngine + Send + Sync + 'static>,
) -> EventRecorder {
    let watch_handle = worker.watch_reload_handle().expect("watch handle");
    let epoch = Arc::new(AtomicU64::new(0));
    let lines = Arc::new(Mutex::new(Vec::<String>::new()));
    let events = Arc::new(Mutex::new(Vec::<WatchEvent>::new()));
    let lines_sink = Arc::clone(&lines);
    let events_sink = Arc::clone(&events);
    let watcher = ReplWatcher::spawn_with_timings_and_listener(
        vec![proj.dir.clone()],
        watch_handle,
        Arc::clone(&epoch),
        Arc::new(move |line| lines_sink.lock().expect("lock lines").push(line)),
        Some(Arc::new(move |ev| {
            events_sink.lock().expect("lock events").push(ev);
        })),
        Duration::from_millis(30),
        Duration::from_millis(40),
    );
    (epoch, lines, events, watcher)
}

/// Writes `files` as one change: holding the watched-path list blocks the
/// watcher's next snapshot, so it cannot reload between the writes. The pause
/// between them outlasts the settle window, as on a stalled runner (#2311).
fn write_together(proj: &TempProject, watcher: &ReplWatcher, files: &[(&str, &str)]) {
    let _paused = watcher.paths.lock().expect("lock watched paths");
    for (i, (path, text)) in files.iter().enumerate() {
        if i > 0 {
            thread::sleep(Duration::from_millis(120));
        }
        proj.write(path, text);
    }
}

#[test]
fn mixed_edit_with_failing_new_initializer_rolls_back_atomically() {
    let proj = TempProject::new("mixed-edit-atomicity");
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 2
",
    );
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let mut engine = VmReplEngine::with_project(PrintOptions::plain(), ctx);
    assert_eq!(engine.project_revision(), ProjectRevision::INITIAL);
    assert_eq!(eval_result(&mut engine, "App.Calc.price 10"), "20 : Int");

    // In one edit, update existing `price` AND add a failing new initializer `boom`.
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price, boom)

price : Int -> Int
let price x = x * 5

boom : Int
let boom = todo \"boom\"
",
    );
    match engine.reload(ReloadMode::HotSwap) {
        ReloadOutcome::Error {
            message,
            already_reported,
            ..
        } => {
            assert!(!already_reported);
            assert!(
                message.contains("App.Calc.boom") && message.contains("rolled back"),
                "{message}"
            );
        }
        other => panic!("expected ReloadOutcome::Error on failing initializer, got {other:?}"),
    }
    // Revision must NOT advance on failed mixed edit.
    assert_eq!(engine.project_revision(), ProjectRevision::INITIAL);

    // Old function must STILL execute the previous version (`* 2`, NOT `* 5`).
    assert_eq!(
        eval_result(&mut engine, "App.Calc.price 10"),
        "20 : Int",
        "failing new initializer must roll back swapped App.Calc.price"
    );
    // Loaded compiler interfaces must NOT expose the failed new binding.
    assert!(
        matches!(
            engine.type_of("App.Calc.boom"),
            EngineResponse::Error { .. }
        ),
        "failed new binding must not appear in loaded interfaces"
    );
    // VM globals and binding schemes must NOT retain the failed new binding.
    let boom_name = MemoryName::new("App.Calc", "boom");
    assert!(
        !engine.repl_host().has_global(&boom_name),
        "failed new binding must not stay registered in VM program"
    );
    assert!(
        engine.repl_host().binding_scheme(&boom_name).is_none(),
        "failed new binding scheme must not stay registered in VM session"
    );

    // Repairing the file and reloading again must succeed cleanly.
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price, bonus)

price : Int -> Int
let price x = x * 5

bonus : Int
let bonus = price 3
",
    );
    match engine.reload(ReloadMode::HotSwap) {
        ReloadOutcome::HotSwapped {
            revision,
            changed_modules,
            ..
        } => {
            assert_eq!(revision, ProjectRevision::new(2));
            assert_eq!(engine.project_revision(), ProjectRevision::new(2));
            assert_eq!(changed_modules, vec!["App.Calc"]);
        }
        other => panic!("expected HotSwapped after repair, got {other:?}"),
    }
    assert_eq!(eval_result(&mut engine, "App.Calc.price 10"), "50 : Int");
    assert_eq!(eval_result(&mut engine, "App.Calc.bonus"), "15 : Int");
    engine.shutdown().expect("clean shutdown with zero leaks");
}

/// `price` takes a `String` now: incompatible with the running session.
const CALC_TAKES_STRING: &str =
    "module App.Calc exposing (price)\n\nprice : String -> Int\nlet price _ = 0\n";
/// `App.Cart` checked against [`CALC_TAKES_STRING`].
const CART_PASSES_STRINGS: &str = "module App.Cart exposing (total, quote)\nimport App.Calc\ntotal : Int\nlet total = App.Calc.price \"a\"\nquote : Int -> Int\nlet quote _ = App.Calc.price \"b\"\n";
/// `App.Calc` that does not parse.
const CALC_BROKEN: &str = "module App.Calc exposing (price)\nlet price = (";

#[test]
fn watch_listener_publishes_structured_revisions_errors_incompatibilities_and_zero_on_unchanged() {
    let proj = TempProject::new("watch-structured");
    let calc_v1 = "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";
    let cart_v1 = "module App.Cart exposing (total, quote)\nimport App.Calc\ntotal : Int\nlet total = App.Calc.price 21\nquote : Int -> Int\nlet quote x = App.Calc.price x\n";
    proj.write("src/App/Calc.fl", calc_v1);
    proj.write("src/App/Cart.fl", cart_v1);
    let factory_ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let mut worker = SessionWorker::new(
        move || VmReplEngine::with_project(PrintOptions::plain(), factory_ctx.clone()),
        PrintOptions::plain(),
        64 * 1024,
    );
    assert_eq!(worker.project_revision(), ProjectRevision::INITIAL);
    let _ = eval_result(&mut worker, "let live_call x = App.Cart.quote x");
    assert_eq!(
        eval_result(&mut worker, "(App.Cart.total, App.Cart.quote 21)"),
        "(42, 42) : (Int, Int)"
    );
    let (epoch, lines, events, watcher) = spawn_recording_watcher(&proj, &worker);

    // 1. Unchanged save -> zero events, zero lines, unchanged revision.
    thread::sleep(Duration::from_millis(80));
    proj.write("src/App/Calc.fl", calc_v1);
    thread::sleep(Duration::from_millis(260));
    assert_eq!(epoch.load(Ordering::Acquire), 0);
    assert_eq!(worker.project_revision(), ProjectRevision::INITIAL);
    assert!(events.lock().expect("lock").is_empty());
    assert!(lines.lock().expect("lock").is_empty());

    // 2. Compatible edit -> Accepted rev 2, changed=[App.Calc], App.Cart reused.
    proj.write(
        "src/App/Calc.fl",
        "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 3\n",
    );
    assert_accepted_event(
        wait_for_event_count(&events, 1),
        2,
        &["App.Calc"],
        "App.Cart",
    );
    assert_eq!(worker.project_revision(), ProjectRevision::new(2));
    assert_eq!(
        eval_result(&mut worker, "(App.Cart.total, live_call 21)"),
        "(42, 63) : (Int, Int)"
    );

    // 3. Incompatible edit -> structured WatchEvent::Incompatible, previous rev 2 stays usable.
    write_together(
        &proj,
        &watcher,
        &[
            ("src/App/Calc.fl", CALC_TAKES_STRING),
            ("src/App/Cart.fl", CART_PASSES_STRINGS),
        ],
    );
    let WatchEvent::Incompatible {
        incompatible,
        report,
        ..
    } = wait_for_event_count(&events, 2)
    else {
        panic!("expected WatchEvent::Incompatible");
    };
    assert!(
        incompatible
            .iter()
            .any(|d| d.module == "App.Calc" && d.name == "price")
    );
    assert!(report.contains("App.Calc.price"), "{report}");
    assert_eq!(worker.project_revision(), ProjectRevision::new(2));

    // 4. Compile error -> structured WatchEvent::Error with diagnostics, rev 2 stays usable.
    write_together(
        &proj,
        &watcher,
        &[
            ("src/App/Cart.fl", cart_v1),
            ("src/App/Calc.fl", CALC_BROKEN),
        ],
    );
    let WatchEvent::Error {
        diagnostics,
        message,
    } = wait_for_event_count(&events, 3)
    else {
        panic!("expected WatchEvent::Error");
    };
    assert!(!diagnostics.is_empty() && !message.is_empty());
    assert_eq!(worker.project_revision(), ProjectRevision::new(2));

    // 5. Repair -> Accepted rev 3, App.Cart reused cleanly!
    proj.write(
        "src/App/Calc.fl",
        "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 4\n",
    );
    assert_accepted_event(
        wait_for_event_count(&events, 4),
        3,
        &["App.Calc"],
        "App.Cart",
    );
    assert_eq!(worker.project_revision(), ProjectRevision::new(3));
    assert_eq!(
        eval_result(&mut worker, "(App.Cart.total, live_call 21)"),
        "(42, 84) : (Int, Int)"
    );
    drop(watcher);
    worker.shutdown().expect("clean worker shutdown");
}
