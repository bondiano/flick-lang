#![cfg(feature = "vm")]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use flick_core::repl::{PrintOptions, ProjectRevision};
use reedline::ExternalPrinter;

use super::{ReplWatcher, external_printer_sink};
use crate::repl::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::vm_project::ProjectContext;
use crate::repl::worker::SessionWorker;

#[path = "watch_revision_tests.rs"]
mod revision_tests;

#[path = "vm_watch_tests.rs"]
mod pinned_tests;

static TEMP_WRITE_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempProject {
    dir: PathBuf,
}

impl TempProject {
    fn new(tag: &str) -> Self {
        let unique = format!(
            "flick-repl-proj-{tag}-{}-{}",
            process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        );
        let dir = env::temp_dir().join(unique);
        fs::create_dir_all(dir.join("src/App")).expect("create temp project dirs");
        fs::write(
            dir.join("flick.toml"),
            "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
        )
        .expect("write flick.toml");
        Self { dir }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let path = self.dir.join(rel);
        let parent = path.parent().expect("relative project path has parent");
        fs::create_dir_all(parent).expect("create parent dirs");
        // Write via a dot-prefixed sibling and rename atomically so the
        // background watcher never observes the transient 0-byte file left by
        // `O_TRUNC` during `fs::write` (an empty `.fl` module compiles cleanly
        // with all exports removed).
        let file_name = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("valid UTF-8 file name");
        let seq = TEMP_WRITE_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".{file_name}.{seq}.tmp"));
        fs::write(&tmp, content)
            .and_then(|()| fs::rename(&tmp, &path))
            .expect("write project file");
        path
    }
}

impl Drop for TempProject {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn eval_result(engine: &mut dyn ReplEngine, phrase: &str) -> String {
    let interrupt = Arc::new(AtomicBool::new(false));
    match engine.eval(phrase, interrupt) {
        EngineResponse::Output {
            result: Some(res), ..
        } => res,
        EngineResponse::Output { result: None, .. } => String::new(),
        other => panic!("expected Output for `{phrase}`, got {other:?}"),
    }
}

fn assert_hot_swapped(engine: &mut VmReplEngine, expected_rev: u64, expected_changed: &[&str]) {
    let ReloadOutcome::HotSwapped {
        revision,
        changed_modules,
        reused_modules,
        summary,
    } = engine.reload(ReloadMode::HotSwap)
    else {
        panic!("expected HotSwapped");
    };
    assert_eq!(revision, ProjectRevision::new(expected_rev));
    assert_eq!(
        engine.project_revision(),
        ProjectRevision::new(expected_rev)
    );
    let want: Vec<String> = expected_changed.iter().map(|s| (*s).into()).collect();
    assert_eq!(changed_modules, want);
    assert!(reused_modules.is_empty(), "{reused_modules:?}");
    assert!(
        summary.contains(&format!("rev {expected_rev}")),
        "{summary}"
    );
    for m in expected_changed {
        assert!(summary.contains(m), "{summary}");
    }
}

#[test]
fn hot_swap_updates_preexisting_closure_and_incompatible_change_keeps_old_until_confirmed() {
    let proj = TempProject::new("hotswap");
    proj.write(
        "src/App/Math.fl",
        "module App.Math exposing (scale)\n\nsecret : Int\nlet secret = 100\n\nscale : Int -> Int\nlet scale x = x * 2\n",
    );
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let mut engine = VmReplEngine::with_project(PrintOptions::plain(), ctx);
    assert_eq!(engine.project_revision(), ProjectRevision::INITIAL);
    let notice = engine.take_startup_notice().unwrap_or_default();
    assert!(
        notice.contains("loaded 1 project module") && notice.contains("(rev 1)"),
        "expected project startup load notice with rev 1, got: {notice}"
    );

    let _ = eval_result(&mut engine, "let captured x = App.Math.scale x");
    let _ = eval_result(&mut engine, "let keep_me = 42");
    assert_eq!(eval_result(&mut engine, "captured 5"), "10 : Int");

    assert!(matches!(
        engine.set_module("App.Math"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(engine.active_module().as_deref(), Some("App.Math"));
    assert_eq!(eval_result(&mut engine, "secret + 1"), "101 : Int");
    assert!(matches!(
        engine.set_module("-"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(engine.active_module(), None);

    proj.write(
        "src/App/Math.fl",
        "module App.Math exposing (scale)\n\nsecret : Int\nlet secret = 100\n\nscale : Int -> Int\nlet scale x = x * 3\n",
    );
    assert_hot_swapped(&mut engine, 2, &["App.Math"]);
    assert_eq!(eval_result(&mut engine, "captured 5"), "15 : Int");

    assert_eq!(engine.reload(ReloadMode::HotSwap), ReloadOutcome::Unchanged);
    assert_eq!(engine.project_revision(), ProjectRevision::new(2));

    proj.write(
        "src/App/Math.fl",
        "module App.Math exposing (scale)\n\nscale : String -> Int\nlet scale s = if s == \"hello\" then 5 else 0\n",
    );
    let ReloadOutcome::NeedsConfirmation {
        incompatible,
        dependent_phrases,
        report,
    } = engine.reload(ReloadMode::HotSwap)
    else {
        panic!("expected NeedsConfirmation");
    };
    assert!(
        incompatible
            .iter()
            .any(|d| d.module == "App.Math" && d.name == "scale")
    );
    assert!(dependent_phrases.iter().any(|p| p.phrase_number == 1));
    assert!(
        report.contains("App.Math.scale") && report.contains("<repl:1>"),
        "{report}"
    );
    assert_eq!(engine.project_revision(), ProjectRevision::new(2));
    assert_eq!(eval_result(&mut engine, "captured 5"), "15 : Int");

    let ReloadOutcome::FullReloaded {
        revision,
        changed_modules,
        reused_modules,
        summary,
        ..
    } = engine.reload(ReloadMode::ForceFull)
    else {
        panic!("expected FullReloaded");
    };
    assert_eq!(revision, ProjectRevision::new(3));
    assert_eq!(engine.project_revision(), ProjectRevision::new(3));
    assert_eq!(changed_modules, vec!["App.Math"]);
    assert!(reused_modules.is_empty());
    assert!(
        summary.contains("full reload complete") && summary.contains("rev 3"),
        "{summary}"
    );
    assert_eq!(
        eval_result(&mut engine, "App.Math.scale \"hello\""),
        "5 : Int"
    );
    assert_eq!(eval_result(&mut engine, "keep_me"), "42 : Int");
    engine.shutdown().expect("clean VM shutdown");
}

#[test]
fn watch_mode_hot_swaps_via_external_printer_and_reports_syntax_errors_once() {
    let proj = TempProject::new("watch");
    proj.write(
        "src/App/Math.fl",
        "\
module App.Math exposing (scale)

scale : Int -> Int
let scale x = x * 2
",
    );
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let factory_ctx = ctx.clone();
    let mut worker = SessionWorker::new(
        move || VmReplEngine::with_project(PrintOptions::plain(), factory_ctx.clone()),
        PrintOptions::plain(),
        64 * 1024,
    );

    let _ = eval_result(&mut worker, "let f x = App.Math.scale x");
    assert_eq!(eval_result(&mut worker, "f 5"), "10 : Int");

    let printer = ExternalPrinter::<String>::default();
    let watch_handle = worker.watch_reload_handle().expect("watch handle");
    let epoch = Arc::new(AtomicU64::new(0));
    let logged = Arc::new(Mutex::new(Vec::<String>::new()));
    let logged_sink = Arc::clone(&logged);
    let ext_sink = external_printer_sink(&printer);
    let combined_sink = Arc::new(move |line: String| {
        ext_sink(line.clone());
        if let Ok(mut g) = logged_sink.lock() {
            g.push(line);
        }
    });

    let watcher = ReplWatcher::spawn_with_timings(
        vec![proj.dir.clone()],
        watch_handle,
        Arc::clone(&epoch),
        combined_sink,
        Duration::from_millis(30),
        Duration::from_millis(40),
    );

    // 1. Compatible save -> hot-swap summary arrives on ExternalPrinter and f 5 updates.
    thread::sleep(Duration::from_millis(80));
    proj.write(
        "src/App/Math.fl",
        "\
module App.Math exposing (scale)

scale : Int -> Int
let scale x = x * 4
",
    );
    let deadline = Instant::now() + Duration::from_secs(5);
    while epoch.load(Ordering::Acquire) == 0 && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(25));
    }
    assert!(
        epoch.load(Ordering::Acquire) >= 1,
        "watcher did not trigger reload within timeout"
    );
    let line = printer
        .get_line()
        .expect("ExternalPrinter should receive one-line reload summary");
    assert!(line.contains("[watch] reloaded App.Math"), "{line}");
    assert_eq!(eval_result(&mut worker, "f 5"), "20 : Int");

    // 2. Syntax error -> keeps last good version and emits diagnostic ONCE.
    proj.write(
        "src/App/Math.fl",
        "module App.Math exposing (scale)\nlet scale = (",
    );
    let err_deadline = Instant::now() + Duration::from_secs(5);
    while logged.lock().expect("lock").len() < 2 && Instant::now() < err_deadline {
        thread::sleep(Duration::from_millis(25));
    }
    let err_line = printer
        .get_line()
        .expect("ExternalPrinter should receive syntax error notice");
    assert!(err_line.contains("kept previous version"), "{err_line}");
    // Previous working version stays active!
    assert_eq!(eval_result(&mut worker, "f 5"), "20 : Int");
    // Wait several poll cycles and assert NO duplicate error was printed.
    thread::sleep(Duration::from_millis(220));
    assert_eq!(
        logged.lock().expect("lock").len(),
        2,
        "syntax error must be reported once per change: {:?}",
        logged.lock().expect("lock")
    );
    assert!(printer.get_line().is_none());

    // 3. Fixing the syntax error recovers live session automatically.
    proj.write(
        "src/App/Math.fl",
        "\
module App.Math exposing (scale)

scale : Int -> Int
let scale x = x * 5
",
    );
    let fix_deadline = Instant::now() + Duration::from_secs(5);
    while epoch.load(Ordering::Acquire) < 2 && Instant::now() < fix_deadline {
        thread::sleep(Duration::from_millis(25));
    }
    assert!(epoch.load(Ordering::Acquire) >= 2);
    assert_eq!(eval_result(&mut worker, "f 5"), "25 : Int");

    drop(watcher);
    worker.shutdown().expect("clean worker shutdown");
}

#[test]
fn load_file_loads_standalone_module_into_empty_session() {
    let proj = TempProject::new("standalone-load");
    let extra = proj.write(
        "Extra.fl",
        "\
module Extra exposing (triple)

triple : Int -> Int
let triple n = n * 3
",
    );
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let mut engine = VmReplEngine::with_project(PrintOptions::plain(), ctx);
    match engine.load_file(&extra.to_string_lossy()) {
        EngineResponse::Output {
            result: Some(msg), ..
        } => assert!(msg.contains("loaded Extra"), "{msg}"),
        other => panic!("expected loaded Extra, got {other:?}"),
    }
    assert_eq!(eval_result(&mut engine, "Extra.triple 7"), "21 : Int");
    engine.shutdown().expect("clean shutdown");
}

#[test]
fn a_rewrite_of_the_same_length_and_mtime_is_still_a_change() {
    let dir = env::temp_dir().join(format!("flick-watch-same-len-{}", process::id()));
    fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("Main.fl");
    fs::write(&file, "let x = 1\n").expect("write");
    let paths: super::WatchPathList = Arc::new(Mutex::new(vec![dir.clone()]));
    let before = super::snapshot_paths(&paths);
    let mtime = fs::metadata(&file)
        .and_then(|m| m.modified())
        .expect("mtime");
    fs::write(&file, "let x = 2\n").expect("rewrite");
    fs::File::options()
        .write(true)
        .open(&file)
        .and_then(|f| f.set_modified(mtime))
        .expect("restore mtime");
    let after = super::snapshot_paths(&paths);
    let _ = fs::remove_dir_all(&dir);
    assert_ne!(before, after, "only the content hash tells these apart");
}
