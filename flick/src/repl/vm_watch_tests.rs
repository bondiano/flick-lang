//! `:watch` on the VM engine: values of the accepted revision computed as a
//! fresh process would, refusals before anything runs, and the store's
//! guarantees across reloads.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::repl::PrintOptions;

use super::{ReplWatcher, TempProject, eval_result};
use crate::repl::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::vm_project::ProjectContext;
use crate::repl::watches::{WatchOp, WatchReply, render};
use crate::repl::worker::SessionWorker;

const CALC: &str = "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";
const CART: &str = "module App.Cart exposing (total, quote)\n\nimport App.Calc\n\ntotal : Int\nlet total = App.Calc.price 21\n\nquote : Int -> Int\nlet quote x = App.Calc.price x\n";
const PAIR: &str = "(App.Cart.total, App.Cart.quote 21)";

#[path = "vm_watch_cover_tests.rs"]
mod cover;
#[path = "vm_watch_together_tests.rs"]
mod together;

fn open(proj: &TempProject) -> VmReplEngine {
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    VmReplEngine::with_project(PrintOptions::plain(), ctx)
}

fn cart(tag: &str) -> (TempProject, VmReplEngine) {
    let proj = TempProject::new(tag);
    proj.write("src/App/Calc.fl", CALC);
    proj.write("src/App/Cart.fl", CART);
    let engine = open(&proj);
    (proj, engine)
}

fn watch(engine: &mut dyn ReplEngine, op: WatchOp) -> WatchReply {
    engine.watch(op, Arc::new(AtomicBool::new(false)))
}

fn add(engine: &mut dyn ReplEngine, expr: &str) -> String {
    match watch(engine, WatchOp::Add(expr.to_owned())) {
        WatchReply::Watches(added) => render(&added[0]),
        other => panic!("expected `{expr}` to be watched, got {other:?}"),
    }
}

fn listed(engine: &mut dyn ReplEngine) -> Vec<String> {
    match watch(engine, WatchOp::List) {
        WatchReply::Watches(all) => all.iter().map(render).collect(),
        other => panic!("expected the watch list, got {other:?}"),
    }
}

fn reload_summary(engine: &mut VmReplEngine) -> String {
    match engine.reload(ReloadMode::HotSwap) {
        ReloadOutcome::HotSwapped { summary, .. } | ReloadOutcome::FullReloaded { summary, .. } => {
            summary
        }
        other => panic!("expected an accepted reload, got {other:?}"),
    }
}

fn price_times(n: u32) -> String {
    CALC.replace("x * 2", &format!("x * {n}"))
}

#[test]
fn a_watch_gives_the_fresh_answer_while_live_phrases_keep_live_state() {
    let (proj, mut engine) = cart("pin-fresh");
    let _ = eval_result(&mut engine, "let kept = 5");
    assert_eq!(eval_result(&mut engine, PAIR), "(42, 42) : (Int, Int)");
    assert_eq!(
        add(&mut engine, PAIR),
        format!("#1 {PAIR} = (42, 42) : (Int, Int) (rev 1)")
    );
    // The watch left the previous phrase, `it` and the bindings alone.
    assert_eq!(eval_result(&mut engine, "it"), "(42, 42) : (Int, Int)");
    assert_eq!(eval_result(&mut engine, "kept"), "5 : Int");

    proj.write("src/App/Calc.fl", &price_times(3));
    let summary = reload_summary(&mut engine);
    assert_eq!(
        summary,
        format!(
            "reloaded App.Calc (rev 2, 1 definition hot-swapped)\n#1 {PAIR} = (63, 63) : (Int, Int) (rev 2)"
        )
    );
    // The live session keeps `total` as it was initialized.
    assert_eq!(eval_result(&mut engine, PAIR), "(42, 63) : (Int, Int)");

    // A fresh engine on the same sources is the reference answer.
    let mut fresh = open(&proj);
    assert_eq!(eval_result(&mut fresh, PAIR), "(63, 63) : (Int, Int)");
    fresh
        .shutdown()
        .expect("fresh engine shuts down without leaks");
    engine
        .shutdown()
        .expect("live engine shuts down without leaks");
}

#[test]
fn two_watches_refresh_together_unwatch_drops_one_and_a_rejected_save_keeps_values() {
    let (proj, mut engine) = cart("pin-two");
    assert_eq!(
        add(&mut engine, "App.Cart.total"),
        "#1 App.Cart.total = 42 : Int (rev 1)"
    );
    assert_eq!(
        add(&mut engine, "App.Cart.quote 1"),
        "#2 App.Cart.quote 1 = 2 : Int (rev 1)"
    );

    proj.write("src/App/Calc.fl", &price_times(3));
    let _ = reload_summary(&mut engine);
    assert_eq!(
        listed(&mut engine),
        [
            "#1 App.Cart.total = 63 : Int (rev 2)",
            "#2 App.Cart.quote 1 = 3 : Int (rev 2)",
        ]
    );

    assert_eq!(
        watch(&mut engine, WatchOp::Remove(1)),
        WatchReply::Removed(1)
    );
    assert_eq!(
        watch(&mut engine, WatchOp::Remove(1)),
        WatchReply::Refused("no watch #1".to_owned().into())
    );

    proj.write(
        "src/App/Calc.fl",
        "module App.Calc exposing (price)\nlet price = (\n",
    );
    let ReloadOutcome::Error { message, .. } = engine.reload(ReloadMode::HotSwap) else {
        panic!("a save that does not parse is rejected");
    };
    assert!(
        message.ends_with("\n#2 App.Cart.quote 1 = 3 : Int (rev 2; kept: save rejected)"),
        "{message}"
    );

    proj.write("src/App/Calc.fl", &price_times(4));
    let _ = reload_summary(&mut engine);
    assert_eq!(
        listed(&mut engine),
        ["#2 App.Cart.quote 1 = 4 : Int (rev 3)"]
    );
    engine.shutdown().expect("clean shutdown");
}

const NOISY: &str = "\
module App.Noisy exposing (shout, loud, job, reader, handlers, Counter, none)

import Host
import Console
import FileSystem
import PlatformError

shout : String ->{Host.Console} Unit
let shout s = Console.log (\"! \" ++ s)

loud : Int ->{Host.Console} Int
let loud n =
  shout \"side effect!\"
  n

job : Eff {Host.Console} {} Unit
let job = task { shout \"from a task\" }

reader : String ->{Async, FileSystem.FileSystem; PlatformError.PlatformError} String
let reader path = FileSystem.read_file_string path

handlers : { run : String ->{Host.Console} Unit }
let handlers = { run = shout }

type alias Counter = { cell : Ref Int; name : String }

none : Option Counter
let none = None
";

const SPREAD: &str = "\
module App.Spread exposing (changed, with_cell)

original : { value : Int; kept : Bool }
let original = { value = 1; kept = true }

changed : { value : String; kept : Bool; added : String }
let changed = { ...original; value = \"changed\"; added = \"added\" }

with_cell : { cell : Ref Int; value : Int } -> { cell : Ref Int; value : String }
let with_cell before = { ...before; value = \"another type\" }
";

fn std_project(tag: &str) -> TempProject {
    let proj = TempProject::new(tag);
    proj.write(
        "flick.toml",
        "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n[dependencies]\nstd = \"0.4.0\"\n",
    );
    proj.write("src/App/Noisy.fl", NOISY);
    proj.write("src/App/Spread.fl", SPREAD);
    proj
}

fn refusal(engine: &mut dyn ReplEngine, expr: &str) -> String {
    match watch(engine, WatchOp::Add(expr.to_owned())) {
        WatchReply::Refused(failure) => failure.message,
        other => panic!("expected `{expr}` to be refused, got {other:?}"),
    }
}

#[test]
fn refusals_come_before_anything_runs_and_pin_nothing() {
    let proj = std_project("pin-refuse");
    let mut engine = open(&proj);
    let _ = eval_result(&mut engine, "import Ref");
    let _ = eval_result(&mut engine, "let kept = 5");
    let _ = eval_result(&mut engine, "let! cell = Ref.make 5");
    assert_eq!(eval_result(&mut engine, "kept * 2"), "10 : Int");
    let cases = [
        // Indirect IO: `loud` prints through `shout`.
        (
            "App.Noisy.loud 3",
            "`Eff {Console | a} b Int` runs or holds effects",
        ),
        (
            "App.Noisy.job",
            "`Eff {Console} none Unit` runs or holds effects",
        ),
        (
            "App.Noisy.reader",
            "`String ->{FileSystem, Async; PlatformError} String` has an effect row",
        ),
        (
            "App.Noisy.handlers",
            "`{ run : String ->{Console} Unit }` has an effect row",
        ),
        (
            "App.Noisy.none",
            "`Option { cell : Ref Int; name : String }` holds a mutable `Ref`",
        ),
        ("App.Spread.with_cell", "holds a mutable `Ref`"),
        ("kept + 1", "`kept` (Repl.P2) is a value of this session"),
        (
            "cell",
            "`cell` (Repl.P3) is a live mutable value of this session",
        ),
        ("it", "`it` (Repl.P4) is a value of this session"),
        (
            "let y = 1",
            "`:watch` takes an expression, not a declaration",
        ),
    ];
    for (expr, reason) in cases {
        let message = refusal(&mut engine, expr);
        assert!(
            message.starts_with(&format!("cannot watch `{expr}`: ")) && message.contains(reason),
            "`{expr}`: {message}"
        );
    }
    assert!(listed(&mut engine).is_empty());
    engine.shutdown().expect("clean shutdown");
}

#[test]
fn a_pure_record_spread_refreshes_and_a_constrained_prior_it_survives() {
    let proj = std_project("pin-spread");
    let mut engine = open(&proj);
    assert_eq!(
        eval_result(&mut engine, "List.sort"),
        "<function> : Ord a => List a -> List a"
    );
    let changed = "{ added = \"added\", kept = true, value = \"changed\" } \
                   : { added : String; kept : Bool; value : String }";
    assert_eq!(
        add(&mut engine, "App.Spread.changed"),
        format!("#1 App.Spread.changed = {changed} (rev 1)")
    );
    assert_eq!(
        eval_result(&mut engine, "it [3, 1, 2]"),
        "[1, 2, 3] : List Int"
    );

    proj.write(
        "src/App/Spread.fl",
        &SPREAD.replace("\"added\" }", "\"edited\" }"),
    );
    let summary = reload_summary(&mut engine);
    assert!(
        summary.ends_with(&format!(
            "#1 App.Spread.changed = {} (rev 2)",
            changed.replace("\"added\",", "\"edited\",")
        )),
        "{summary}"
    );
    engine.shutdown().expect("clean shutdown");
}

const SPIN: &str = "\
module App.Spin exposing (run)

rounds : Int
let rounds = 10

count : Int -> Int -> Int
let rec count n acc = if n == 0 then acc else count (n - 1) (acc + 1)

run : Int -> Int
let run k = count (rounds + k) 0
";

#[test]
fn a_calculation_cut_by_its_budget_or_interrupted_keeps_the_last_value() {
    let proj = TempProject::new("pin-spin");
    proj.write("src/App/Spin.fl", SPIN);
    let mut engine = open(&proj);
    assert_eq!(
        add(&mut engine, "App.Spin.run 0"),
        "#1 App.Spin.run 0 = 10 : Int (rev 1)"
    );

    proj.write("src/App/Spin.fl", &SPIN.replace("= 10", "= 1000000000"));
    engine.watch.budget_ms = 100;
    let summary = reload_summary(&mut engine);
    assert!(
        summary.ends_with(
            "#1 App.Spin.run 0 = 10 : Int (rev 1; rev 2 failed)\n  \
             stopped after 100 ms, the time a watch calculation gets"
        ),
        "{summary}"
    );

    engine.watch.budget_ms = 60_000;
    let interrupt = Arc::new(AtomicBool::new(false));
    let flag = Arc::clone(&interrupt);
    let stopper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(150));
        flag.store(true, Ordering::Release);
    });
    let started = Instant::now();
    let reply = engine.watch(WatchOp::Add("App.Spin.run 1".to_owned()), interrupt);
    stopper.join().expect("stopper thread");
    assert!(
        started.elapsed() < Duration::from_secs(30),
        "Ctrl-C stops a watch"
    );
    let WatchReply::Watches(added) = reply else {
        panic!("an interrupted watch is still pinned: {reply:?}");
    };
    assert_eq!(render(&added[0]), "#2 App.Spin.run 1 (rev 2 interrupted)");

    proj.write("src/App/Spin.fl", &SPIN.replace("= 10", "= 5"));
    let _ = reload_summary(&mut engine);
    assert_eq!(
        listed(&mut engine),
        [
            "#1 App.Spin.run 0 = 5 : Int (rev 3)",
            "#2 App.Spin.run 1 = 6 : Int (rev 3)",
        ]
    );
    engine.shutdown().expect("clean shutdown");
}

#[test]
fn repeated_refreshes_leave_the_live_vm_heap_and_modules_as_they_were() {
    let (proj, mut engine) = cart("pin-bounded");
    let _ = add(&mut engine, PAIR);
    let _ = add(&mut engine, "App.Cart.quote 5");
    let mut snapshot = None;
    for round in 1..=12_u32 {
        proj.write("src/App/Calc.fl", &price_times(2 + round % 2));
        let _ = reload_summary(&mut engine);
        let watches = listed(&mut engine);
        assert!(
            watches
                .iter()
                .all(|w| w.ends_with(&format!("(rev {})", round + 1))),
            "every refresh finishes without a leak: {watches:?}"
        );
        let host = engine.repl_host();
        let state = (host.session().heap_inventory().total, host.loaded_modules());
        if round == 2 {
            snapshot = Some(state);
        } else if round % 2 == 0 {
            assert_eq!(Some(&state), snapshot.as_ref(), "round {round}");
        }
    }
    engine.shutdown().expect("clean shutdown");
}

#[test]
fn rapid_saves_end_on_the_newest_revision_in_order() {
    let proj = TempProject::new("pin-rapid");
    proj.write("src/App/Calc.fl", CALC);
    proj.write("src/App/Cart.fl", CART);
    let ctx = ProjectContext {
        start_dir: proj.dir.clone(),
        ..ProjectContext::default()
    };
    let mut worker = SessionWorker::new(
        move || VmReplEngine::with_project(PrintOptions::plain(), ctx.clone()),
        PrintOptions::plain(),
        64 * 1024,
    );
    let _ = add(&mut worker, PAIR);
    let lines = Arc::new(Mutex::new(Vec::<String>::new()));
    let sink = Arc::clone(&lines);
    let watcher = ReplWatcher::spawn_with_timings(
        vec![proj.dir.clone()],
        worker.watch_reload_handle().expect("watch handle"),
        Arc::new(AtomicU64::new(0)),
        Arc::new(move |line| sink.lock().expect("lock lines").push(line)),
        Duration::from_millis(30),
        Duration::from_millis(40),
    );
    for n in 3..=7 {
        proj.write("src/App/Calc.fl", &price_times(n));
        thread::sleep(Duration::from_millis(15));
    }
    let newest = format!("#1 {PAIR} = (147, 147) : (Int, Int)");
    let deadline = Instant::now() + Duration::from_secs(30);
    while !lines
        .lock()
        .expect("lock")
        .iter()
        .any(|l| l.contains(&newest))
    {
        assert!(
            Instant::now() < deadline,
            "{:?}",
            lines.lock().expect("lock")
        );
        thread::sleep(Duration::from_millis(20));
    }
    drop(watcher);
    let revision = worker.project_revision().as_u64();
    assert_eq!(listed(&mut worker), [format!("{newest} (rev {revision})")]);
    let seen: Vec<u64> = lines
        .lock()
        .expect("lock")
        .iter()
        .filter_map(|l| l.split(" (rev ").nth(1)?.split(')').next()?.parse().ok())
        .collect();
    assert!(seen.windows(2).all(|w| w[0] < w[1]), "{seen:?}");
    worker.shutdown().expect("clean shutdown");
}

#[test]
fn ctrl_c_cancels_a_refresh_and_leaves_values_bindings_and_jobs_alone() {
    let proj = std_project("pin-cancel");
    proj.write("src/App/Spin.fl", SPIN);
    let mut engine = open(&proj);
    engine.watch.budget_ms = 60_000;
    for import in ["import Platform", "import Effect", "import Duration"] {
        let _ = eval_result(&mut engine, import);
    }
    let _ = eval_result(&mut engine, "let kept = 5");
    // The session's Ctrl-C flag: `:watch` hands it to the engine.
    let ctrl_c = Arc::new(AtomicBool::new(false));
    for expr in ["App.Spin.run 0", "App.Spin.run 1"] {
        let reply = engine.watch(WatchOp::Add(expr.to_owned()), Arc::clone(&ctrl_c));
        assert!(matches!(reply, WatchReply::Watches(_)), "{reply:?}");
    }
    let job = "task {\n  loop {\n    Platform.stdout_line \"tick\"\n    \
               Effect.sleep (Result.with_default Duration.zero (Duration.millis 20.0))\n  }\n}";
    assert!(
        matches!(engine.spawn_bg(job), EngineResponse::Output { result: Some(ref m), .. } if m == "[1] started")
    );

    proj.write("src/App/Spin.fl", &SPIN.replace("= 10", "= 1000000000"));
    let flag = Arc::clone(&ctrl_c);
    let stopper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(200));
        flag.store(true, Ordering::Release);
    });
    let started = Instant::now();
    let summary = reload_summary(&mut engine);
    stopper.join().expect("stopper thread");
    assert!(
        started.elapsed() < Duration::from_secs(30),
        "Ctrl-C, not the {} ms budget, ended the refresh",
        engine.watch.budget_ms
    );
    assert!(
        summary.ends_with(
            "#1 App.Spin.run 0 = 10 : Int (rev 1; rev 2 interrupted)\n\
             #2 App.Spin.run 1 = 11 : Int (rev 1; rev 2 interrupted)"
        ),
        "{summary}"
    );
    assert!(
        !ctrl_c.load(Ordering::Acquire),
        "the refresh consumed Ctrl-C"
    );
    assert_eq!(eval_result(&mut engine, "kept"), "5 : Int");
    assert_eq!(engine.list_jobs().len(), 1, "{:?}", engine.list_jobs());
    let EngineResponse::Output { stdout, .. } = engine.kill_job(1) else {
        panic!("the job is still there to stop");
    };
    assert!(stdout.lines().any(|l| l == "tick"), "{stdout:?}");

    proj.write("src/App/Spin.fl", &SPIN.replace("= 10", "= 5"));
    let _ = reload_summary(&mut engine);
    assert_eq!(
        listed(&mut engine),
        [
            "#1 App.Spin.run 0 = 5 : Int (rev 3)",
            "#2 App.Spin.run 1 = 6 : Int (rev 3)",
        ]
    );
    engine.shutdown().expect("clean shutdown");
}
