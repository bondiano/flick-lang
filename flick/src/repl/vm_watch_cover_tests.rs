//! Selective refresh: after an accepted reload only the watches an edit
//! reaches run again, the others are carried forward, and every watch runs
//! when coverage is not complete. A fresh engine on the same files is the
//! oracle for values, types and statuses.

use std::fs;
use std::time::Instant;

use super::{TempProject, add, listed, open};
use crate::repl::engine::{ReloadMode, ReloadOutcome, ReplEngine};
use crate::repl::vm_engine::VmReplEngine;

const CALC: &str = "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = helper x * 2\n\nhelper : Int -> Int\nlet helper x = x * x + 1\n";
const CART: &str = "module App.Cart exposing (quote)\n\nimport App.Calc\n\nquote : Int -> Int\nlet quote n = App.Calc.price n + 1\n";
const SHOP: &str = "module App.Shop exposing (fee)\n\nfee : Int -> Int\nlet fee x = x * 3 + 5\n";
const QUOTE: &str = "App.Cart.quote 21";
const FEE: &str = "App.Shop.fee 1";

fn shop(tag: &str) -> (TempProject, VmReplEngine) {
    let proj = TempProject::new(tag);
    proj.write("src/App/Calc.fl", CALC);
    proj.write("src/App/Cart.fl", CART);
    proj.write("src/App/Shop.fl", SHOP);
    let engine = open(&proj);
    (proj, engine)
}

/// What a fresh engine shows for `exprs` on the project's current files:
/// each value and type, or why it has none.
fn fresh(proj: &TempProject, exprs: &[&str]) -> Vec<String> {
    let mut engine = open(proj);
    let shown: Vec<String> = exprs.iter().map(|e| add(&mut engine, e)).collect();
    shown.iter().map(|line| value_of(line)).collect()
}

/// `#1 expr = v : T` of a rendered watch, without its revision note.
fn value_of(line: &str) -> String {
    line.split(" (rev").next().unwrap_or(line).to_owned()
}

fn values(lines: &[String]) -> Vec<String> {
    lines.iter().map(|line| value_of(line)).collect()
}

/// Reloads, returning the summary and how many calculations ran.
fn counted(engine: &mut VmReplEngine, mode: ReloadMode) -> (String, u64) {
    let before = engine.watch.runs;
    let summary = match engine.reload(mode) {
        ReloadOutcome::HotSwapped { summary, .. } | ReloadOutcome::FullReloaded { summary, .. } => {
            summary
        }
        other => panic!("expected an accepted reload, got {other:?}"),
    };
    (summary, engine.watch.runs - before)
}

fn tail(summary: &str, n: usize) -> Vec<&str> {
    let lines: Vec<&str> = summary.lines().collect();
    lines[lines.len() - n..].to_vec()
}

#[test]
fn an_edit_reruns_only_the_watches_it_reaches_and_carries_the_rest() {
    let (proj, mut engine) = shop("cover-carry");
    add(&mut engine, QUOTE);
    add(&mut engine, FEE);

    // a private helper of `App.Calc`, reached through `App.Cart`'s import
    proj.write("src/App/Calc.fl", &CALC.replace("x * x + 1", "x * x + 2"));
    let (summary, runs) = counted(&mut engine, ReloadMode::HotSwap);
    assert_eq!(runs, 1, "{summary}");
    assert_eq!(
        tail(&summary, 2),
        [
            "#1 App.Cart.quote 21 = 887 : Int (rev 2)",
            "#2 App.Shop.fee 1 = 8 : Int (rev 2, carried from rev 1)",
        ]
    );
    assert_eq!(values(&listed(&mut engine)), fresh(&proj, &[QUOTE, FEE]));

    proj.write("src/App/Shop.fl", &SHOP.replace("x * 3 + 5", "x * 3 + 6"));
    let (summary, runs) = counted(&mut engine, ReloadMode::HotSwap);
    assert_eq!(runs, 1, "{summary}");
    let listing = listed(&mut engine);
    assert_eq!(
        listing,
        [
            "#1 App.Cart.quote 21 = 887 : Int (rev 3, carried from rev 2)",
            "#2 App.Shop.fee 1 = 9 : Int (rev 3)",
        ]
    );
    assert_eq!(values(&listing), fresh(&proj, &[QUOTE, FEE]));
}

#[test]
fn a_new_name_or_a_repaired_save_recalculates_every_watch() {
    let (proj, mut engine) = shop("cover-names");
    add(&mut engine, QUOTE);
    add(&mut engine, FEE);

    proj.write(
        "src/App/Shop.fl",
        &format!("{SHOP}\nextra : Int\nlet extra = 1\n"),
    );
    let (summary, runs) = counted(&mut engine, ReloadMode::HotSwap);
    assert_eq!(runs, 2, "{summary}");
    assert!(
        summary.contains("\nevery watch recalculated: `App.Shop` gained or lost a name\n#1 "),
        "{summary}"
    );

    // a rejected save keeps both; its repair runs both, as kept watches do
    proj.write("src/App/Calc.fl", &CALC.replace("x * x + 1", "x * x +"));
    assert!(matches!(
        engine.reload(ReloadMode::HotSwap),
        ReloadOutcome::Error { .. }
    ));
    proj.write("src/App/Calc.fl", &CALC.replace("x * x + 1", "x * x + 3"));
    let (summary, runs) = counted(&mut engine, ReloadMode::HotSwap);
    assert_eq!(runs, 2, "{summary}");
    assert_eq!(
        tail(&summary, 2),
        [
            "#1 App.Cart.quote 21 = 889 : Int (rev 3)",
            "#2 App.Shop.fee 1 = 8 : Int (rev 3)",
        ]
    );
    assert_eq!(values(&listed(&mut engine)), fresh(&proj, &[QUOTE, FEE]));
}

#[test]
fn a_changed_type_or_a_removed_module_recalculates_every_watch() {
    let typed = "module App.Shop exposing (fee, Tag(..))\n\ntype Tag = Tag Int\n\nfee : Int -> Int\nlet fee x = x * 3 + 5\n";
    let (proj, mut engine) = shop("cover-types");
    add(&mut engine, QUOTE);
    add(&mut engine, FEE);

    proj.write("src/App/Shop.fl", typed);
    let (summary, runs) = counted(&mut engine, ReloadMode::HotSwap);
    assert_eq!(runs, 2, "{summary}");
    let reason = "a type, constructor, class, effect or service declaration of `App.Shop` changed";
    assert!(
        summary.contains(&format!("\nevery watch recalculated: {reason}\n#1 ")),
        "{summary}"
    );

    // an incompatible change keeps both until `:reload!`, which runs them
    proj.write("src/App/Shop.fl", &typed.replace("Tag Int", "Tag"));
    assert!(matches!(
        engine.reload(ReloadMode::HotSwap),
        ReloadOutcome::NeedsConfirmation { .. }
    ));
    let (summary, runs) = counted(&mut engine, ReloadMode::ForceFull);
    assert_eq!(runs, 2, "{summary}");
    assert_eq!(values(&listed(&mut engine)), fresh(&proj, &[QUOTE, FEE]));

    // `App.Shop.fee 1` no longer checks, so only `#1` gets to run
    fs::remove_file(proj.dir.join("src/App/Shop.fl")).expect("remove App.Shop");
    let (summary, runs) = counted(&mut engine, ReloadMode::ForceFull);
    assert_eq!(runs, 1, "{summary}");
    assert!(
        summary.contains("\nevery watch recalculated: `App.Shop` is no longer loaded\n"),
        "{summary}"
    );
    let listing = listed(&mut engine);
    assert_eq!(value_of(&listing[0]), fresh(&proj, &[QUOTE])[0]);
    assert!(listing[1].contains("(rev 3; rev 4 failed)"), "{listing:?}");
}

/// The calculations one and twenty watches cost for an edit their values
/// reach and for one they do not.
#[test]
fn execution_counts_follow_the_watches_an_edit_reaches() {
    for watches in [1, 20] {
        let (proj, mut engine) = shop(&format!("cover-count-{watches}"));
        for n in 0..watches {
            add(&mut engine, &format!("App.Shop.fee {n}"));
        }
        let started = Instant::now();
        proj.write("src/App/Calc.fl", &CALC.replace("x * x + 1", "x * x + 2"));
        let (_, independent) = counted(&mut engine, ReloadMode::HotSwap);
        let carried = started.elapsed();
        let started = Instant::now();
        proj.write("src/App/Shop.fl", &SHOP.replace("x * 3 + 5", "x * 3 + 6"));
        let (_, dependent) = counted(&mut engine, ReloadMode::HotSwap);
        let rerun = started.elapsed();
        eprintln!(
            "{watches} watches: independent edit {independent} runs in {carried:?}, \
             dependent edit {dependent} runs in {rerun:?}"
        );
        assert_eq!((independent, dependent), (0, watches));
    }
}
