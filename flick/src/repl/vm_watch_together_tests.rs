//! A refresh checks and lowers every watch it recalculates together, once,
//! and still runs each in its own host, so a watch that no longer checks
//! fails alone (#2264).

use super::{CART, add, cart, listed, price_times, reload_summary};
use crate::repl::engine::{ReloadMode, ReloadOutcome, ReplEngine};

#[test]
fn a_dependent_save_checks_every_watch_once_and_runs_each() {
    let (proj, mut engine) = cart("pin-together");
    add(&mut engine, "App.Cart.total");
    add(&mut engine, "App.Cart.quote 1");
    add(&mut engine, "App.Calc.price 5");
    let (checks, runs) = (engine.watch.checks, engine.watch.runs);

    proj.write("src/App/Calc.fl", &price_times(3));
    let _ = reload_summary(&mut engine);
    assert_eq!(
        listed(&mut engine),
        [
            "#1 App.Cart.total = 63 : Int (rev 2)",
            "#2 App.Cart.quote 1 = 3 : Int (rev 2)",
            "#3 App.Calc.price 5 = 15 : Int (rev 2)",
        ]
    );
    assert_eq!(
        (engine.watch.checks - checks, engine.watch.runs - runs),
        (1, 3),
        "one check for the three watches, one run each"
    );
    engine.shutdown().expect("clean shutdown");
}

#[test]
fn a_watch_that_stops_checking_fails_alone_while_the_others_refresh() {
    let (proj, mut engine) = cart("pin-together-error");
    add(&mut engine, "App.Cart.total");
    add(&mut engine, "App.Cart.quote 1");
    add(&mut engine, "App.Calc.price 5");

    let renamed = CART
        .replace("(total, quote)", "(total, quoted)")
        .replace("quote : Int", "quoted : Int")
        .replace("let quote x", "let quoted x");
    proj.write("src/App/Cart.fl", &renamed);
    proj.write("src/App/Calc.fl", &price_times(3));
    // a removed definition takes `:reload!`
    let outcome = engine.reload(ReloadMode::ForceFull);
    assert!(
        matches!(outcome, ReloadOutcome::FullReloaded { .. }),
        "{outcome:?}"
    );
    let shown = listed(&mut engine);
    assert_eq!(shown[0], "#1 App.Cart.total = 63 : Int (rev 2)");
    assert!(
        shown[1].starts_with("#2 App.Cart.quote 1 = 2 : Int (rev 1; rev 2 failed)\n  "),
        "{}",
        shown[1]
    );
    assert!(shown[1].contains("quote"), "{}", shown[1]);
    assert_eq!(shown[2], "#3 App.Calc.price 5 = 15 : Int (rev 2)");
    engine.shutdown().expect("clean shutdown");
}
