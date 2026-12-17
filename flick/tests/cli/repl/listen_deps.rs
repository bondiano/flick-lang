//! CLI acceptance test for `:deps`, `:dependents` and `:impact` (`#1527`)
//! over `flick repl --listen stdio`: the edges of a project definition, the
//! path from it to numbered phrases, and nothing in the session, the VM or
//! on disk changed by asking.

use std::fs;

use serde_json::json;

use super::listen_check::Repl;

const CALC: &str = "\
module App.Calc exposing (price, Money(..))

type Money = Money Int

instance Show Money =
  let show m =
    match m with
    | Money n -> \"€\" ++ show (price n)

/// Цена: the price.
price : Int -> Int
let price x =
  let price = 2
  x * price
";

const CART: &str = "\
module App.Cart exposing (quote, render)

import App.Calc

quote : Int -> Int
let quote n = App.Calc.price n + 1

render : Int -> String
let render n = show (App.Calc.Money n)
";

fn inspect(repl: &mut Repl, kind: &str, target: &str) -> String {
    let (resp, notes) = repl.call("inspect", &json!({ "kind": kind, "target": target }));
    assert!(notes.is_empty(), "a query notifies no one: {notes:?}");
    assert_eq!(resp["result"]["ok"], true, "{resp}");
    resp["result"]["output"]
        .as_str()
        .expect("output")
        .to_owned()
}

#[test]
fn dependency_queries_follow_a_project_edit_into_phrases_and_change_nothing() {
    let (dir, child, mut repl) =
        Repl::start("deps", &[("App/Calc.fl", CALC), ("App/Cart.fl", CART)]);
    assert_eq!(repl.eval("App.Cart.quote 2"), "5 : Int");
    repl.eval("let total = App.Cart.render 3");
    assert_eq!(repl.eval("total"), "\"€6\" : String");
    let history = repl.history_len();

    let deps = inspect(&mut repl, "deps", "App.Cart.quote");
    assert!(
        deps.starts_with("App.Cart.quote uses directly:\n  App.Calc.price  "),
        "{deps}"
    );
    assert!(deps.contains("App/Calc.fl:12"), "{deps}");

    // both directions of the edge; the local `price` inside `price` is none
    let users = inspect(&mut repl, ":dependents", "App.Calc.price");
    let listed: Vec<&str> = users.lines().map(str::trim_start).collect();
    assert!(
        listed[0] == "App.Calc.price is used directly by:",
        "{users}"
    );
    assert!(
        listed[1].starts_with("instance Show Money (App.Calc)  "),
        "{users}"
    );
    assert!(listed[2].starts_with("App.Cart.quote  "), "{users}");
    assert!(listed[3].starts_with("searched: "), "{users}");

    let impact = inspect(&mut repl, "impact", "App.Calc.price");
    for path in [
        "App.Cart.render ← instance Show Money (App.Calc) ← App.Calc.price",
        "<repl:1> ← App.Cart.quote ← App.Calc.price",
        "<repl:2> ← App.Cart.render ← instance Show Money (App.Calc) ← App.Calc.price",
        "<repl:3> ← total <repl:2> ← App.Cart.render ← instance Show Money (App.Calc) ← \
         App.Calc.price",
    ] {
        assert!(
            impact.contains(&format!("\n  {path}\n")),
            "{path}\n{impact}"
        );
    }
    assert!(
        impact
            .starts_with("An edit of App.Calc.price reaches 3 definitions and 3 session phrases:"),
        "{impact}"
    );

    // a package's own users are unknown, which is not the same as none
    let users = inspect(&mut repl, "dependents", "List.length");
    assert!(
        users.contains("unknown: users inside package and built-in modules that are not loaded"),
        "{users}"
    );
    let (resp, _) = repl.call(
        "inspect",
        &json!({ "kind": "deps", "target": "no_such_value" }),
    );
    assert_eq!(resp["result"]["ok"], false, "{resp}");

    // nothing committed, ran or rewritten
    assert_eq!(repl.history_len(), history);
    assert_eq!(repl.eval("it"), "\"€6\" : String");
    assert_eq!(repl.eval("App.Cart.quote 2"), "5 : Int");
    let calc = fs::read_to_string(dir.join("src/App/Calc.fl")).expect("read Calc.fl");
    let cart = fs::read_to_string(dir.join("src/App/Cart.fl")).expect("read Cart.fl");
    assert_eq!((calc.as_str(), cart.as_str()), (CALC, CART));

    repl.stop(child);
    let _ = fs::remove_dir_all(&dir);
}
