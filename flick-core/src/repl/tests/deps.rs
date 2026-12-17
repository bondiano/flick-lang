//! `:deps`, `:dependents` and `:impact` over a loaded project and the
//! committed phrases.

use std::path::PathBuf;
use std::sync::Arc;

use super::project_reload::MemHost;
use super::{accept, shown};
use crate::project::{Config, Project};
use crate::repl::{DependencyQuery, Session};
use crate::source::SourceMap;

const CALC: &str = "\
module App.Calc exposing (price, Money(..), twice)

type Money = Money Int

instance Show Money =
  let show m =
    match m with
    | Money n -> \"$\" ++ show (price n)

price : Int -> Int
let price x = helper x * 2

helper : Int -> Int
let helper x =
  let price = 3
  x + price

twice : (Int -> Int) -> Int -> Int
let twice f x = (fun y -> f (price y)) x
";

const CART: &str = "\
module App.Cart exposing (quote, render, describe, ping)

import App.Calc

quote : Int -> Int
let quote n = App.Calc.price n + 1

render : App.Calc.Money -> String
let render m = show m

describe : Show a => a -> String
let describe x = show x

rec {
  ping : Int -> Int
  let ping n = if n == 0 then 0 else pong (n - 1)

  pong : Int -> Int
  let pong n = if n == 0 then 1 else ping (n - 1)
}
";

const SHOP: &str = "\
module App.Shop exposing (price)

price : Int -> Int
let price x = x
";

fn project_session() -> Session {
    let host = MemHost::default();
    let mut sources = SourceMap::default();
    let config_file = sources.add("flick.toml", "");
    let project = Project {
        root: PathBuf::from("/proj"),
        config: Config {
            source_dir: "src".to_owned(),
            ..Config::default()
        },
        config_file,
        workspace: None,
    };
    let mut paths = Vec::new();
    for (path, text) in [("Calc", CALC), ("Cart", CART), ("Shop", SHOP)] {
        let path = PathBuf::from(format!("/proj/src/App/{path}.fl"));
        host.set(&path, text);
        paths.push(path);
    }
    let mut session = Session::with_project(project, sources, Arc::new(host), "vm");
    session
        .load_project_files(&paths)
        .unwrap_or_else(|d| panic!("project load failed: {}", shown(&d)));
    session
}

fn ask(session: &mut Session, query: DependencyQuery, name: &str) -> String {
    session
        .dependencies(query, name)
        .unwrap_or_else(|d| panic!("{} {name}: {}", query.command(), shown(&d)))
}

#[test]
fn direct_edges_both_ways_and_the_path_to_numbered_phrases() {
    let mut session = project_session();
    accept(&mut session, "App.Cart.quote 2");
    accept(&mut session, "let total = App.Cart.quote 3");
    accept(&mut session, "total + 1");
    let phrases = session.phrases.len();
    let revision = session.project_revision();

    let deps = ask(&mut session, DependencyQuery::Uses, "App.Cart.quote");
    assert_eq!(
        deps,
        "App.Cart.quote uses directly:\n  App.Calc.price  src/App/Calc.fl:11"
    );
    // the local `price` of `helper` is no use of `App.Calc.price`
    let users = ask(&mut session, DependencyQuery::UsedBy, "App.Calc.price");
    assert_eq!(
        users,
        "App.Calc.price is used directly by:
  instance Show Money (App.Calc)  src/App/Calc.fl:5
  App.Calc.twice                  src/App/Calc.fl:19
  App.Cart.quote                  src/App/Cart.fl:6
searched: 3 project modules and 3 committed phrases"
    );

    let impact = ask(&mut session, DependencyQuery::Impact, "App.Calc.price");
    assert_eq!(
        impact,
        "An edit of App.Calc.price reaches 4 definitions and 3 session phrases:
  instance Show Money (App.Calc) ← App.Calc.price
  App.Calc.twice ← App.Calc.price
  App.Cart.quote ← App.Calc.price
  App.Cart.render ← instance Show Money (App.Calc) ← App.Calc.price
  <repl:1> ← App.Cart.quote ← App.Calc.price
  <repl:2> ← App.Cart.quote ← App.Calc.price
  <repl:3> ← total <repl:2> ← App.Cart.quote ← App.Calc.price
searched: 3 project modules and 3 committed phrases"
    );
    // stable from one asking to the next, and nothing committed
    assert_eq!(
        ask(&mut session, DependencyQuery::Impact, "App.Calc.price"),
        impact
    );
    assert_eq!(session.phrases.len(), phrases);
    assert_eq!(session.project_revision(), revision);

    let users = ask(&mut session, DependencyQuery::UsedBy, "total");
    assert!(users.starts_with("total <repl:2> is used directly by:\n  <repl:3>  total + 1"));
    let deps = ask(&mut session, DependencyQuery::Uses, "total");
    assert!(
        deps.starts_with("total <repl:2> uses directly (the whole of <repl:2>):"),
        "{deps}"
    );
}

#[test]
fn colliding_and_shadowed_names_resolve_as_the_session_scope_does() {
    let mut session = project_session();
    let err = session
        .dependencies(DependencyQuery::UsedBy, "price")
        .expect_err("two modules expose `price`");
    assert!(
        shown(&err).contains("ask for one: `App.Calc.price`, `App.Shop.price`"),
        "{}",
        shown(&err)
    );

    accept(&mut session, "let price = 10");
    accept(&mut session, "price + 1");
    let users = ask(&mut session, DependencyQuery::UsedBy, "price");
    assert!(
        users.starts_with("price <repl:1> is used directly by:\n  <repl:2>  price + 1\n"),
        "{users}"
    );
    let users = ask(&mut session, DependencyQuery::UsedBy, "App.Shop.price");
    assert_eq!(
        users,
        "App.Shop.price is used directly by no definition or phrase.
searched: 3 project modules and 2 committed phrases"
    );

    let err = session
        .dependencies(DependencyQuery::Uses, "App.Calc.Money")
        .expect_err("a type is no value");
    assert!(shown(&err).contains("is not a value"), "{}", shown(&err));
    let err = session
        .dependencies(DependencyQuery::Uses, "App.Calc.nothing")
        .expect_err("no such value");
    assert!(shown(&err).contains("cannot find"), "{}", shown(&err));
}

#[test]
fn cycles_end_and_unknown_coverage_is_named() {
    let mut session = project_session();
    let impact = ask(&mut session, DependencyQuery::Impact, "App.Cart.ping");
    assert_eq!(
        impact,
        "An edit of App.Cart.ping reaches 1 definition and 0 session phrases:
  App.Cart.pong ← App.Cart.ping
searched: 3 project modules and 0 committed phrases"
    );

    // evidence a caller passes in is unknown, not missing
    let deps = ask(&mut session, DependencyQuery::Uses, "App.Cart.describe");
    assert_eq!(
        deps,
        "App.Cart.describe uses no other definition.
unknown: evidence for its class constraints: each caller chooses the instances"
    );
    let users = ask(&mut session, DependencyQuery::UsedBy, "show");
    assert!(
        users.contains("unknown: calls of the class method `show` name the instance"),
        "{users}"
    );
    assert!(
        users.contains("unknown: users inside package and built-in modules that are not loaded"),
        "{users}"
    );
    let deps = ask(&mut session, DependencyQuery::Uses, "show");
    assert!(deps.contains("not a loaded module"), "{deps}");
}
