//! Whether a watch's value still holds after an accepted reload: the
//! definitions its value reaches, and when that coverage is not complete.

use std::path::PathBuf;
use std::sync::Arc;

use super::project_reload::MemHost;
use super::{accept, shown};
use crate::iface::{Decl, Entity, Export, Interface, Namespace};
use crate::project::{Config, Project};
use crate::repl::WatchRefresh::{Carry, Rerun};
use crate::repl::{AttachedModuleSpec, ReloadPlan, Session, WatchCover, WatchRefresh};
use crate::source::SourceMap;
use crate::types::Type;

const CALC: &str = "\
module App.Calc exposing (price, Money(..))

type Money = Money Int

instance Show Money =
  let show m =
    match m with
    | Money n -> \"$\" ++ show n

price : Int -> Int
let price x = helper x * 2

helper : Int -> Int
let helper x = x * x + 1
";
const CART: &str = "module App.Cart exposing (quote)\n\nimport App.Calc\n\nquote : Int -> Int\nlet quote n = App.Calc.price n + 1\n";
const SHOP: &str = "module App.Shop exposing (fee)\n\nfee : Int -> Int\nlet fee x = x * 3 + 5\n";

const QUOTE: &str = "App.Cart.quote 2";
const FEE: &str = "App.Shop.fee 1";
const SHOWN: &str = "show (App.Calc.Money 3)";

fn path(module: &str) -> PathBuf {
    PathBuf::from(format!("/proj/src/App/{module}.fl"))
}

fn project() -> (MemHost, Session) {
    project_of(&[("Calc", CALC), ("Cart", CART), ("Shop", SHOP)])
}

fn project_of(modules: &[(&str, &str)]) -> (MemHost, Session) {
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
    for (module, text) in modules {
        host.set(path(module), *text);
    }
    let paths: Vec<PathBuf> = modules.iter().map(|(module, _)| path(module)).collect();
    let mut session = Session::with_project(project, sources, Arc::new(host.clone()), "vm");
    session
        .load_project_files(&paths)
        .unwrap_or_else(|d| panic!("project load failed: {}", shown(&d)));
    (host, session)
}

fn cover(session: &mut Session, expr: &str) -> WatchCover {
    let view = (session.check_view(expr, None)).unwrap_or_else(|d| panic!("{expr}: {}", shown(&d)));
    assert_eq!(session.watch_refusal(&view), None, "{expr}");
    session.watch_cover(&view, &mut session.revision_prints())
}

fn covers(session: &mut Session) -> [WatchCover; 3] {
    [QUOTE, FEE, SHOWN].map(|expr| cover(session, expr))
}

fn refresh(session: &Session, covers: &[WatchCover]) -> Vec<WatchRefresh> {
    let mut prints = session.revision_prints();
    (covers.iter())
        .map(|cover| session.watch_refresh(cover, &mut prints))
        .collect()
}

fn save(host: &MemHost, session: &mut Session, module: &str, text: &str) {
    host.set(path(module), text);
    match session.plan_reload() {
        ReloadPlan::HotSwap { compilation, .. } | ReloadPlan::Incompatible { compilation, .. } => {
            session.commit_loaded_compilation(&compilation);
        }
        _ => panic!("expected an accepted change"),
    }
}

fn uncertain(reason: &str) -> WatchRefresh {
    WatchRefresh::Uncertain(reason.to_owned())
}

#[test]
fn a_body_edit_reruns_only_the_watches_whose_value_reaches_it() {
    let (host, mut session) = project();
    let before = covers(&mut session);
    assert_eq!(refresh(&session, &before), [Carry, Carry, Carry]);

    // the private helper is reached through `App.Cart.quote` and `price`
    save(
        &host,
        &mut session,
        "Calc",
        &CALC.replace("x * x + 1", "x * x + 2"),
    );
    let after_helper = refresh(&session, &before);
    assert_eq!(after_helper, [Rerun, Carry, Carry]);

    // the instance the checker chose for `show` is reached as evidence; an
    // edit of it leaves the other definitions of its module carried
    let before = covers(&mut session);
    let euro = CALC
        .replace("x * x + 1", "x * x + 2")
        .replace("\"$\"", "\"€\"");
    save(&host, &mut session, "Calc", &euro);
    assert_eq!(refresh(&session, &before), [Carry, Carry, Rerun]);

    let before = covers(&mut session);
    save(
        &host,
        &mut session,
        "Shop",
        &SHOP.replace("x * 3 + 5", "x * 3 + 6"),
    );
    assert_eq!(refresh(&session, &before), [Carry, Rerun, Carry]);
}

#[test]
fn a_changed_type_declaration_recomputes_every_watch() {
    let (host, mut session) = project();
    let before = covers(&mut session);
    let wider = CALC
        .replace("Money Int\n", "Money Int | Free\n")
        .replace("show n\n", "show n\n    | Free -> \"free\"\n");
    save(&host, &mut session, "Calc", &wider);
    let reason = uncertain(
        "a type, constructor, class, effect or service declaration of `App.Calc` changed",
    );
    assert_eq!(
        refresh(&session, &before),
        [0, 1, 2].map(|_| reason.clone())
    );
}

#[test]
fn a_name_gained_by_a_module_or_the_session_recomputes_every_watch() {
    let (host, mut session) = project();
    let before = covers(&mut session);
    let more = format!("{SHOP}\nextra : Int\nlet extra = 1\n");
    save(&host, &mut session, "Shop", &more);
    let gained = uncertain("`App.Shop` gained or lost a name");
    assert_eq!(
        refresh(&session, &before),
        [0, 1, 2].map(|_| gained.clone())
    );

    let before = covers(&mut session);
    accept(&mut session, "let fee = 3");
    let shadowed = uncertain("a session phrase or import changed the names in scope");
    assert_eq!(
        refresh(&session, &before),
        [0, 1, 2].map(|_| shadowed.clone())
    );
}

/// `:reload!` opens a fresh session, which no longer loads a deleted module.
#[test]
fn a_removed_module_recomputes_every_watch() {
    let (_host, mut session) = project();
    let before = covers(&mut session);
    let (_host, fresh) = project_of(&[("Calc", CALC), ("Cart", CART)]);
    let gone = uncertain("`App.Shop` is no longer loaded");
    assert_eq!(refresh(&fresh, &before), [0, 1, 2].map(|_| gone.clone()));
    let (_host, same) = project();
    assert_eq!(refresh(&same, &before), [Carry, Carry, Carry]);
}

#[test]
fn a_value_reaching_a_module_attached_without_source_is_uncertain() {
    let export = Export {
        entity: Entity {
            module: "App.Remote".to_owned(),
            name: "answer".to_owned(),
            namespace: Namespace::Value,
        },
        decl: Decl::Let,
        parent: None,
        scheme: Some(Type::con("Prelude", "Int")),
        definition: None,
        blocked: None,
        at: None,
        #[cfg(not(target_arch = "wasm32"))]
        via: Vec::new(),
    };
    let interface = Interface {
        module: "App.Remote".to_owned(),
        exports: vec![export],
        ..Interface::default()
    };
    let mut session = Session::with_target("vm");
    session.seed_attached_modules(&[AttachedModuleSpec {
        name: "App.Remote".to_owned(),
        package: None,
        interface: interface.clone(),
        declarations: interface,
    }]);
    let attached = cover(&mut session, "App.Remote.answer + 1");
    assert_eq!(
        refresh(&session, &[attached]),
        [uncertain(
            "a watch reaches `App.Remote`, which is attached without source"
        )]
    );
}
