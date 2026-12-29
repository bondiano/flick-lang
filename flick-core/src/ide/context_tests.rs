//! The context query on small projects: what a summary keeps and leaves
//! out, how rows read, and that an error is never shown as purity.

use super::context::{
    ContextOptions, Declaration, EffectRow, Graph, Miss, ModuleContext, NameKind, Standing,
};
use super::tests::{Fixture, fixture_of};
use crate::diagnostics::Severity;

const STORE: &str = "module App.Store exposing (Users, Mail, User, Timeout(..), load, plain)

import List

type error Timeout = Timeout

/// Who gets a message.
type alias User = { id : Int; email : String }

service Users =
  find : Int ->{; Timeout} User

service Mail =
  send : String ->{} Unit

load : List Int ->{Users; Timeout} (List User)
let load ids = List.map Users.find ids

plain : Int -> Int
let plain n = n + 1
";

const CHECKOUT: &str = "module App.Checkout exposing (preview, dispatch)

import List
import App.Store exposing (Users, Mail, User, Timeout, load, plain)

preview : List Int ->{Users; Timeout} (List String)
let preview ids = List.map .email (load ids)

dispatch : List Int ->{Users, Mail; Timeout} (List String)
let dispatch ids =
  let emails = preview ids
  notify emails
  emails

let notify = List.each Mail.send _

let count n = plain (List.length n)
";

const ALL: ContextOptions<'static> = ContextOptions {
    symbol: None,
    depth: 0,
    limit: 40,
};

/// A project the compiler accepts.
fn sound(files: &[(&str, &str)]) -> Fixture {
    let f = fixture_of(files);
    let errors: Vec<_> = (f.analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, &d.message))
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    f
}

fn ask(f: &Fixture, module: &str, options: ContextOptions<'_>) -> Result<ModuleContext, Miss> {
    let ide = f.ide();
    let m = ide.project_module(module)?;
    ide.context(&Graph::of(&ide), m, options)
}

fn symbol(name: &str) -> ContextOptions<'_> {
    ContextOptions {
        symbol: Some(name),
        depth: 1,
        limit: 40,
    }
}

fn found<'a>(context: &'a ModuleContext, name: &str) -> &'a Declaration {
    (context.declarations.iter().chain(&context.dependencies))
        .find(|d| d.reference.name == name)
        .unwrap_or_else(|| panic!("no `{name}` in {context:#?}"))
}

fn known(services: &[&str], errors: &[&str]) -> EffectRow {
    let owned = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect();
    EffectRow::Known {
        services: owned(services),
        errors: owned(errors),
        open: Vec::new(),
    }
}

fn names(d: &Declaration) -> Vec<String> {
    (d.uses.iter())
        .map(|u| format!("{}.{}", u.module, u.name))
        .collect()
}

#[test]
fn a_module_shows_signatures_rows_and_direct_uses_without_bodies() {
    let f = sound(&[
        ("src/App/Store.fl", STORE),
        ("src/App/Checkout.fl", CHECKOUT),
    ]);
    let context = ask(&f, "App.Checkout", ALL).expect("the module");
    assert!(!context.partial, "{context:#?}");
    assert_eq!(context.path, "src/App/Checkout.fl");
    let shown: Vec<_> = (context.declarations.iter())
        .map(|d| d.signature.as_deref().expect("a signature"))
        .collect();
    assert_eq!(
        shown,
        [
            "preview : List Int ->{Users; Timeout} (List String)",
            "dispatch : List Int ->{Users, Mail; Timeout} (List String)",
            "notify : List String ->{Mail} Unit",
            "count : forall (affine a). List a -> Int",
        ]
    );
    let dispatch = found(&context, "dispatch");
    assert_eq!(
        dispatch.effects,
        Some(known(
            &["App.Store.Mail", "App.Store.Users"],
            &["App.Store.Timeout"]
        ))
    );
    assert!(dispatch.exposed && dispatch.annotated);
    let place = dispatch.place.as_ref().expect("a place");
    assert_eq!((place.line, place.column), (10, 5));
    // an effect the checker inferred, of a definition no one imports
    let notify = found(&context, "notify");
    assert_eq!(notify.effects, Some(known(&["App.Store.Mail"], &[])));
    assert!(!notify.exposed && !notify.annotated);
    assert_eq!(names(notify), ["App.Store.Mail.send", "List.each"]);
    assert_eq!(found(&context, "count").effects, Some(EffectRow::Pure));
    assert!(context.dependencies.is_empty());
}

#[test]
fn a_symbol_brings_what_it_uses_and_nothing_else() {
    let f = sound(&[
        ("src/App/Store.fl", STORE),
        ("src/App/Checkout.fl", CHECKOUT),
    ]);
    let context = ask(&f, "App.Checkout", symbol("dispatch")).expect("the symbol");
    assert_eq!(context.declarations.len(), 1);
    let shown: Vec<_> = (context.dependencies.iter())
        .map(|d| (d.reference.module.as_str(), d.reference.name.as_str()))
        .collect();
    assert_eq!(
        shown,
        [
            ("App.Checkout", "notify"),
            ("App.Checkout", "preview"),
            ("App.Store", "Mail"),
            ("App.Store", "Timeout"),
            ("App.Store", "Users"),
        ]
    );
    let two = ContextOptions {
        depth: 2,
        ..symbol("App.Checkout.dispatch")
    };
    let context = ask(&f, "Checkout", two).expect("the qualified symbol");
    let user = found(&context, "User");
    assert_eq!(
        user.signature.as_deref(),
        Some("type alias User = { id : Int; email : String }")
    );
    let send = found(&context, "Mail.send");
    assert_eq!(send.reference.kind, NameKind::Operation);
    assert_eq!(send.effects, Some(known(&["App.Store.Mail"], &[])));
}

#[test]
fn a_limit_keeps_the_order_and_counts_what_it_leaves_out() {
    let f = sound(&[
        ("src/App/Store.fl", STORE),
        ("src/App/Checkout.fl", CHECKOUT),
    ]);
    let full = ask(&f, "App.Checkout", symbol("dispatch")).expect("full");
    let options = ContextOptions {
        limit: 2,
        ..symbol("dispatch")
    };
    let cut = ask(&f, "App.Checkout", options).expect("cut");
    assert_eq!(
        cut.dependencies
            .iter()
            .map(|d| &d.reference)
            .collect::<Vec<_>>(),
        full.dependencies[..2]
            .iter()
            .map(|d| &d.reference)
            .collect::<Vec<_>>()
    );
    assert_eq!(cut.omitted_dependencies, full.dependencies.len() - 2);
    assert_eq!(cut.declarations[0].uses.len(), 2);
    assert_eq!(
        cut.declarations[0].omitted_uses,
        full.declarations[0].uses.len() - 2
    );
}

#[test]
fn mutual_recursion_ends() {
    let f = sound(&[(
        "src/App/Loop.fl",
        "module App.Loop exposing (even)

even : Int -> Bool
let even n = if n == 0 then true else odd (n - 1)

let odd n = if n == 0 then false else even (n - 1)
",
    )]);
    let options = ContextOptions {
        depth: 9,
        ..symbol("even")
    };
    let context = ask(&f, "App.Loop", options).expect("the symbol");
    assert_eq!(context.dependencies.len(), 1);
    assert_eq!(names(found(&context, "odd")), ["App.Loop.even"]);
    assert_eq!(
        found(&context, "even").signature.as_deref(),
        Some("even : Int -> Bool")
    );
}

#[test]
fn a_provided_service_and_a_handled_error_leave_the_row() {
    let f = sound(&[
        ("src/App/Store.fl", STORE),
        (
            "src/App/Local.fl",
            "module App.Local exposing (quiet, local)

import App.Store exposing (Users, User, Timeout(..), load)

quiet : List Int ->{Users} (List User)
let quiet ids = load ids catch | Timeout -> []

local : List Int ->{; Timeout} (List User)
let local ids =
  provide Users ({ find = fun id -> { id; email = \"a\" } }) { load ids }
",
        ),
    ]);
    let context = ask(&f, "App.Local", ALL).expect("the module");
    assert!(!context.partial, "{context:#?}");
    let quiet = found(&context, "quiet");
    assert_eq!(quiet.effects, Some(known(&["App.Store.Users"], &[])));
    let local = found(&context, "local");
    assert_eq!(local.effects, Some(known(&[], &["App.Store.Timeout"])));
}

#[test]
fn an_open_row_stays_open() {
    let f = sound(&[(
        "src/App/Open.fl",
        "module App.Open exposing (twice)

twice : (Int ->{r; e} Int) -> Int ->{r; e} Int
let twice f x = f (f x)
",
    )]);
    let context = ask(&f, "App.Open", ALL).expect("the module");
    assert_eq!(
        found(&context, "twice").effects,
        Some(EffectRow::Known {
            services: Vec::new(),
            errors: Vec::new(),
            open: vec!["e".to_owned(), "r".to_owned()],
        })
    );
}

#[test]
fn an_operation_two_services_declare_is_ambiguous() {
    let f = sound(&[(
        "src/App/Two.fl",
        "module App.Two exposing (Log, Mail)

service Log =
  send : String ->{} Unit

service Mail =
  send : String ->{} Unit
",
    )]);
    assert_eq!(
        ask(&f, "App.Two", symbol("send")),
        Err(Miss::Ambiguous(vec![
            "App.Two.Log.send".to_owned(),
            "App.Two.Mail.send".to_owned(),
        ]))
    );
    let context = ask(&f, "App.Two", symbol("App.Two.Log.send")).expect("a candidate");
    assert_eq!(context.declarations[0].reference.name, "Log.send");
    assert_eq!(
        ask(&f, "App.Two", symbol("Lag")),
        Err(Miss::Unknown(vec!["Log".to_owned()]))
    );
}

#[test]
fn a_module_name_two_modules_end_with_is_ambiguous() {
    let f = sound(&[
        (
            "src/App/Admin/User.fl",
            "module App.Admin.User exposing (a)\n\nlet a = 1\n",
        ),
        (
            "src/App/User.fl",
            "module App.User exposing (b)\n\nimport App.Admin.User as Admin\n\nlet b = Admin.a\n",
        ),
    ]);
    let ide = f.ide();
    let miss = ide.project_module("User").map(|m| m.name.clone());
    assert_eq!(
        miss,
        Err(Miss::Ambiguous(vec![
            "App.Admin.User".to_owned(),
            "App.User".to_owned(),
        ]))
    );
    let miss = ide.project_module("Usre").map(|m| m.name.clone());
    assert_eq!(
        miss,
        Err(Miss::Unknown(vec![
            "App.Admin.User".to_owned(),
            "App.User".to_owned(),
        ]))
    );
}

#[test]
fn an_error_makes_what_is_inferred_through_it_unknown_rather_than_pure() {
    let f = fixture_of(&[(
        "src/App/Edit.fl",
        "module App.Edit exposing (written)

let helper n = missing n

let top n = helper n

written : Int -> Int
let written n = helper n

let apart n = n + 1
",
    )]);
    let context = ask(&f, "App.Edit", ALL).expect("the module");
    assert!(context.partial);
    for name in ["helper", "top"] {
        let d = found(&context, name);
        assert_eq!(d.standing, Standing::Unknown, "{d:#?}");
        assert_eq!(d.effects, Some(EffectRow::Unknown), "{d:#?}");
    }
    let annotated = found(&context, "written");
    assert_eq!(annotated.standing, Standing::Unconfirmed);
    assert_eq!(annotated.effects, Some(EffectRow::Pure));
    let apart = found(&context, "apart");
    assert_eq!(apart.standing, Standing::Checked);
    assert_eq!(apart.effects, Some(EffectRow::Pure));
}

#[test]
fn an_unfinished_module_leaves_its_importers_unknown() {
    let f = fixture_of(&[
        (
            "src/App/Broken.fl",
            "module App.Broken exposing (step)\n\n) (\n\nlet step n = n + 1\n",
        ),
        (
            "src/App/User.fl",
            "module App.User exposing (go)\n\nimport App.Broken exposing (step)\n\nlet go n = step n\n",
        ),
    ]);
    let context = ask(&f, "App.User", ALL).expect("the module");
    assert!(context.partial, "{context:#?}");
    assert_eq!(found(&context, "go").standing, Standing::Unknown);
}
