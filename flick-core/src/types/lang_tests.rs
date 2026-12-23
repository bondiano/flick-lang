//! Tests of the role table: where roles are found, and what does not fit.

use std::collections::BTreeMap;

use super::{Lang, Table, may_declare, table};
use crate::diagnostics::Diagnostic;
use crate::iface::{self, Interface, Namespace};
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::{
    ForeignBackendSpec, Limits, Options, Thresholds, Type, Typing, Watched, builtins, check_typed,
};

/// A module is parsed for its lang items however the parser may read
/// the attribute, and not for an `@` of something else.
#[test]
fn a_lang_attribute_is_found_however_it_is_spaced() {
    for spelling in ["@lang owner", "@ lang owner", "@\tlang owner"] {
        let text =
            format!("module Fiber exposing (Owner)\n\n{spelling}\ntype Owner (s : Region)\n");
        let table = Table::of(&[("Fiber", &text)]);
        let found = table.find(Lang::Owner).map(|item| item.name.as_str());
        assert_eq!(found, Some("Owner"), "{spelling}");
    }
    assert!(may_declare("@"));
    assert!(!may_declare(
        "foreign f from \"@flick-lang/effect-ts\" \"f\""
    ));
    assert!(!may_declare("@language of the page"));
}

/// Without the `std` that declares `@lang owner`, as a host that hands
/// over no implicit package checks, a named `scope` is a diagnostic, not a
/// panic.
#[test]
fn a_named_scope_without_the_owner_of_std_is_a_diagnostic() {
    use crate::diagnostics::codes;
    use crate::source::SourceMap;
    use crate::types::{builtin_sources, builtins_of};
    // the built-in modules are checked once, with every lang item
    let _ = builtins_of(false);
    let sources: Vec<(&str, String)> = (builtin_sources().iter())
        .map(|(module, text)| (*module, text.replace("@lang owner", "")))
        .collect();
    let sources: Vec<(&str, &str)> = sources.iter().map(|(m, t)| (*m, t.as_str())).collect();
    let text = "module M exposing (f)\n\nf : Unit ->{} Int\nlet f () = scope s {\n  1\n}\n";
    let mut map = SourceMap::default();
    let file = map.add("M.fl".to_owned(), text);
    let said = super::with_table(Table::of(&sources), || crate::check(&map, file));
    let found: Vec<_> = (said.iter())
        .map(|d| (d.code, &text[d.span.expect("a span").range()]))
        .collect();
    assert_eq!(found, [(codes::T001, "s")], "{said:?}");
}

/// A service is Sync by its mark, read from the modules as the lang
/// items are: the standard library marks its own two.
#[test]
fn a_service_marked_sync_runs_at_once_and_a_reader_is_lent() {
    use crate::types::ty::{Row, Type, sync_rows};
    use crate::types::{Elem, builtin_sources, implicit_package_of};
    let marked: Vec<(&str, bool)> = (table().sync.iter())
        .map(|s| (s.label.as_str(), s.reader))
        .collect();
    assert!(
        marked.is_empty(),
        "no UI @sync services remain in built-in implicit packages: {marked:?}"
    );
    let text = "module Clock exposing (..)\n\n@sync\nservice Tick =\n  now : Unit ->{} Float\n\n@sync reader\nservice Peek =\n  see : Unit ->{} Float\n\nservice Late =\n  wait : Unit ->{} Float\n";
    let table = Table::of(&[("Clock", text)]);
    let found: Vec<(&str, bool)> = (table.sync.iter())
        .map(|s| (s.label.as_str(), s.reader))
        .collect();
    assert_eq!(found, [("Clock.Tick", false), ("Clock.Peek", true)]);
    // a closed row of marked services and no errors is a Sync stage
    let row = |labels: &[&str]| {
        Type::Row(Row {
            entries: (labels.iter())
                .map(|l| {
                    (
                        Elem::named(*l),
                        Type::con("Clock", l.rsplit('.').next().unwrap_or(l)),
                    )
                })
                .collect(),
            tail: None,
            ..Row::default()
        })
    };
    let none = Type::empty_row();
    let sources = (builtin_sources().iter())
        .map(|&(module, text)| (implicit_package_of(module), module, text))
        .chain([(None, "Clock", text)]);
    super::with_table(Table::provided(sources), || {
        assert!(sync_rows(&row(&["Clock.Tick"]), &none));
        assert!(sync_rows(&row(&["Clock.Tick", "Clock.Peek"]), &none));
        assert!(!sync_rows(&row(&["Clock.Late"]), &none));
        assert!(!sync_rows(&row(&["Clock.Tick", "Clock.Late"]), &none));
    });
    // without the mark the service is no Sync one
    assert!(!sync_rows(&row(&["Clock.Tick"]), &none));
}

/// Each lang item names one declaration of the built-in modules, by the
/// package that owns it.
#[test]
fn every_lang_item_is_declared() {
    let table = table();
    assert_eq!(table.problems, Vec::<String>::new());
    for &lang in Lang::ALL {
        let item = table.get(lang);
        assert!(!item.name.is_empty(), "{lang:?}");
        assert_eq!(item.package.as_deref(), lang.package(), "{lang:?}");
        assert_eq!(Lang::from_name(lang.name()), Some(lang));
    }
    assert_eq!(table.get(Lang::Some).name, "Some");
    assert_eq!(table.get(Lang::FlatMap).module, "Prelude");
    assert_eq!(table.get(Lang::Instances).name, "Instances");
}

/// A role counts once, and only from the package that owns it; what
/// does not fit is a problem of the table, not a panic.
#[test]
fn roles_out_of_place_are_problems_of_the_table() {
    let generic = "module Generic exposing (..)\n\n@lang generic\nclass Generic a rep\n\n@lang generic_sum\ntype Sum a b = Inl a | Inr b\n";
    let twice = "module Again exposing (..)\n\n@lang generic_sum\ntype Sum a b = Inl a | Inr b\n";
    let stray = "module Stray exposing (..)\n\n@lang stream\ntype Stream a = Stream a\n";
    let core = "module Prelude exposing (..)\n\n@lang unit\ntype Unit = Unit\n";
    let table = Table::provided([
        (Some("std"), "Generic", generic),
        (Some("std"), "Again", twice),
        (Some("std"), "Stray", stray),
        (None, "Prelude", core),
    ]);
    let has = |text: &str| table.problems.iter().any(|p| p.contains(text));
    assert!(
        has("`@lang generic_sum` is declared twice, in `Generic` and `Again`"),
        "{:?}",
        table.problems
    );
    assert!(has(
        "`Stray` of the package `std` declares `@lang stream`, a role of the package `stream`"
    ));
    assert!(has(
        "the package `std` declares `@lang generic` without `@lang generic_con`"
    ));
    assert!(has("the language declares no `@lang bool`"));
    assert!(!has("`@lang unit`"));
    // the first declaration stays, the stray one is none
    let sum = table.find(Lang::GenericSum).expect("the first one");
    assert_eq!(
        (sum.module.as_str(), sum.package.as_deref()),
        ("Generic", Some("std"))
    );
    assert!(table.find(Lang::Stream).is_none());
    // a role of the language from a package is out of place too
    let core_role = Table::provided([(Some("std"), "Prelude", core)]);
    assert!(core_role.find(Lang::Unit).is_none());
    assert!(core_role.problems[0].contains("a role of the language"));
}

#[test]
fn namespaced_sync_and_lang_attributes_are_ignored_and_stacked_variant_lang_is_found() {
    use crate::iface::Namespace;
    use crate::source::FileId;
    use crate::syntax::parse;

    let text = "module M exposing (..)\n\n@sync.reader\nservice NotSync =\n  ping : Unit ->{} Int\n\n@lang.owner\ntype FakeOwner = FakeOwner\n\ntype Opt a =\n  | @alias \"n\"\n    @lang none\n    MyNone\n  | @lang.some\n    MySome a\n";
    let table = Table::of(&[("M", text)]);
    assert!(table.sync.is_empty(), "{:?}", table.sync);
    assert_eq!(table.find(Lang::Owner), None);
    assert_eq!(table.find(Lang::Some), None);
    assert_eq!(
        table.find(Lang::None).map(|item| item.name.as_str()),
        Some("MyNone")
    );

    let parsed = parse(text, FileId::default());
    let found = super::declared(&parsed.tree, text);
    assert_eq!(
        found,
        vec![(
            Lang::None,
            Namespace::Constructor,
            Some("MyNone".to_owned()),
        )]
    );
}

/// Non-builtin user/package modules propagate `@sync` and `@sync reader`
/// through `Interface.tags`, enabling Sync stages and `for` comprehension
fn check_module_with_deps(
    name: &str,
    text: &str,
    deps: &BTreeMap<String, Interface>,
) -> (Interface, Typing, Vec<Diagnostic>) {
    let mut sources = SourceMap::default();
    let file = sources.add(format!("{name}.fl"), text);
    let parse = syntax::parse(text, file);
    assert!(
        parse.diagnostics.is_empty(),
        "{name}: {:?}",
        parse.diagnostics
    );
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = Module {
        name,
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |m: &str| deps.get(m).cloned();
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &lookup);
    let local = |m: &str| m == name;
    let options = Options {
        local: &local,
        limits: Limits::default(),
        no_let_assert: false,
        thresholds: Thresholds::default(),
        watched: Watched::none(),
        stages_by_class: false,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (checked, typing) = check_typed(&module, &lookup, builtins(), options, &mut interface);
    diagnostics.extend(checked);
    diagnostics.retain(|d| !d.unnecessary());
    (interface, typing, diagnostics)
}

/// reader lending across module boundaries and through re-export facades.
#[test]
fn non_builtin_sync_and_sync_reader_propagate_through_interfaces() {
    let provider_src = "\
module App.Clock exposing (Tick, Peek, Late)

@sync
service Tick =
  now : Unit ->{} Int

@sync reader
service Peek =
  see : Unit ->{} Int

service Late =
  wait : Unit ->{} Int
";
    let (provider_iface, _, diags) =
        check_module_with_deps("App.Clock", provider_src, &BTreeMap::new());
    assert!(diags.is_empty(), "provider: {diags:?}");
    assert_eq!(
        provider_iface.tags.get(iface::SYNC),
        Some(&vec![("Tick".to_owned(), Vec::new())])
    );
    assert_eq!(
        provider_iface.tags.get(iface::SYNC_READER),
        Some(&vec![("Peek".to_owned(), Vec::new())])
    );

    // Re-export facade forwards `@sync` and `@sync reader` tags to downstream importers.
    let facade_src = "\
module App.ClockFacade exposing (Tick, Peek)

import App.Clock exposing (Tick, Peek)
";
    let mut deps = BTreeMap::from([("App.Clock".to_owned(), provider_iface)]);
    let (facade_iface, _, diags) = check_module_with_deps("App.ClockFacade", facade_src, &deps);
    assert!(diags.is_empty(), "facade: {diags:?}");
    assert_eq!(
        facade_iface.tags.get(iface::SYNC),
        Some(&vec![("Tick".to_owned(), vec!["App.Clock".to_owned()])])
    );
    assert_eq!(
        facade_iface.tags.get(iface::SYNC_READER),
        Some(&vec![("Peek".to_owned(), vec!["App.Clock".to_owned()])])
    );
    deps.insert("App.ClockFacade".to_owned(), facade_iface);

    // Consumer uses imported `@sync` and `@sync reader` services across module boundary.
    let consumer_src = "\
module App.UseClock exposing (tick_now, peek_list, late_wait)

import App.Clock exposing (Late)
import App.ClockFacade exposing (Tick, Peek)

tick_now : Unit ->{Tick} Int
let tick_now () = Tick.now ()

peek_list : Unit ->{Peek} List Int
let peek_list () = [for n <- [1, 2] yield n + Peek.see ()]

late_wait : Unit ->{Late} Int
let late_wait () = Late.wait ()
";
    let (consumer_iface, typing, diags) =
        check_module_with_deps("App.UseClock", consumer_src, &deps);
    assert!(diags.is_empty(), "consumer: {diags:?}");

    let is_sync = |name: &str| {
        let scheme = consumer_iface
            .find(Namespace::Value, name)
            .and_then(|e| e.scheme.as_ref())
            .expect("exported scheme");
        match scheme {
            Type::Fun {
                effects: Some(e), ..
            } => e.sync,
            _ => panic!("expected effectful arrow for {name}: {scheme:?}"),
        }
    };
    assert!(is_sync("tick_now"), "external @sync service must be Sync");
    assert!(
        is_sync("peek_list"),
        "external @sync reader service must be Sync and lent to `[for …]`"
    );
    assert!(
        !is_sync("late_wait"),
        "ordinary external service must remain Runtime"
    );
    assert!(
        !typing.sync.is_empty(),
        "external @sync calls should be recorded as Sync calls"
    );
}
