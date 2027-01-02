//! The functions a comparison selects from two revisions of one project, and
//! where each stands before anything is proved.

use std::path::PathBuf;

use super::definitions::{contracted, main_with};
use super::{INSTALLED, host, library};
use crate::project::comparison::{Function, Revision, Standing, functions};
use crate::project::{Definitions, TargetOverride, definitions};
use crate::source::SourceMap;
use Standing::{Added, Affected, DependencyNotIsolated, NoLongerExposed, Removed, Unchanged};

mod clauses;
mod host_files;
mod identity;
mod outcome;
mod own;
mod replay;

pub(super) type Files<'a> = &'a [(&'a str, &'a str)];

/// Those of Flick: a file of the host is no source.
fn paths(files: Files) -> Vec<PathBuf> {
    let paths = (files.iter()).map(|(path, _)| PathBuf::from(format!("/p/src/{path}")));
    let source = |path: &PathBuf| path.extension().is_some_and(|e| e == "fl");
    paths.filter(source).collect()
}

/// What `files`, by their path in the source root, define.
pub(super) fn defined(files: Files) -> Definitions {
    defined_for(files, &[], None)
}

/// With a package of the target's package manager when it has `installed` files.
fn defined_for(files: Files, installed: Files, target: Option<&TargetOverride>) -> Definitions {
    let host = host("");
    for (path, text) in files {
        host.write(&format!("/p/src/{path}"), text);
    }
    for (path, text) in installed {
        host.write(&format!("/p/{INSTALLED}/{path}"), text);
    }
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let (found, defined) = definitions(&host, &mut sources, Some(&project), &paths(files), target);
    defined.unwrap_or_else(|| panic!("{found:?}"))
}

fn named(found: Vec<Function>) -> Vec<(String, Standing)> {
    let named = |f: Function| (format!("{}.{}", f.module, f.name), f.standing);
    found.into_iter().map(named).collect()
}

/// Every function of `old` and `new`.
fn compared(old: Files, new: Files) -> Vec<(String, Standing)> {
    let (from, to) = (defined(old), defined(new));
    let baseline = Revision {
        definitions: Some(&from),
        selected: &paths(old),
    };
    let candidate = Revision {
        definitions: Some(&to),
        selected: &paths(new),
    };
    named(functions(baseline, candidate, true))
}

/// The one function that `old` or `new` exposes.
fn standing(old: Files, new: Files) -> Standing {
    let found = compared(old, new);
    let [(_, standing)] = found[..] else {
        panic!("{found:?}");
    };
    standing
}

fn listed(expected: &[(&str, Standing)]) -> Vec<(String, Standing)> {
    let owned = |(name, standing): &(&str, Standing)| ((*name).to_owned(), *standing);
    expected.iter().map(owned).collect()
}

fn function(name: &str, body: &str) -> String {
    format!("{name} : Int -> Int\nlet {name} n = {body}\n\n")
}

pub(super) const MAIN: &str = "App/Main.fl";
pub(super) const LOW: &str = "App/Low.fl";

#[test]
fn a_function_is_paired_by_its_module_and_name_alone() {
    let [kept, dropped, earlier, later, fresh] =
        ["kept", "dropped", "earlier", "later", "fresh"].map(|name| function(name, "n + 1"));
    let old = main_with(
        "kept, dropped, earlier",
        &[&*kept, &dropped, &earlier].concat(),
    );
    let new = main_with("kept, fresh, later", &[&*fresh, &later, &kept].concat());
    let gone = format!(
        "module App.Gone exposing (all)\n\n{}",
        function("all", "n + 1")
    );
    let moved = gone.replace("App.Gone", "App.Moved");
    assert_eq!(
        compared(
            &[(MAIN, &old), ("App/Gone.fl", &gone)],
            &[(MAIN, &new), ("App/Moved.fl", &moved)]
        ),
        listed(&[
            ("App.Gone.all", Removed),
            ("App.Main.dropped", Removed),
            ("App.Main.earlier", Removed),
            ("App.Main.fresh", Added),
            ("App.Main.kept", Unchanged),
            ("App.Main.later", Added),
            ("App.Moved.all", Added),
        ])
    );
}

#[test]
fn a_function_the_baseline_offered_or_gave_a_contract_keeps_its_line() {
    let promise = ["ensure (fun r -> r == n + n + 1)"];
    let of = |exposed: &str, checked: &str| {
        let hidden = function("hidden", "n + n + 1");
        let uses = "uses : Int -> Int\nlet uses n = hidden n + checked n + helper n\n\n";
        let helper = function("helper", "n + n + 1");
        main_with(exposed, &[&*hidden, checked, &helper, uses].concat())
    };
    let old = of(
        "uses, hidden",
        &contracted("checked", &promise, "n + n + 1"),
    );
    let new = of("uses", &function("checked", "n + n + 1"));
    assert_eq!(
        compared(&[(MAIN, &old)], &[(MAIN, &new)]),
        listed(&[
            ("App.Main.checked", Affected),
            ("App.Main.hidden", NoLongerExposed),
            ("App.Main.uses", Affected),
        ])
    );
    // the other way round nothing is lost
    assert_eq!(
        compared(&[(MAIN, &new)], &[(MAIN, &old)]),
        listed(&[
            ("App.Main.checked", Affected),
            ("App.Main.hidden", Unchanged),
            ("App.Main.uses", Affected),
        ])
    );
}

#[test]
fn a_constant_and_a_function_of_the_host_are_compared_too() {
    let of = |limit: &str, now: &str| {
        let host = format!("now : Unit -> Int\nforeign pure now from inline \"() => {now}\"\n");
        main_with(
            "limit, now",
            &format!("limit : Int\nlet limit = {limit}\n\n{host}"),
        )
    };
    let compared = |new: &str| compared(&[(MAIN, &of("1", "1"))], &[(MAIN, new)]);
    let both = |limit, now| listed(&[("App.Main.limit", limit), ("App.Main.now", now)]);
    assert_eq!(compared(&of("1", "1")), both(Unchanged, Unchanged));
    assert_eq!(compared(&of("2", "1")), both(Affected, Unchanged));
    assert_eq!(compared(&of("1", "2")), both(Unchanged, Affected));
}

#[test]
fn an_inline_module_has_functions_of_its_own_name() {
    let inner = |clause: &str, step: &str| {
        let fee = contracted("fee", &[clause], &format!("n + {step}")).replace('\n', "\n  ");
        let total = "total : Int -> Int\nlet total n = Rates.fee n + 1\n";
        main_with(
            "total",
            &format!("module Rates exposing (fee) =\n  {fee}\n{total}"),
        )
    };
    let old = inner("ensure (fun r -> r == n + 1)", "1");
    assert_eq!(
        compared(
            &[(MAIN, &old)],
            &[(MAIN, &inner("ensure (fun r -> r == n + 2)", "2"))]
        ),
        listed(&[
            ("App.Main.total", Affected),
            ("App.Main.Rates.fee", Affected)
        ])
    );
    // the same text in a file of its own is the same function, not the same code
    let fee = contracted("fee", &["ensure (fun r -> r == n + 1)"], "n + 1");
    let own = format!("module App.Main.Rates exposing (fee)\n\n{fee}");
    let total = main_with(
        "total",
        "import App.Main.Rates as Rates\n\ntotal : Int -> Int\nlet total n = Rates.fee n + 1\n",
    );
    assert_eq!(
        compared(
            &[(MAIN, &old)],
            &[(MAIN, &total), ("App/Main/Rates.fl", &own)]
        ),
        listed(&[
            ("App.Main.total", Affected),
            ("App.Main.Rates.fee", Affected)
        ])
    );
}

#[test]
fn a_function_a_module_passes_on_is_one_of_its_own() {
    let low = "module App.Low exposing (f)\n\nf : Int -> Int\nlet f n = n + 1\n";
    let changed = low.replace("+ 1", "+ 2");
    let passes = main_with("f", "import App.Low exposing (f)\n");
    let own = main_with("f", &function("f", "n + 1"));
    assert_eq!(
        compared(
            &[(MAIN, &passes), (LOW, low)],
            &[(MAIN, &passes), (LOW, &changed)]
        ),
        listed(&[("App.Low.f", Affected), ("App.Main.f", Affected)])
    );
    assert_eq!(
        compared(&[(MAIN, &own)], &[(MAIN, &passes), (LOW, low)]),
        listed(&[("App.Low.f", Added), ("App.Main.f", Affected)])
    );
}

#[test]
fn a_module_with_parameters_is_compared_with_what_applies_it() {
    let contracts = "module App.Contracts exposing (Source, Answer)\n\n\
         type module Source =\n  value : Int\n\n\
         type module Answer =\n  answer : Int -> Int\n";
    let one = |value: &str| {
        format!("module App.One exposing (value)\n\nvalue : Int\nlet value = {value}\n")
    };
    let make = |step: &str| {
        format!(
            "module App.Make(S : App.Contracts.Source) : App.Contracts.Answer\n\n\
             import App.Contracts\nimport App.Low exposing (f)\n\n\
             answer : Int -> Int\nlet answer n = f S.value + n + {step}\n"
        )
    };
    let low = |step: &str| format!("module App.Low exposing (f)\n\n{}", function("f", step));
    let main = main_with(
        "Chosen",
        "import App.Make\nimport App.One\n\nmodule Chosen = App.Make(App.One)\n",
    );
    let (base, body, deep) = (one("1"), make("1"), low("n + 1"));
    let with = |one: &str, make: &str, low: &str| {
        compared(
            &[
                (MAIN, &main),
                (LOW, &deep),
                ("App/Contracts.fl", contracts),
                ("App/Make.fl", &body),
                ("App/One.fl", &base),
            ],
            &[
                (MAIN, &main),
                (LOW, low),
                ("App/Contracts.fl", contracts),
                ("App/Make.fl", make),
                ("App/One.fl", one),
            ],
        )
    };
    let expected = |f, chosen, make, value| {
        listed(&[
            ("App.Low.f", f),
            ("App.Main.Chosen.answer", chosen),
            ("App.Make.answer", make),
            ("App.One.value", value),
        ])
    };
    let same = expected(Unchanged, Unchanged, Unchanged, Unchanged);
    assert_eq!(with(&base, &body, &deep), same);
    let argument = expected(Unchanged, Affected, Unchanged, Affected);
    assert_eq!(with(&one("2"), &body, &deep), argument);
    let template = expected(Unchanged, Affected, Affected, Unchanged);
    assert_eq!(with(&base, &make("2"), &deep), template);
    let helper = expected(Affected, Affected, Affected, Unchanged);
    assert_eq!(with(&base, &body, &low("n + 2")), helper);
}

#[test]
fn a_path_selects_a_module_in_either_revision() {
    let main = main_with("f", &function("f", "n + 1"));
    let edited = main_with("f", &function("f", "n + 2"));
    let gone = format!("module App.Gone exposing (g)\n\n{}", function("g", "n + 1"));
    let old = defined(&[(MAIN, &main), ("App/Gone.fl", &gone)]);
    let new = defined(&[(MAIN, &edited)]);
    let select = |old_paths: Files, new_paths: Files| {
        let baseline = Revision {
            definitions: Some(&old),
            selected: &paths(old_paths),
        };
        let candidate = Revision {
            definitions: Some(&new),
            selected: &paths(new_paths),
        };
        named(functions(baseline, candidate, true))
    };
    let removed = listed(&[("App.Gone.g", Removed)]);
    assert_eq!(select(&[("App/Gone.fl", "")], &[]), removed);
    let affected = listed(&[("App.Main.f", Affected)]);
    assert_eq!(select(&[(MAIN, "")], &[]), affected);
    assert_eq!(select(&[], &[(MAIN, "")]), affected);
    assert_eq!(select(&[], &[]), []);
}

#[test]
fn a_broken_revision_leaves_a_line_of_each_function_of_the_other() {
    let main = main_with(
        "f",
        &format!("{}{}", function("f", "g n + 1"), function("g", "n + n + 1")),
    );
    let defined = defined(&[(MAIN, &main)]);
    let selected = paths(&[(MAIN, "")]);
    let revision = |definitions| Revision {
        definitions,
        selected: &selected,
    };
    let (whole, broken) = (revision(Some(&defined)), revision(None));
    let only = |standing| listed(&[("App.Main.f", standing)]);
    assert_eq!(
        named(functions(broken, whole, true)),
        only(Standing::BaselineBroken)
    );
    assert_eq!(
        named(functions(whole, broken, true)),
        only(Standing::CandidateBroken)
    );
    assert_eq!(functions(broken, broken, true), []);
}

#[test]
fn code_of_an_installed_package_is_only_that_of_the_working_tree() {
    let kit = "module Kit exposing (Unit(..), step)\n\n\
         type Unit = Unit\n\nstep : Int -> Int\nlet step n = n + 1\n";
    let main = main_with(
        "deep, ours, typed",
        &[
            "import Kit exposing (Unit(..))\n\n",
            &function("near", "Kit.step n + 1"),
            &function("deep", "near n + 1"),
            &function("ours", "n + 1"),
            "typed : Kit.Unit -> Int\nlet typed _ = 1\n",
        ]
        .concat(),
    );
    let files = [(MAIN, &*main)];
    let [old, new] = [(); 2].map(|()| defined_for(&files, &[("Kit.fl", kit)], None));
    let selected = paths(&files);
    let revision = |definitions| Revision {
        definitions: Some(definitions),
        selected: &selected,
    };
    let compared = |isolated| named(functions(revision(&old), revision(&new), isolated));
    let all = |of_the_package| {
        listed(&[
            ("App.Main.deep", of_the_package),
            ("App.Main.ours", Unchanged),
            ("App.Main.typed", of_the_package),
        ])
    };
    assert_eq!(compared(true), all(Unchanged));
    assert_eq!(compared(false), all(DependencyNotIsolated));
}
