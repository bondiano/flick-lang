//! A module of a project that declares `std` imports `Std.Prelude` without
//! writing it: completion and a plugin's names in scope offer what it brings,
//! and nothing of a package the project does not declare.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use super::CompletionKind;
use super::tests::Fixture;
use crate::diagnostics::Diagnostic;
use crate::project::config::{Config, Dependency, Source};
use crate::project::{self, Host, Project};
use crate::source::{SourceMap, Span};

/// Files in memory with a `std` of their own, which no checkout stands for.
struct Files(BTreeMap<PathBuf, String>);

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        (self.0.get(path))
            .map(|text| text.clone().into_bytes())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        let shown = path.strip_prefix("/p").unwrap_or(path);
        shown.display().to_string()
    }

    fn std_override(&self) -> Option<PathBuf> {
        None
    }
}

/// The analysis of `files` under `/p`, the last of them the root, in a
/// project that declares the `std` at `/p/std`.
fn fixture(files: &[(&str, &str)]) -> Fixture {
    analysis(files, true)
}

/// [`fixture`], declaring `std` or nothing.
fn analysis(files: &[(&str, &str)], declares_std: bool) -> Fixture {
    let host = Files(
        (files.iter())
            .map(|(path, text)| (Path::new("/p").join(path), (*text).to_owned()))
            .collect(),
    );
    let mut sources = SourceMap::default();
    let config_file = sources.add("flick.toml", "");
    let std = Dependency {
        name: "std".into(),
        source: Source::Path("std".into()),
        span: Span::new(config_file, 0, 0),
    };
    let project = Project {
        root: PathBuf::from("/p"),
        config_file,
        workspace: None,
        config: Config {
            dependencies: if declares_std { vec![std] } else { Vec::new() },
            ..Config::default()
        },
    };
    let root = Path::new("/p").join(files.last().expect("a file").0);
    let analysis = project::analyze(&host, &mut sources, Some(&project), &[root]);
    Fixture { analysis, sources }
}

const STD: &str = "schema-version = 1\n[package]\nname = \"std\"\nversion = \"0.3.0\"\n[project]\nkind = \"lib\"\n";

const PRELUDE: &str = "module Std.Prelude exposing (module Extra, greeting)

import Extra

/// What the prelude says.
greeting : String
let greeting = \"hi\"
";

const EXTRA: &str = "module Extra exposing (twice)

twice : Int -> Int
let twice n = n * 2
";

const MAIN: &str = "module App.Main exposing (value)

import String

value : Int
let value = Extra.twice (String.length greeting)
";

#[test]
fn completion_offers_what_std_prelude_brings() {
    let f = fixture(&[
        ("std/flick.toml", STD),
        ("std/src/Std/Prelude.fl", PRELUDE),
        ("std/src/Extra.fl", EXTRA),
        ("src/App/Main.fl", MAIN),
    ]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let main = f.file("App.Main");
    let at = f.at("App.Main", "Extra.twice", 0);
    let names: Vec<(String, CompletionKind)> = (ide.complete(main, at, false).into_iter())
        .map(|c| (c.label, c.kind))
        .collect();
    for wanted in [
        ("greeting".to_owned(), CompletionKind::Value),
        ("Extra".to_owned(), CompletionKind::Module),
    ] {
        assert!(names.contains(&wanted), "{wanted:?} in {names:?}");
    }
    let module = ide.analysis.modules.iter().find(|m| m.name == "App.Main");
    let scope = ide.in_scope(module.expect("the module is analyzed"));
    let values: Vec<&str> = scope.values.iter().map(|(name, _)| name.as_str()).collect();
    assert!(values.contains(&"greeting"), "{values:?}");
    assert!(values.contains(&"Extra.twice"), "{values:?}");
}

#[test]
fn completion_offers_no_module_of_an_undeclared_package() {
    let main = "module App.Main exposing (value)\n\nvalue : Int\nlet value = secon\n";
    for declares_std in [true, false] {
        let f = analysis(
            &[
                ("std/flick.toml", STD),
                ("std/src/Std/Prelude.fl", PRELUDE),
                ("std/src/Extra.fl", EXTRA),
                ("src/App/Main.fl", main),
            ],
            declares_std,
        );
        let ide = f.ide();
        let at = f.at("App.Main", "secon", 0) + 5;
        let offered: Vec<String> = (ide.complete(f.file("App.Main"), at, false).into_iter())
            .filter_map(|c| c.snippet)
            .collect();
        let seconds = offered.iter().any(|s| s == "Duration.seconds");
        assert_eq!(seconds, declares_std, "{offered:?}");
    }
}
