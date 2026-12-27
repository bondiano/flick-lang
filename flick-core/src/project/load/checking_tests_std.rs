//! A project that declares `std` imports `Std.Prelude` into each of its
//! modules without writing it, and a module of its own is never named like
//! one of the package's.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use super::super::{Analysis, analyze};
use super::library;
use crate::diagnostics::{Diagnostic, codes};
use crate::project::Host;
use crate::project::config::{Dependency, Source};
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
        path.display().to_string()
    }

    fn std_override(&self) -> Option<PathBuf> {
        None
    }
}

/// A `std` whose prelude exposes a value and an ordinary module, which the
/// built-in modules do not provide, so only the implicit import reaches them.
fn files(use_text: &str) -> Files {
    Files(BTreeMap::from([
        (
            PathBuf::from("/std/flick.toml"),
            "schema-version = 1\n[package]\nname = \"std\"\nversion = \"0.3.0\"\n[project]\nkind = \"lib\"\n".into(),
        ),
        (
            PathBuf::from("/std/src/Std/Prelude.fl"),
            "module Std.Prelude exposing (module Extra, greeting)\n\nimport Extra\n\ngreeting : String\nlet greeting = \"hi\"\n".into(),
        ),
        (
            PathBuf::from("/std/src/Extra.fl"),
            "module Extra exposing (twice)\n\ntwice : Int -> Int\nlet twice n = n * 2\n".into(),
        ),
        (PathBuf::from("/p/src/A/Use.fl"), use_text.into()),
    ]))
}

const USE: &str = "module A.Use exposing (y, z)\n\ny : Int\nlet y = Extra.twice 2\n\nz : String\nlet z = greeting\n";

/// The analysis of `A.Use` in a project that declares `std` with its
/// prelude `prelude`, or does not declare it.
fn analysis(host: &Files, std: Option<bool>) -> Analysis {
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    if let Some(prelude) = std {
        project.config.dependencies.push(Dependency {
            name: "std".into(),
            source: Source::Path("../std".into()),
            span: Span::new(project.config_file, 0, 0),
        });
        project.config.std_prelude = prelude;
    }
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    analyze(host, &mut sources, Some(&project), &roots)
}

fn implicit(analysis: &Analysis, module: &str) -> Vec<String> {
    let found = analysis.modules.iter().find(|m| m.name == module);
    found.expect("the module is analyzed").implicit.clone()
}

fn shown(diagnostics: &[Diagnostic]) -> Vec<String> {
    (diagnostics.iter())
        .map(|d| format!("{} {}", d.code, d.message))
        .collect()
}

#[test]
fn std_prelude_brings_its_names_and_modules_without_an_import() {
    let found = analysis(&files(USE), Some(true));
    assert!(
        found.diagnostics.is_empty(),
        "{:?}",
        shown(&found.diagnostics)
    );
    assert_eq!(implicit(&found, "A.Use"), ["Std.Prelude"]);
    // the package's own modules declare no `std`, so they import no prelude
    assert!(implicit(&found, "Std.Prelude").is_empty());
    let extra = found.modules.iter().find(|m| m.name == "Extra");
    let extra = extra.expect("the prelude's module is loaded");
    assert_eq!(extra.interface.package.as_deref(), Some("std"));
    let own = found.modules.iter().find(|m| m.name == "A.Use");
    assert_eq!(own.and_then(|m| m.interface.package.clone()), None);
}

#[test]
fn prelude_false_or_no_std_leaves_the_module_without_it() {
    for std in [Some(false), None] {
        let found = analysis(&files(USE), std);
        assert!(implicit(&found, "A.Use").is_empty(), "{std:?}");
        let shown = shown(&found.diagnostics);
        // a declared package's module names its import; without the
        // package, the module exists nowhere the project sees
        let extra = if std.is_some() {
            "FLICK-R022 module `Extra` of the package `std` is not imported"
        } else {
            "FLICK-T001 unknown module `Extra`"
        };
        assert!(shown.iter().any(|s| s == extra), "{std:?}: {shown:#?}");
        assert!(
            shown
                .iter()
                .any(|s| s.starts_with("FLICK-T001") && s.contains("`greeting`")),
            "{std:?}: {shown:#?}"
        );
    }
}

#[test]
fn the_fix_of_a_missing_import_writes_it() {
    let found = analysis(&files(USE), Some(false));
    let missing = (found.diagnostics.iter()).find(|d| d.code == codes::R022);
    let fix = &missing.expect("a module used without its import").fixes[0];
    assert!(fix.safe);
    assert_eq!(fix.edits.len(), 1);
    assert_eq!(fix.edits[0].replacement, "\n\nimport Extra");
}

#[test]
fn the_written_imports_and_own_names_stand_above_the_prelude() {
    for text in [
        // an import of a module the prelude exposes is no clash, and it is used
        "module A.Use exposing (y)\n\nimport Extra exposing (twice)\n\ny : Int\nlet y = twice (Extra.twice 1)\n",
        // a declaration hides a prelude name without shadowing an import
        "module A.Use exposing (greeting)\n\ngreeting : Int\nlet greeting = 1\n",
    ] {
        let found = analysis(&files(text), Some(true));
        assert!(
            found.diagnostics.is_empty(),
            "{text}: {:?}",
            shown(&found.diagnostics)
        );
    }
}

#[test]
fn a_project_module_named_like_one_of_a_declared_package_is_a_duplicate() {
    let mut host = files(USE);
    host.0.insert(
        PathBuf::from("/p/src/Extra.fl"),
        "module Extra exposing (twice)\n\ntwice : Int -> Int\nlet twice n = n + n\n".into(),
    );
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.dependencies.push(Dependency {
        name: "std".into(),
        source: Source::Path("../std".into()),
        span: Span::new(project.config_file, 0, 0),
    });
    let roots = [
        PathBuf::from("/p/src/A/Use.fl"),
        PathBuf::from("/p/src/Extra.fl"),
    ];
    let found = analyze(&host, &mut sources, Some(&project), &roots);
    let duplicate = (found.diagnostics.iter()).find(|d| d.code == codes::R002);
    let duplicate = duplicate.expect("the project module is a duplicate");
    assert_eq!(
        duplicate.message,
        "module `Extra` is also a module of the package `std`"
    );
    assert_eq!(duplicate.related.len(), 1, "{duplicate:?}");
    assert!(
        duplicate.related[0]
            .message
            .contains("`std` is declared here")
    );

    // without the package, the project's module is the only one: unchanged
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let found = analyze(&host, &mut sources, Some(&project), &roots[1..]);
    assert!(
        found.diagnostics.is_empty(),
        "{:?}",
        shown(&found.diagnostics)
    );
}

#[test]
fn a_std_release_without_its_prelude_imports_nothing() {
    let mut host =
        files("module A.Use exposing (y)\n\nimport Extra\n\ny : Int\nlet y = Extra.twice 2\n");
    host.0.remove(Path::new("/std/src/Std/Prelude.fl"));
    let found = analysis(&host, Some(true));
    assert!(
        found.diagnostics.is_empty(),
        "{:?}",
        shown(&found.diagnostics)
    );
    assert!(implicit(&found, "A.Use").is_empty());
}

#[test]
fn a_project_module_named_like_a_built_in_module_of_std_is_a_duplicate() {
    let mut host = files(USE);
    let app = "module App exposing (x)\n\nx : Int\nlet x = 1\n";
    host.0.insert(PathBuf::from("/std/src/App.fl"), app.into());
    host.0.insert(PathBuf::from("/p/src/App.fl"), app.into());
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    let roots = [PathBuf::from("/p/src/App.fl")];
    let found = analyze(&host, &mut sources, Some(&project), &roots);
    assert!(
        found.diagnostics.is_empty(),
        "{:?}",
        shown(&found.diagnostics)
    );

    project.config.dependencies.push(Dependency {
        name: "std".into(),
        source: Source::Path("../std".into()),
        span: Span::new(project.config_file, 0, 0),
    });
    let found = analyze(&host, &mut sources, Some(&project), &roots);
    assert_eq!(
        shown(&found.diagnostics),
        ["FLICK-R002 module `App` is also a module of the package `std`"]
    );
}

/// The files of [`Files`] on a host whose `std` stands at `/std`.
struct Hosted(Files);

impl Host for Hosted {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0.read(path)
    }

    fn display(&self, path: &Path) -> String {
        self.0.display(path)
    }

    fn std_override(&self) -> Option<PathBuf> {
        Some(PathBuf::from("/std"))
    }
}

#[test]
fn a_run_without_a_project_has_std_with_its_prelude() {
    let text = "module A.Use exposing (y, z, w)\n\nimport Extra exposing (twice)\n\ny : Int\nlet y = Extra.twice 2\n\nz : String\nlet z = greeting\n\nw : Int\nlet w = twice 1\n";
    let host = Hosted(files(text));
    let mut sources = SourceMap::default();
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    let found = analyze(&host, &mut sources, None, &roots);
    assert!(
        found.diagnostics.is_empty(),
        "{:?}",
        shown(&found.diagnostics)
    );
    assert_eq!(implicit(&found, "A.Use"), ["Std.Prelude"]);
    assert!(implicit(&found, "Std.Prelude").is_empty());

    // without a `std` on the host, the run has the language alone
    let found = analyze(&files(text), &mut SourceMap::default(), None, &roots);
    assert!(implicit(&found, "A.Use").is_empty());
}
