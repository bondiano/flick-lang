//! A module sees the built-in modules of an official package when the
//! manifest of its package declares that package or one that uses it.
//! Naming any other is `R021`; naming a seen one without its `import` is
//! `R022`.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use super::super::{Analysis, analyze};
use super::library;
use crate::diagnostics::{Diagnostic, codes};
use crate::project::Host;
use crate::project::config::{Dependency, official_source};
use crate::source::{SourceMap, Span};

/// Files in memory, which select no package of their own.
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
}

/// A module of `std`, one of `http`, one of `stream` that `http` uses, and
/// one of `cli`, which nothing here uses.
const USE: &str = "module A.Use exposing (d, m, s, c)

import Cli
import Duration
import Http.Method
import Stream.Core

d : Result Duration.DurationError Duration.Duration
let d = Duration.seconds 1.5

m : Http.Method.Method
let m = Http.Method.GET

s : Stream.Core.Stream none none Int
let s = Stream.Core.succeed 1

c : Cli.Multi Bool Bool
let c = Cli.switch
";

const PATH: &str = "/p/src/A/Use.fl";

/// The analysis of [`USE`] in a project that declares `declared`.
fn analysis(declared: &[&str]) -> Analysis {
    analysis_of(USE, declared)
}

/// The analysis of the module `text` in a project that declares `declared`.
fn analysis_of(text: &str, declared: &[&str]) -> Analysis {
    let host = Files(BTreeMap::from([(PathBuf::from(PATH), text.to_owned())]));
    let mut sources = SourceMap::default();
    let roots = [PathBuf::from(PATH)];
    let mut project = library(&mut sources);
    for name in declared {
        project.config.dependencies.push(Dependency {
            name: (*name).to_owned(),
            source: official_source(name, crate::VERSION),
            span: Span::new(project.config_file, 0, 0),
        });
    }
    analyze(&host, &mut sources, Some(&project), &roots)
}

/// What `R021` says of each module of an undeclared package, once.
fn undeclared(diagnostics: &[Diagnostic]) -> Vec<String> {
    let mut found: Vec<String> = (diagnostics.iter())
        .filter(|d| d.code == codes::R021)
        .map(|d| d.message.clone())
        .collect();
    found.sort();
    found.dedup();
    found
}

fn belongs(module: &str, package: &str) -> String {
    format!("module `{module}` belongs to the package `{package}`, which is not declared")
}

#[test]
fn a_project_sees_only_the_official_packages_it_declares() {
    let found = analysis(&[]);
    assert_eq!(
        undeclared(&found.diagnostics),
        [
            belongs("Cli", "cli"),
            belongs("Duration", "std"),
            belongs("Http.Method", "http"),
            belongs("Stream.Core", "stream"),
        ],
    );
    // each names the package and its fix declares it in the manifest
    for diagnostic in found.diagnostics.iter().filter(|d| d.code == codes::R021) {
        let fix = &diagnostic.fixes[0];
        assert!(fix.safe, "{diagnostic:?}");
        assert!(fix.edits[0].replacement.contains("[dependencies]\n"));
    }
}

#[test]
fn a_declared_package_brings_the_official_packages_it_uses() {
    // `http` uses `std` and `stream`; `cli` stays out of sight
    let found = analysis(&["http"]);
    assert_eq!(undeclared(&found.diagnostics), [belongs("Cli", "cli")]);
    let found = analysis(&["http", "cli"]);
    assert_eq!(undeclared(&found.diagnostics), Vec::<String>::new());
    assert!(
        (found.diagnostics.iter()).all(|d| d.code != codes::T001),
        "{:?}",
        found.diagnostics
    );
}

#[test]
fn a_seen_module_needs_its_import() {
    let text = "module A.Use exposing (d)

d : Result Duration.DurationError Duration.Duration
let d = Duration.seconds 1.5
";
    let found = analysis_of(text, &["std"]);
    let missing: Vec<&Diagnostic> = (found.diagnostics.iter())
        .filter(|d| d.code == codes::R022)
        .collect();
    assert_eq!(missing.len(), 3, "{:?}", found.diagnostics);
    for diagnostic in missing {
        assert_eq!(
            diagnostic.message,
            "module `Duration` of the package `std` is not imported"
        );
        let fix = &diagnostic.fixes[0];
        assert!(fix.safe, "{diagnostic:?}");
        assert_eq!(fix.edits[0].replacement, "\n\nimport Duration");
    }
}

#[test]
fn the_code_a_derive_generates_reaches_the_modules_it_names() {
    // the derived schema names `Schema` and `Codec.Derive`, which the module
    // does not import
    let text = "module A.Use exposing (Named)

type alias Named = { name : String }
  deriving Schema
";
    let found = analysis_of(text, &["std"]);
    assert!(
        (found.diagnostics.iter()).all(|d| d.code != codes::R022 && d.code != codes::T001),
        "{:?}",
        found.diagnostics
    );
}

#[test]
fn the_signature_a_fix_writes_imports_the_modules_it_names() {
    let text = "module A.Use exposing (say)

import Platform

let say text = Platform.stdout_line text
";
    let found = analysis_of(text, &["std"]);
    let unsigned = (found.diagnostics.iter())
        .find(|d| d.code == codes::T004)
        .unwrap_or_else(|| panic!("{:?}", found.diagnostics));
    let written: Vec<&str> = (unsigned.fixes[0].edits.iter())
        .map(|e| e.replacement.as_str())
        .collect();
    assert_eq!(
        written,
        ["say : String ->{Host.Console; a} Unit\n", "\nimport Host"],
        "{unsigned:?}"
    );
}

#[test]
fn a_service_of_a_seen_module_needs_the_module_imported() {
    let text = "module A.Use exposing (say)

say : Unit ->{Host.Console} Unit
let say () = Host.Console.stdout_line \"hi\"
";
    let found = analysis_of(text, &["std"]);
    let missing: Vec<&str> = (found.diagnostics.iter())
        .filter(|d| d.code == codes::R022)
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(
        missing, ["module `Host` of the package `std` is not imported"; 2],
        "{:?}",
        found.diagnostics
    );
}
