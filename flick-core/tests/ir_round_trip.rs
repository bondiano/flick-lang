//! The IR of the whole corpus survives its JSON and CBOR forms: every
//! built-in module, every program of `tests/run`, every passing fixture and
//! every example project, as lowered and as optimized for each target.

#![cfg(feature = "native-project")]

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::slice;

use flick_core::build;
use flick_core::diagnostics::Severity;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::ir;
use flick_core::project::{self, Host};
use flick_core::source::{FileId, SourceMap};
use flick_core::types;
use flick_ir::Program;
use flick_test_support::{files as fixture_files, par_map};

#[path = "../../tests/fixture.rs"]
mod fixture;

struct Files {
    all_packages: bool,
}

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        self.all_packages.then_some(IMPLICIT_PACKAGES)
    }
}

fn repo(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(path)
}

/// `modules` survive both forms, and each form writes the same again.
fn round_trips(what: &str, modules: Vec<ir::Module>, path: &dyn Fn(FileId) -> String) {
    let program = Program::new("flick test", modules, ir::lang_items(), path);
    let json = program.to_json();
    let back = Program::from_json(&json).unwrap_or_else(|e| panic!("{what}: {e}"));
    assert!(back == program, "{what}: the JSON form loses something");
    assert_eq!(
        back.to_json(),
        json,
        "{what}: JSON is not written the same again"
    );
    let cbor = program.to_cbor();
    let back = Program::from_cbor(&cbor).unwrap_or_else(|e| panic!("{what}: {e}"));
    assert!(back == program, "{what}: the CBOR form loses something");
    assert_eq!(
        back.to_cbor(),
        cbor,
        "{what}: CBOR is not written the same again"
    );
}

/// The modules of `roots` as lowered and as optimized, when they compile.
fn compiled(project: Option<&project::Project>, roots: &[PathBuf], what: &str) -> usize {
    let mut sources = SourceMap::default();
    let host = Files {
        all_packages: project.is_none(),
    };
    let fixture = roots
        .first()
        .filter(|_| project.is_none())
        .and_then(|path| fixture::project(path, &mut sources));
    // Keep the stage rules of standalone files for this corpus.
    let rt = project.is_none().then_some(false);
    let (diagnostics, compilation, _) = project::compile_with(
        &host,
        &mut sources,
        project.or(fixture.as_ref()),
        roots,
        None,
        rt,
        None,
    );
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return 0;
    }
    let compiled = &compilation.modules;
    let modules: Vec<ir::Module> = compiled.iter().map(|m| (*m.ir).clone()).collect();
    let optimized: Vec<ir::Module> = compiled
        .iter()
        .map(|m| build::optimized(compiled, m, false))
        .collect();
    let n = modules.len();
    let path = |f: FileId| sources.get(f).path.clone();
    round_trips(what, modules, &path);
    round_trips(&format!("{what}, optimized"), optimized, &path);
    n
}

#[test]
fn the_built_in_modules_round_trip() {
    let modules = build::builtin_modules().to_vec();
    assert!(modules.len() > 100);
    let bundle = build::builtin_bundle_of(false);
    round_trips("the built-in modules", modules, &|f| {
        bundle.sources[f.index() as usize].name.clone()
    });
}

#[test]
fn every_program_and_fixture_round_trips() {
    let mut paths = Vec::new();
    paths.extend(fixture_files(&repo("tests/run"), "fl"));
    paths.extend(fixture_files(&repo("tests/check/pass"), "fl"));
    assert!(paths.len() > 100);
    let _ = types::builtins();
    let _ = build::builtin_modules();
    let modules: usize = par_map(&paths, |path| {
        compiled(None, slice::from_ref(path), &path.display().to_string())
    })
    .into_iter()
    .sum();
    assert!(modules > paths.len() / 2, "only {modules} modules compiled");
}

#[test]
fn every_example_project_round_trips() {
    let examples = [
        "advent-of-typescript-2023",
        "cli-tool",
        "exchange",
        "first-slice",
        "hom-repository",
        "monad-choice",
        "mtl",
        "observability",
        "quantities",
        "row-policies",
        "type-level-basics",
        "type-level-records",
        "type-level-sonar",
        "type-library",
        "type-literals",
        "type-recursion",
        "typed-interpreter",
    ];
    let _ = types::builtins();
    let _ = build::builtin_modules();
    par_map(&examples, |&name| {
        let dir = repo(&format!("examples/{name}"));
        let mut sources_map = SourceMap::default();
        let project = project::discover(
            &Files {
                all_packages: false,
            },
            &mut sources_map,
            &dir,
            None,
        )
        .unwrap_or_else(|d| panic!("{name}: {}", d.message))
        .unwrap_or_else(|| panic!("{name}: no project"));
        let mut roots = Vec::new();
        for root in [project.source_root(), project.test_root()] {
            if root.is_dir() {
                roots.extend(fixture_files(&root, "fl"));
            }
        }
        assert!(
            compiled(Some(&project), &roots, name) > 0,
            "{name} does not compile"
        );
    });
}
