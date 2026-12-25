//! Source-package ownership is independent of the public module spelling.

#![cfg(feature = "native-project")]

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::{env, fs, process};

use flick_core::implicit_packages::{IMPLICIT_PACKAGES, OFFICIAL_SOURCE_PACKAGES};
use flick_core::types;

#[test]
fn standard_library_sources_have_one_dependency_ordered_package_owner() {
    assert_eq!(
        IMPLICIT_PACKAGES,
        [
            "std",
            "stream",
            "process",
            "http",
            "void-http",
            "void-rpc",
            "void-browser",
            "observability",
            "cli",
            "js",
            "vm-host",
        ]
    );
    assert_eq!(OFFICIAL_SOURCE_PACKAGES, ["ui"]);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let mut owners = BTreeMap::new();
    let mut source_count = 0;
    for name in IMPLICIT_PACKAGES {
        let dir = root.join(name);
        let package = types::read_package(name, &dir).expect("a complete source package");
        let listed: BTreeSet<_> = package
            .modules
            .iter()
            .map(|(module, _)| module.clone())
            .collect();
        assert_eq!(
            listed.len(),
            package.modules.len(),
            "duplicate module in {name}"
        );
        for module in &listed {
            assert!(
                owners.insert(module.clone(), *name).is_none(),
                "{module} belongs to more than one package"
            );
        }
        let mut files = BTreeSet::new();
        source_modules(&dir.join("src"), &dir.join("src"), &mut files);
        // what `src/modules.txt` leaves out loads like any package's modules
        let ordinary: BTreeSet<String> = files.difference(&listed).cloned().collect();
        let expected_ordinary: BTreeSet<String> = ORDINARY
            .iter()
            .filter(|(owner, _)| owner == name)
            .map(|(_, module)| (*module).to_owned())
            .collect();
        assert_eq!(
            ordinary, expected_ordinary,
            "every source of {name} is listed exactly once, or loads as an ordinary module"
        );
        assert!(
            listed.is_subset(&files),
            "every listed module of {name} has its source"
        );
        source_count += files.len() - expected_ordinary.len();
    }
    assert_eq!(
        owners.len(),
        source_count,
        "every built-in source has an owner"
    );

    // Preserve each module of the source split, including its original owner.
    // A total alone misses a replacement and rejects every unrelated addition.
    // New modules still go through the full file and manifest checks above.
    let baseline = include_str!("source_package_owners.txt");
    assert_eq!(
        baseline.lines().count(),
        269,
        "incomplete source split baseline"
    );
    for entry in baseline.lines() {
        let (owner, module) = entry.split_once(' ').expect("package and module");
        assert_eq!(
            owners.remove(module),
            Some(owner),
            "{module} belongs to {owner}"
        );
    }
}

/// Each official package declares, in its own `[dependencies]`, exactly the
/// official packages whose modules its modules import: a release resolves
/// what it uses from its manifest, as any library does.
#[test]
fn each_official_package_declares_the_packages_its_modules_import() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let packages: Vec<_> = (IMPLICIT_PACKAGES.iter())
        .map(|name| types::read_package(name, &root.join(name)).expect("a complete source package"))
        .collect();
    let owner = |module: &str| {
        (packages.iter())
            .find(|p| p.modules.iter().any(|(m, _)| m == module))
            .map(|p| p.name.as_str())
    };
    let mut declared = Vec::new();
    for package in &packages {
        let imported: BTreeSet<&str> = (package.modules.iter())
            .flat_map(|(_, text)| text.lines().filter_map(|l| l.strip_prefix("import ")))
            .filter_map(|line| owner(line.split_whitespace().next()?))
            .filter(|p| *p != package.name)
            .collect();
        let uses: BTreeSet<&str> = package.uses.iter().map(String::as_str).collect();
        assert_eq!(uses, imported, "the `[dependencies]` of {}", package.name);
        declared.push((package.name.as_str(), package.uses.clone()));
    }
    assert_eq!(
        declared,
        [
            ("std", vec![]),
            ("stream", vec!["std".to_owned()]),
            ("process", vec!["std".to_owned(), "stream".to_owned()]),
            ("http", vec!["std".to_owned(), "stream".to_owned()]),
            (
                "void-http",
                vec!["http".to_owned(), "std".to_owned(), "stream".to_owned()]
            ),
            (
                "void-rpc",
                vec![
                    "http".to_owned(),
                    "std".to_owned(),
                    "stream".to_owned(),
                    "void-http".to_owned()
                ]
            ),
            ("void-browser", vec!["std".to_owned()]),
            (
                "observability",
                vec!["http".to_owned(), "std".to_owned(), "void-http".to_owned()]
            ),
            ("cli", vec!["std".to_owned(), "void-rpc".to_owned()]),
            ("js", vec![]),
            ("vm-host", vec!["std".to_owned()]),
        ]
    );
}

/// An official package that names one after it, itself among them, or no
/// official package at all, does not read: their graph has no cycle.
#[test]
fn an_official_package_depends_only_on_those_before_it() {
    let root = env::temp_dir().join(format!("flick-official-uses-{}", process::id()));
    for (uses, read) in [
        ("std = \"0.3.0\"\n", true),
        ("http = \"0.3.0\"\n", false),
        ("stream = \"0.3.0\"\n", false),
        ("geo = { path = \"../geo\" }\n", false),
    ] {
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src")).expect("the package");
        fs::write(root.join("src/modules.txt"), "").expect("its modules");
        let manifest = format!(
            "schema-version = 1\n\n[package]\nname = \"stream\"\nversion = \"0.3.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\n{uses}"
        );
        fs::write(root.join("flick.toml"), manifest).expect("its manifest");
        let package = types::read_package("stream", &root);
        assert_eq!(package.is_ok(), read, "{uses}: {package:?}");
        if let Err(error) = package {
            assert!(error.to_string().contains("form no cycle"), "{error}");
        }
    }
    fs::remove_dir_all(&root).expect("cleanup");
}

/// The modules of an implicit package that are not built in: a project that
/// declares the package imports them through the ordinary resolver.
const ORDINARY: [(&str, &str); 2] = [("std", "Monoids"), ("std", "Std.Prelude")];

fn source_modules(root: &Path, dir: &Path, modules: &mut BTreeSet<String>) {
    for entry in fs::read_dir(dir).expect("source directory") {
        let path = entry.expect("source entry").path();
        if path.is_dir() {
            source_modules(root, &path, modules);
        } else if path.extension().is_some_and(|extension| extension == "fl") {
            let relative = path.strip_prefix(root).expect("source under root");
            let module = relative
                .with_extension("")
                .to_string_lossy()
                .replace(['/', '\\'], ".");
            assert!(modules.insert(module), "a unique source module");
        }
    }
}
