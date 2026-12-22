//! Source-package ownership is independent of the public module spelling.

#![cfg(feature = "native-project")]

use std::collections::BTreeSet;
use std::path::Path;
use std::{env, fs, process};

use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::types;

#[test]
fn standard_library_sources_have_one_dependency_ordered_package_owner() {
    assert_eq!(
        IMPLICIT_PACKAGES,
        [
            "std",
            "stream",
            "process",
            "ui",
            "http",
            "rpc",
            "observability",
            "cli",
            "js",
            "vm-host",
        ]
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let expected = [
        ("std", "Atomic"),
        ("std", "Atomic.Ordered"),
        ("std", "Atomic.Progress"),
        ("std", "AtomicRef"),
        ("std", "Buffer"),
        ("std", "Buffer.Local"),
        ("std", "Duration"),
        ("std", "Fln"),
        ("std", "Fln.Entity.Fields"),
        ("std", "Fln.Parse.State"),
        ("std", "List"),
        ("std", "Memory.Layout"),
        ("std", "Memory.Placement"),
        ("std", "OwnedArray"),
        ("std", "OwnedArray.Core"),
        ("std", "OwnedArray.Ranges"),
        ("std", "String.Normalize"),
        ("std", "Std.Base"),
        ("stream", "Stream"),
        ("process", "ChildProcess"),
        ("ui", "Ui.Core"),
        ("ui", "Ui"),
        ("http", "HttpApi"),
        ("rpc", "Rpc"),
        ("rpc", "Config"),
        ("observability", "Prometheus"),
        ("cli", "Cli"),
        ("js", "Js"),
        ("js", "Js.Array"),
        ("js", "JsError"),
        ("vm-host", "Vm.Host"),
        ("vm-host", "Vm.Sqlite"),
        ("vm-host", "Vm.Graphics.Core"),
        ("vm-host", "Vm.Graphics.Commands"),
        ("vm-host", "Vm.Graphics"),
        ("vm-host", "Vm.Window"),
        ("vm-host", "Vm.Input"),
    ];
    let mut all = BTreeSet::new();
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
                all.insert(module.clone()),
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
        for (_, module) in expected.iter().filter(|(owner, _)| owner == name) {
            assert!(listed.contains(*module), "{module} belongs to {name}");
        }
    }
    assert_eq!(
        all.len(),
        279,
        "the source split preserves every standard-library module outside the core"
    );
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
            ("ui", vec!["std".to_owned(), "stream".to_owned()]),
            ("http", vec!["std".to_owned(), "stream".to_owned()]),
            (
                "rpc",
                vec!["http".to_owned(), "std".to_owned(), "stream".to_owned()]
            ),
            ("observability", vec!["http".to_owned(), "std".to_owned()]),
            ("cli", vec!["rpc".to_owned(), "std".to_owned()]),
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
