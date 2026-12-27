//! Program manifests: what a root pins, its frame, restoring a program from
//! its root and a store alone, and the reproducible errors of a closure that
//! is incomplete, of another kind or mixed.

mod broken;
mod shared;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::address::domain_name;
use super::package_tests::{DiskHost, TempDir, compile_project, graph, write_graph};
use super::vectors::hex;
use super::{
    ContentStore, DecodeLimits, DirectoryHost, ProgramBuild, ProgramError, ProgramManifest,
    SemanticRef, VerifiedObject, code_text, parse_code, parse_root, publish_program,
    resolve_program, root_text,
};
use crate::project::program_manifest;

/// The program of the project in `app` that starts at `entries`.
pub(super) fn build_program(
    app: &Path,
    entries: &[(&str, &str)],
) -> Result<ProgramBuild, ProgramError> {
    let mut compiled = compile_project(app);
    let entries: Vec<(String, String)> = (entries.iter())
        .map(|&(module, name)| (module.to_owned(), name.to_owned()))
        .collect();
    program_manifest(
        &DiskHost,
        &mut compiled.sources,
        &compiled.project,
        &compiled.compilation,
        &compiled.program,
        &compiled.sidecar,
        &entries,
    )
}

/// The base → lib → app graph in `base` with `Base.base = base_body`, and
/// its program from `App.main`.
pub(super) fn app_program(base: &Path, base_body: &str) -> ProgramBuild {
    write_graph(base, &graph("lib", base_body));
    build_program(&base.join("app"), &[("App__own", "main")]).expect("a program")
}

#[test]
fn a_program_pins_packages_modules_in_initialization_order_and_its_entry() {
    let checkout = TempDir::new("program-pins");
    let build = app_program(&checkout.0, "40");
    let manifest = &build.manifest;
    assert_eq!(
        manifest.packages.keys().collect::<Vec<_>>(),
        ["app", "base", "lib"]
    );
    let order: Vec<&str> = manifest.modules.iter().map(|(m, _)| m.as_str()).collect();
    let at = |module| order.iter().position(|m| *m == module).expect("a module");
    assert!(
        at("Base") < at("Lib") && at("Lib") < at("App__own"),
        "{order:?}"
    );
    let [entry] = manifest.entrypoints.as_slice() else {
        panic!("one entry: {:?}", manifest.entrypoints);
    };
    assert_eq!(
        (entry.module.as_str(), entry.name.as_str()),
        ("App__own", "main")
    );
    assert!(entry.code.is_some(), "a pure entry has closed code");

    let bytes = manifest.encode().expect("a frame");
    let decoded = ProgramManifest::decode(&bytes, DecodeLimits::DEFAULT).expect("a manifest");
    assert_eq!(decoded, *manifest);
    let root = manifest.hash().expect("a root");
    assert_eq!(parse_root(&root_text(root)), Some(root));
    assert_eq!(parse_root(&root_text(root)[1..]), None);

    let code = entry.code.expect("closed code");
    let text = code_text(code);
    assert_eq!(parse_code(&text), Some(code));
    let (group, _) = text.split_once(':').expect("a member");
    for other in [
        &text[1..],
        group,
        &format!("{group}:"),
        &format!("{group}:+0"),
    ] {
        assert_eq!(parse_code(other), None, "{other}");
    }
    assert_eq!(
        parse_code(&format!("{}:0", root_text(root))),
        None,
        "a root names no code"
    );
}

#[test]
fn a_program_restores_from_its_root_and_store_after_its_sources_change_and_go() {
    let checkout = TempDir::new("program-checkout");
    let storage = TempDir::new("program-store");
    let store = ContentStore::new(DirectoryHost::new(&storage.0));
    let first = app_program(&checkout.0, "40");
    let root = publish_program(&store, &first).expect("published");
    // repoint `Base.base`: a new program, the old root unchanged
    let second = app_program(&checkout.0, "41");
    let repointed = publish_program(&store, &second).expect("published");
    assert_ne!(root, repointed);
    fs::remove_dir_all(&checkout.0).expect("the checkout removed");

    let closure = resolve_program(&store, root, DecodeLimits::DEFAULT).expect("the old program");
    assert_eq!(closure.manifest, first.manifest);
    let built: BTreeSet<_> = first.objects.iter().map(VerifiedObject::id).collect();
    let read: BTreeSet<_> = closure.objects.keys().copied().collect();
    assert_eq!(read, built, "the closure is exactly what was pinned");
    let base = |manifest: &ProgramManifest| manifest.packages["base"];
    assert_ne!(base(&closure.manifest), base(&second.manifest));

    // The reachable closure listing, by kind.
    let mut kinds: BTreeMap<&str, usize> = BTreeMap::new();
    println!("program {}", root_text(root));
    for id in read {
        let reference = SemanticRef::from(id);
        let kind = domain_name(reference.domain()).expect("a known domain");
        *kinds.entry(kind).or_default() += 1;
        println!("  {kind:<24} {}", hex(&reference.to_wire()));
    }
    println!("{kinds:?}");
}
