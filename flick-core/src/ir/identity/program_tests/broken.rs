//! Closures a root cannot be restored from: a removed transitive
//! dependency, an object of another kind, a module pinned apart from its
//! package, a missing code group and an entry its module does not export.
//! Each is the same error on every read, whatever order the store was filled
//! in, and publishing refuses to store such a root.

use super::super::package_tests::TempDir;
use super::app_program;
use crate::ir::identity::{
    ContentId, ContentStore, DecodeLimits, Entrypoint, ManifestHash, MemoryHost, PackageError,
    PackageLocation, ProgramBuild, ProgramError, ProgramManifest, ProgramPlace, publish_program,
    resolve_program,
};

/// A store with the objects of `builds` but those `evicted` names, filled
/// in order or in reverse, and the root of the first build.
fn store_of(
    builds: &[&ProgramBuild],
    evicted: impl Fn(ContentId) -> bool,
    reverse: bool,
) -> (ContentStore<MemoryHost>, ManifestHash) {
    let store = ContentStore::new(MemoryHost::default());
    let mut objects: Vec<_> = (builds.iter())
        .flat_map(|build| &build.objects)
        .filter(|object| !evicted(object.id()))
        .collect();
    if reverse {
        objects.reverse();
    }
    for object in objects {
        store.put(object).expect("a put");
    }
    let root = builds[0].manifest.object().expect("a root");
    store.put(&root).expect("a put");
    (store, builds[0].manifest.hash().expect("a root"))
}

/// The error resolving `root` gives, the same from both fill orders.
fn failure(builds: &[&ProgramBuild], evicted: impl Fn(ContentId) -> bool) -> ProgramError {
    let [forward, backward] = [false, true].map(|reverse| {
        let (store, root) = store_of(builds, &evicted, reverse);
        resolve_program(&store, root, DecodeLimits::DEFAULT).expect_err("an incomplete closure")
    });
    assert_eq!(forward.to_string(), backward.to_string());
    forward
}

/// The error checking `manifest` against the objects of `builds` gives,
/// which keeps publishing from storing its root.
fn refused(builds: &[&ProgramBuild], manifest: ProgramManifest) -> ProgramError {
    let (store, _) = store_of(builds, |_| false, false);
    let error = manifest
        .closure(&store, DecodeLimits::DEFAULT)
        .expect_err("refused");
    let root = manifest.hash().expect("a root");
    let build = ProgramBuild {
        manifest,
        objects: Vec::new(),
    };
    let again = publish_program(&store, &build).expect_err("refused");
    assert_eq!(again.to_string(), error.to_string());
    assert!(
        store.get(root.into()).expect("a read").is_none(),
        "no root stored"
    );
    error
}

fn module(manifest: &ProgramManifest, name: &str) -> ManifestHash {
    (manifest.modules.iter())
        .find(|(module, _)| module == name)
        .expect("a module")
        .1
}

#[test]
fn a_removed_transitive_dependency_is_one_dangling_reference() {
    let checkout = TempDir::new("program-dangling");
    let build = app_program(&checkout.0, "40");
    let base = build.manifest.packages["base"];
    match failure(&[&build], |id| id == ContentId::from(base)) {
        ProgramError::Package {
            name,
            error:
                PackageError::Dangling {
                    package,
                    location: PackageLocation::Dependency(dependency),
                    id,
                },
        } => {
            // `app` comes first by name and reaches `base` through `lib`
            assert_eq!((name.as_str(), package.as_str()), ("app", "lib"));
            assert_eq!((dependency.as_str(), id), ("base", base.into()));
        }
        other => panic!("{other}"),
    }
    let entry = build.manifest.entrypoints[0].code.expect("closed code");
    match failure(&[&build], |id| id == ContentId::from(entry.group)) {
        ProgramError::Dangling {
            place: ProgramPlace::Code(group),
            id,
        } => assert_eq!((group, id), (entry.group, entry.group.into())),
        other => panic!("{other}"),
    }
}

#[test]
fn an_object_of_another_kind_is_an_invalid_reference() {
    let checkout = TempDir::new("program-kind");
    let build = app_program(&checkout.0, "40");
    // the package `lib` replaced by the manifest of its module `Lib`
    let mut manifest = build.manifest.clone();
    manifest
        .packages
        .insert("lib".into(), module(&manifest, "Lib"));
    match refused(&[&build], manifest) {
        ProgramError::Package {
            name,
            error: PackageError::Manifest(_),
        } => assert_eq!(name, "lib"),
        other => panic!("{other}"),
    }
    // the module `Base` replaced by the manifest of the package `base`
    let mut manifest = build.manifest.clone();
    let base = manifest.packages["base"];
    manifest.packages.remove("base");
    manifest.packages.remove("lib");
    manifest.packages.remove("app");
    for entry in &mut manifest.modules {
        if entry.0 == "Base" {
            entry.1 = base;
        }
    }
    match refused(&[&build], manifest) {
        ProgramError::Module { module, .. } => assert_eq!(module, "Base"),
        other => panic!("{other}"),
    }
    // a package snapshot named as a root
    let (store, _) = store_of(&[&build], |_| false, false);
    let error = resolve_program(&store, base, DecodeLimits::DEFAULT).expect_err("not a program");
    assert!(matches!(error, ProgramError::Manifest(_)), "{error}");
}

#[test]
fn a_module_pinned_apart_from_its_package_is_a_mixed_snapshot() {
    let checkout = TempDir::new("program-mixed");
    let older = app_program(&checkout.0, "40");
    let newer = app_program(&checkout.0, "41");
    let mut manifest = older.manifest.clone();
    let (pinned, edited) = (
        module(&older.manifest, "Base"),
        module(&newer.manifest, "Base"),
    );
    assert_ne!(pinned, edited);
    for entry in &mut manifest.modules {
        if entry.0 == "Base" {
            entry.1 = edited;
        }
    }
    match refused(&[&older, &newer], manifest) {
        ProgramError::Mixed {
            module,
            program,
            package,
        } => assert_eq!(
            (module.as_str(), program, package),
            ("Base", edited, pinned)
        ),
        other => panic!("{other}"),
    }
}

#[test]
fn an_entry_its_module_does_not_export_is_refused() {
    let checkout = TempDir::new("program-entry");
    let build = app_program(&checkout.0, "40");
    let mut manifest = build.manifest.clone();
    let entry = &manifest.entrypoints[0];
    manifest.entrypoints = vec![Entrypoint {
        name: "missing".into(),
        code: None,
        ..entry.clone()
    }];
    match refused(&[&build], manifest) {
        ProgramError::Entry { module, name } => {
            assert_eq!((module.as_str(), name.as_str()), ("App", "missing"));
        }
        other => panic!("{other}"),
    }
}
