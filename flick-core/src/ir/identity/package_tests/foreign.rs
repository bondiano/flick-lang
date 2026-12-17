//! Foreign libraries are pinned by their bytes when present, named when
//! absent or the system's, and each case gives its package another root.

use std::{env, fs};

use super::TempDir;
use super::codec::sample;
use crate::ir::identity::{ArtifactHash, ContentId, ForeignResource, PackageManifest};

fn with_foreign(resource: ForeignResource) -> PackageManifest {
    let mut manifest = sample();
    manifest.foreign = vec![resource];
    manifest
}

#[test]
fn a_present_library_is_pinned_by_its_bytes() {
    let dir = TempDir::new("foreign-present");
    fs::write(dir.0.join("libadd.so"), b"first build").expect("a library");
    let (resource, object) =
        ForeignResource::resolve("Lib", "./libadd.so", &dir.0).expect("a resolution");
    let library = ArtifactHash::from_payload(b"first build");
    assert_eq!(
        resource,
        ForeignResource::Present {
            module: "Lib".into(),
            specifier: "./libadd.so".into(),
            library,
        }
    );
    assert_eq!(object.expect("an artifact").id(), ContentId::from(library));
    let first = with_foreign(resource);

    fs::write(dir.0.join("libadd.so"), b"second build").expect("a library");
    let (rebuilt, _) = ForeignResource::resolve("Lib", "./libadd.so", &dir.0).expect("resolved");
    let second = with_foreign(rebuilt);
    assert_eq!(first.identity, second.identity);
    assert_ne!(first.hash().expect("hash"), second.hash().expect("hash"));
    assert_ne!(first.root().expect("root"), second.root().expect("root"));
}

#[test]
fn a_specifier_without_an_extension_finds_the_platform_library() {
    let dir = TempDir::new("foreign-extension");
    let file = format!("libadd.{}", env::consts::DLL_EXTENSION);
    fs::write(dir.0.join(file), b"bytes").expect("a library");
    let (resource, object) =
        ForeignResource::resolve("Lib", "./libadd", &dir.0).expect("a resolution");
    assert!(matches!(resource, ForeignResource::Present { .. }));
    assert!(object.is_some());
}

#[test]
fn absent_present_and_system_libraries_give_three_roots() {
    let dir = TempDir::new("foreign-cases");
    let module_dir = dir.0.join("src");
    fs::create_dir_all(&module_dir).expect("the module's directory");
    let (absent, object) =
        ForeignResource::resolve("Lib", "../native/libadd.so", &module_dir).expect("resolved");
    assert_eq!(
        absent,
        ForeignResource::Absent {
            module: "Lib".into(),
            specifier: "../native/libadd.so".into(),
        }
    );
    assert!(object.is_none());
    let (system, object) = ForeignResource::resolve("Lib", "m", &module_dir).expect("resolved");
    assert_eq!(system, ForeignResource::System { name: "m".into() });
    assert!(object.is_none());

    fs::create_dir_all(dir.0.join("native")).expect("a directory");
    fs::write(dir.0.join("native/libadd.so"), b"bytes").expect("a library");
    let (present, _) =
        ForeignResource::resolve("Lib", "../native/libadd.so", &module_dir).expect("resolved");
    assert!(matches!(present, ForeignResource::Present { .. }));

    let roots: Vec<_> = [absent, present, system]
        .into_iter()
        .map(|resource| with_foreign(resource).root().expect("a root"))
        .collect();
    assert_ne!(roots[0], roots[1]);
    assert_ne!(roots[1], roots[2]);
    assert_ne!(roots[0], roots[2]);
}

#[cfg(unix)]
#[test]
fn an_unreadable_library_is_an_error_not_an_absence() {
    let dir = TempDir::new("foreign-unreadable");
    fs::create_dir_all(dir.0.join("libadd.so")).expect("a directory where a file should be");
    assert!(ForeignResource::resolve("Lib", "./libadd.so", &dir.0).is_err());
}
