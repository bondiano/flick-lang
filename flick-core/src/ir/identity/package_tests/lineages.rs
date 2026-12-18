//! Locked packages from two lineages with the same files, a path override
//! of the same name and version, and the earlier snapshot read back offline.
//!
//! A fetched package resolves through the package store `FLICK_STORE`
//! names, so the test runs again in a process of its own with it set.

use std::fmt::Write;
use std::path::Path;
use std::process::Command;
use std::{env, fs, thread};

use super::{TempDir, build_project, manifest, pins, publish, write_files};
use crate::ir::identity::{
    ContentStore, DecodeLimits, DirectoryHost, Lineage, PackageBuild, PackageError,
    PackageLocation, SemanticRef, reconstruct_package,
};

const CHILD: &str = "FLICK_PACKAGE_LINEAGES";
const CHECKSUM: &str = "5e7c1e15d0d5e7c1e15d0d5e7c1e15d0d5e7c1e15d0d5e7c1e15d0d5e7c1e15d";
const LIB: &str = "module Lib exposing (answer)\n\nanswer : Int\nlet answer = 42\n";
const APP: &str = "module App exposing (main)\n\nimport Lib exposing (answer)\n\n\
                   main : Int\nlet main = answer\n";

/// The project `app`, depending on `lib` 1.0.0 from the git repository
/// `url`, locked to the files the store keeps under [`CHECKSUM`].
fn locked_checkout(root: &Path, url: &str) {
    let source = format!("{{ git = \"{url}\", tag = \"v1.0.0\" }}");
    let lock = format!(
        "version = 1\n\n[[package]]\nname = \"lib\"\nversion = \"1.0.0\"\n\
         source = \"git+{url}?tag=v1.0.0#{}\"\nchecksum = \"sha256:{CHECKSUM}\"\n",
        "c0".repeat(20)
    );
    write_files(
        root,
        &[
            (
                "app/flick.toml",
                &manifest("app", "0.1.0", &format!("lib = {source}\n")),
            ),
            ("app/src/App.fl", APP),
            ("app/flick.lock", &lock),
        ],
    );
}

/// The project `app`, depending on a local `lib` 1.0.0 whose `answer` is `body`.
fn overridden_checkout(root: &Path, body: &str) {
    write_files(
        root,
        &[
            ("lib/flick.toml", &manifest("lib", "1.0.0", "")),
            ("lib/src/Lib.fl", &LIB.replace("42", body)),
            (
                "app/flick.toml",
                &manifest("app", "0.1.0", "lib = { path = \"../lib\" }\n"),
            ),
            ("app/src/App.fl", APP),
        ],
    );
}

fn hex(reference: impl Into<SemanticRef>) -> String {
    let wire = reference.into().to_wire();
    wire[4..12].iter().fold(String::new(), |mut out, byte| {
        let _ = write!(out, "{byte:02x}");
        out
    })
}

/// One line per package: the resolved graph and its digests.
fn table(scenario: &str, builds: &[PackageBuild], out: &mut String) {
    for build in builds {
        let manifest = &build.manifest;
        let lineage = match &manifest.identity.lineage {
            Lineage::Local => "local",
            Lineage::Fetched(key) => key,
        };
        let dependencies: Vec<_> = manifest.dependencies.keys().map(String::as_str).collect();
        let _ = writeln!(
            out,
            "{scenario:<10} {:<4} {:<6} {lineage:<42} deps [{}] snapshot {} root {}",
            manifest.identity.name,
            manifest.identity.version,
            dependencies.join(", "),
            hex(manifest.hash().expect("a snapshot")),
            hex(manifest.root().expect("a root")),
        );
    }
}

#[test]
fn lineages_stay_distinct_and_earlier_snapshots_reconstruct_offline() {
    if env::var_os(CHILD).is_none() {
        let packages = TempDir::new("package-store");
        let current = thread::current();
        let child = Command::new(env::current_exe().expect("the test program"))
            .args([
                "--exact",
                current.name().expect("the test name"),
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("FLICK_STORE", &packages.0)
            .output()
            .expect("another process");
        let stdout = String::from_utf8_lossy(&child.stdout);
        println!("{stdout}");
        assert!(
            child.status.success() && stdout.contains("1 passed"),
            "{}",
            String::from_utf8_lossy(&child.stderr)
        );
        return;
    }
    let store_dir = env::var_os("FLICK_STORE").expect("the package store");
    let fetched = Path::new(&store_dir).join(CHECKSUM);
    write_files(
        &fetched,
        &[
            ("flick.toml", &manifest("lib", "1.0.0", "")),
            ("src/Lib.fl", LIB),
        ],
    );
    let (a, b, c) = (
        TempDir::new("lineage-a"),
        TempDir::new("lineage-b"),
        TempDir::new("override"),
    );
    locked_checkout(&a.0, "https://a.example/lib.git");
    locked_checkout(&b.0, "https://b.example/lib.git");
    overridden_checkout(&c.0, "43");
    let first = build_project(&a.0.join("app"));
    let second = build_project(&b.0.join("app"));
    let overridden = build_project(&c.0.join("app"));
    let mut report = String::new();
    table("locked-a", &first, &mut report);
    table("locked-b", &second, &mut report);
    table("override", &overridden, &mut report);
    println!("{report}");

    let (pa, pb, pc) = (pins(&first), pins(&second), pins(&overridden));
    // the same files from two lineages: one root, two identities
    assert_eq!(first[0].manifest.modules, second[0].manifest.modules);
    assert_eq!(pa["lib"].2, pb["lib"].2);
    assert_ne!(pa["lib"].1, pb["lib"].1);
    assert_ne!(pa["lib"].0.lineage, pb["lib"].0.lineage);
    assert_ne!(pa["app"].1, pb["app"].1);
    // an override of the same name and version pins other contents
    assert_eq!(pa["lib"].0.version, pc["lib"].0.version);
    assert_eq!(pc["lib"].0.lineage, Lineage::Local);
    assert_ne!(pa["lib"].2, pc["lib"].2);
    assert_ne!(pa["app"].1, pc["app"].1);

    // publish both, then read the earlier one back with its sources gone
    let objects = TempDir::new("objects");
    let store = ContentStore::new(DirectoryHost::new(&objects.0));
    publish(&store, &first);
    publish(&store, &overridden);
    drop((a, store));
    fs::remove_dir_all(&fetched).expect("the fetched sources");
    let store = ContentStore::new(DirectoryHost::new(&objects.0));
    let snapshot = pa["app"].1;
    let closure = reconstruct_package(&store, snapshot, DecodeLimits::DEFAULT).expect("offline");
    assert_eq!(closure.package(), &first[1].manifest);
    assert_eq!(closure.packages.len(), 2);
    assert_eq!(closure.packages[&pa["lib"].1], first[0].manifest);
    let module_count: usize = first.iter().map(|b| b.manifest.modules.len()).sum();
    assert_eq!(closure.modules.len(), module_count);
    for build in &first {
        for object in &build.objects {
            assert_eq!(closure.objects.get(&object.id()), Some(object));
        }
    }

    // without the fetched package's module manifest, the read names its place
    let lib_module = first[0].manifest.modules["Lib"];
    fs::remove_file(store.host().path(lib_module.into())).expect("an object file");
    let error = reconstruct_package(&store, snapshot, DecodeLimits::DEFAULT).expect_err("dangling");
    assert!(
        matches!(&error, PackageError::Dangling { package, location: PackageLocation::Module(module), .. }
            if package == "lib" && module == "Lib"),
        "{error}"
    );
}
