//! Checkouts that differ only in where they are pin the same packages, and
//! every meaningful change moves the snapshots above it.

use std::fs;

use super::{
    TempDir, build_project, graph, manifest, pins, try_build_project, write_files, write_graph,
};
use crate::ir::identity::{Lineage, PackageError, SemanticProfile, VerifiedObject};

#[test]
fn two_checkouts_at_different_paths_pin_the_same_packages() {
    let first = TempDir::new("checkout-a");
    let second = TempDir::new("checkout-b");
    let nested = second.0.join("deeper").join("mirror");
    write_graph(&first.0, &graph("lib", "40"));
    write_graph(&nested, &graph("lib", "40"));

    let a = build_project(&first.0.join("app"));
    let b = build_project(&nested.join("app"));
    assert_eq!(pins(&a), pins(&b));

    let names: Vec<_> = a
        .iter()
        .map(|b| b.manifest.identity.name.as_str())
        .collect();
    assert_eq!(names, ["base", "lib", "app"], "dependencies come first");
    for build in &a {
        let manifest = &build.manifest;
        assert_eq!(manifest.identity.lineage, Lineage::Local);
        assert_eq!(manifest.semantics, SemanticProfile::current());
        let bytes = manifest.encode().expect("a frame");
        let objects = build.objects.iter().map(VerifiedObject::bytes);
        for bytes in objects.chain([bytes.as_slice()]) {
            let text = String::from_utf8_lossy(bytes);
            assert!(
                !text.contains("flick-package-checkout"),
                "a checkout path entered {}",
                manifest.identity.name
            );
        }
    }
    let app = &a[2].manifest;
    assert_eq!(app.identity.version, "0.1.0");
    assert_eq!(app.modules.keys().collect::<Vec<_>>(), ["App__own"]);
    assert_eq!(app.dependencies.keys().collect::<Vec<_>>(), ["lib"]);
    assert_eq!(app.dependencies["lib"], a[1].manifest.hash().expect("lib"));
}

#[test]
fn a_path_dependency_moved_elsewhere_keeps_its_root_and_snapshot() {
    let here = TempDir::new("moved-a");
    let there = TempDir::new("moved-b");
    write_graph(&here.0, &graph("lib", "40"));
    write_graph(&there.0, &graph("vendor/libs/lib", "40"));
    assert_eq!(
        pins(&build_project(&here.0.join("app"))),
        pins(&build_project(&there.0.join("app")))
    );
}

#[test]
fn a_changed_transitive_package_moves_its_dependents_but_not_their_versions() {
    let before = TempDir::new("transitive-a");
    let after = TempDir::new("transitive-b");
    write_graph(&before.0, &graph("lib", "40"));
    write_graph(&after.0, &graph("lib", "41"));
    let old_builds = build_project(&before.0.join("app"));
    let new_builds = build_project(&after.0.join("app"));
    let (old, new) = (pins(&old_builds), pins(&new_builds));
    for name in ["base", "lib", "app"] {
        assert_eq!(old[name].0, new[name].0, "{name} keeps its identity");
        assert_ne!(old[name].1, new[name].1, "{name}'s snapshot moves");
        assert_ne!(old[name].2, new[name].2, "{name}'s root moves");
    }
    // only base's own modules changed; the others move through their dependencies
    for (old, new) in old_builds.iter().zip(&new_builds).skip(1) {
        assert_eq!(old.manifest.modules, new.manifest.modules);
        assert_ne!(old.manifest.dependencies, new.manifest.dependencies);
    }
}

#[test]
fn an_edit_outside_a_package_keeps_its_snapshot() {
    let before = TempDir::new("irrelevant-a");
    let after = TempDir::new("irrelevant-b");
    write_graph(&before.0, &graph("lib", "40"));
    let mut edited = graph("lib", "40");
    let app = edited.iter_mut().find(|(path, _)| path == "app/src/App.fl");
    app.expect("the app").1 = "module App exposing (main)\n\nimport Lib exposing (answer)\n\n\
                               main : Int\nlet main = answer * 2\n"
        .into();
    write_graph(&after.0, &edited);
    write_files(&after.0, &[("base/README.md", "notes\n")]);
    let (old, new) = (
        pins(&build_project(&before.0.join("app"))),
        pins(&build_project(&after.0.join("app"))),
    );
    assert_eq!(old["base"], new["base"]);
    assert_eq!(old["lib"], new["lib"]);
    assert_ne!(old["app"].1, new["app"].1);
}

fn with_plugin(sha256: &str) -> Vec<(String, String)> {
    let mut files = graph("lib", "40");
    let lib = files.iter_mut().find(|(path, _)| path == "lib/flick.toml");
    lib.expect("lib").1 = manifest("lib", "2.0.0", "base = { path = \"../base\" }\n").replace(
        "version = \"2.0.0\"\n",
        "version = \"2.0.0\"\nvm-plugin = \"plugin\"\n",
    );
    files.push((
        "lib/plugin/vm-plugin.json".into(),
        format!(
            "{{\"identity\": {{\"id\": \"pairs\", \"version\": \"0.1.0\"}}, \"sha256\": \"{sha256}\", \
             \"vm_plugin_api\": {{\"minimum\": \"0.1.0\", \"maximum_exclusive\": \"0.2.0\"}}}}"
        ),
    ));
    files
}

#[test]
fn a_changed_plugin_pin_moves_its_package_and_dependents() {
    let before = TempDir::new("plugin-a");
    let after = TempDir::new("plugin-b");
    write_graph(&before.0, &with_plugin(&"3b".repeat(32)));
    write_graph(&after.0, &with_plugin(&"3c".repeat(32)));
    let old_builds = build_project(&before.0.join("app"));
    let (old, new) = (
        pins(&old_builds),
        pins(&build_project(&after.0.join("app"))),
    );
    let plugin = &old_builds[1].manifest.plugins[0];
    assert_eq!(
        (plugin.id.as_str(), plugin.version.as_str()),
        ("pairs", "0.1.0")
    );
    assert_eq!(plugin.sha256, [0x3b; 32]);
    assert_eq!(plugin.api, ("0.1.0".into(), "0.2.0".into()));
    assert_eq!(old["base"], new["base"]);
    for name in ["lib", "app"] {
        assert_eq!(old[name].0, new[name].0, "{name} keeps its identity");
        assert_ne!(old[name].1, new[name].1, "{name}'s snapshot moves");
        assert_ne!(old[name].2, new[name].2, "{name}'s root moves");
    }
}

#[test]
fn a_vm_plugin_without_a_pin_leaves_its_package_without_a_manifest() {
    let checkout = TempDir::new("plugin-missing");
    write_graph(&checkout.0, &with_plugin(&"3b".repeat(32)));
    fs::remove_file(checkout.0.join("lib/plugin/vm-plugin.json")).expect("the pin");
    let error = try_build_project(&checkout.0.join("app")).expect_err("no manifest");
    assert!(
        matches!(&error, PackageError::Plugin { package, .. } if package == "lib"),
        "{error}"
    );
}
