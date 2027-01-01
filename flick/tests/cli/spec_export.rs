//! `flick spec export`: the files of a spec for a checker outside Flick.

use std::fs;
use std::path::Path;

use flick_core::project::SystemDescription;
use flick_explore::tla::Map;
use serde_json::Value;
use sha2::{Digest, Sha256};

use super::agent_json::{mismatch, published};
use super::spec_policy::spec;
use crate::common::{example, flick_in};

fn described(schema: &str, file: &str) {
    let schema = published(schema);
    let file: Value = serde_json::from_str(file).expect("JSON");
    assert_eq!(mismatch(&schema, &schema, &file, "$"), None);
}

/// The map and the system of `UploadSafety`, each as its schema has it.
fn exported(dir: &Path) -> (Map, SystemDescription) {
    let [said, _] = spec(dir, &["export", "UploadSafety", "--out", "out"], 0);
    let [module, config, map, system] = ["tla", "cfg", "map.json", "system.json"].map(|kind| {
        fs::read_to_string(dir.join(format!("out/UploadSafety.{kind}"))).expect("a file")
    });
    described("tla-v1.json", &map);
    described("system-v1.json", &system);
    let map: Map = serde_json::from_str(&map).expect("a map");
    let system: SystemDescription = serde_json::from_str(&system).expect("a system");
    let digest = |text: &str| format!("{:x}", Sha256::digest(text));
    assert_eq!(
        (&map.text, &map.config),
        (&digest(&module), &digest(&config))
    );
    assert_eq!(map.system, system.digest);
    let (states, steps) = size(&map);
    let counts = format!("{states} states, {steps} steps");
    assert!(said.contains(&counts), "{said}");
    (map, system)
}

/// The states and the steps in a module.
fn size(map: &Map) -> (usize, usize) {
    let table = map.table.as_ref().expect("a table");
    (table.states, table.steps)
}

fn change(dir: &Path, file: &str, from: &str, to: &str) {
    let file = dir.join("src/Shop").join(file);
    let text = fs::read_to_string(&file).expect("read");
    assert_eq!(text.matches(from).count(), 1, "{from}");
    fs::write(&file, text.replace(from, to)).expect("write");
}

/// The rules are written once: a change of the machine or of the client is in
/// what Flick searches, in the description and in the module.
#[test]
fn an_exported_spec_follows_its_code() {
    let dir = example("verified-upload", "examples/verified-upload-export");
    let (map, system) = exported(&dir);
    assert_eq!(size(&map), (26, 26));
    assert!(map.left.is_empty() && map.sampled.is_empty());
    let shown = flick_in(&dir, &["inspect", "Shop.Rules", "--emit", "system"]);
    let shown: Vec<SystemDescription> = serde_json::from_slice(&shown.stdout).expect("systems");
    assert!(shown.contains(&system), "the command shows the same");

    change(
        &dir,
        "Client.fl",
        "if issued > 3 then",
        "if issued > 2 then",
    );
    let (fewer, _) = exported(&dir);
    assert!(size(&fewer).0 < size(&map).0);
    let refused = "on Publishing + Cancel -> reject Pending";
    change(
        &dir,
        "Upload.fl",
        "on Publishing + Cancel -> Uncertain",
        refused,
    );
    let (without, _) = exported(&dir);
    assert!(size(&without).0 < size(&fewer).0);
}

#[test]
fn a_spec_without_a_module_does_not_pass() {
    let dir = example("verified-upload", "examples/verified-upload-large");
    let small = "adapter Client.faulty\n  explore bounded { max_states 2 }";
    let export = ["export", "FaultyClient", "--out", "out"];
    let [said, _] = spec(&dir, &export, 0);
    assert!(said.contains("23 states, 22 steps"), "{said}");
    change(&dir, "Rules.fl", "adapter Client.faulty", small);
    let [said, _] = spec(&dir, &export, 1);
    assert!(said.contains("more states than `max_states`"), "{said}");
    // nobody checks the files of the spec that it was
    assert_eq!(fs::read_dir(dir.join("out")).expect("read dir").count(), 0);
}

/// TLC finds the states of such a module, and Flick has looked for none.
#[test]
fn a_module_may_have_the_rules_of_the_program() {
    let dir = example("verified-upload", "examples/verified-upload-rules");
    let small = "adapter Client.faulty\n  explore bounded { max_states 2 }";
    change(&dir, "Rules.fl", "adapter Client.faulty", small);
    let export = ["export", "FaultyClient", "--symbolic", "--out", "out"];
    let [said, _] = spec(&dir, &export, 0);
    assert!(!said.contains("states"), "{said}");
    let [module, map] = ["tla", "map.json"].map(|kind| {
        fs::read_to_string(dir.join(format!("out/FaultyClient.{kind}"))).expect("a file")
    });
    described("tla-v1.json", &map);
    let map: Map = serde_json::from_str(&map).expect("a map");
    assert!(map.table.is_none() && map.stops.is_empty());
    for n in 1..=map.inputs.len() {
        assert!(
            module.contains(&format!("\nDecide_{n}(s) ==\n")),
            "{module}"
        );
    }
}
