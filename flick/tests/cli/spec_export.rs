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
    let counts = format!("{} states, {} steps", map.states, map.steps);
    assert!(said.contains(&counts), "{said}");
    (map, system)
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
    assert_eq!((map.states, map.steps), (26, 26));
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
    assert!(fewer.states < map.states);
    let refused = "on Publishing + Cancel -> reject Pending";
    change(
        &dir,
        "Upload.fl",
        "on Publishing + Cancel -> Uncertain",
        refused,
    );
    let (without, _) = exported(&dir);
    assert!(without.states < fewer.states);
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
