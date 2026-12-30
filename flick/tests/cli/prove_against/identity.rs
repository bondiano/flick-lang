//! What the event says a comparison is of: two reports with the same
//! identities are of the same sources, compiler and scope.

use std::fs;

use serde_json::{Value, json};

use super::{Repository, compare_json, event, git, main_of};

const LIB: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
const LOW: &str = "module Low exposing (low)\n\nlow : Int -> Int\nlet low n = n\n";

/// A project `apps/shop` that takes a module of the library beside it and a
/// file of the host.
fn shop(name: &str) -> Repository {
    let repository = Repository::new(name);
    let library = format!("{LIB}\n[dependencies]\nlow = {{ path = \"../low\" }}\n");
    let main = format!(
        "{}\nouter : Int -> Int\nforeign pure outer from \"./host.mjs\" \"outer\"\n",
        main_of("Low.low (outer n)").replace("(f)\n", "(f)\n\nimport Low\n")
    );
    for (path, text) in [
        ("apps/shop/flick.toml", &*library),
        ("apps/shop/flick.lock", "version = 1\n"),
        ("apps/shop/src/App/Main.fl", &main),
        (
            "apps/shop/src/App/host.mjs",
            "export const outer = (n) => n;\n",
        ),
        (
            "apps/low/flick.toml",
            &format!("{LIB}\n[package]\nname = \"low\"\nversion = \"0.1.0\"\n"),
        ),
        ("apps/low/src/Low.fl", LOW),
        ("apps/shop/package.json", "{}\n"),
        ("pnpm-lock.yaml", "lockfileVersion: '9.0'\n"),
        ("README.md", "a shop\n"),
    ] {
        repository.write(path, text);
    }
    repository.commit("v1");
    repository
}

fn compared(repository: &Repository) -> Value {
    let args = ["prove", "--against", "v1", "--diagnostics", "json"];
    event(&repository.run("apps/shop", &args))
}

fn digest(event: &Value) -> &str {
    let digest = event["candidate"]["digest"].as_str().expect("a digest");
    let hex = digest.strip_prefix("sha256:").expect("its algorithm");
    assert!(hex.len() == 64 && hex.bytes().all(|b| b.is_ascii_hexdigit()));
    digest
}

#[test]
fn the_digest_is_of_the_files_and_not_of_where_or_when_they_are_read() {
    let here = shop("against_digest_here");
    let first = compared(&here);
    assert_eq!(first["candidate"]["dirty"], false, "{first}");
    assert_eq!(compared(&here), first);
    let there = shop("against_digest_there_too");
    assert_eq!(digest(&compared(&there)), digest(&first));
    // from another directory, of one file, with a file that nobody reads
    here.write("README.md", "another shop\n");
    let args = ["--project", "apps/shop", "apps/shop/src/App/Main.fl"];
    let narrow = compare_json(&here, &args);
    assert_eq!(digest(&narrow), digest(&first));
    assert_eq!(narrow["candidate"]["dirty"], true);
    assert_eq!(
        first["scope"],
        json!({ "project": "apps/shop", "paths": [] })
    );
    let one = json!({ "project": "apps/shop", "paths": ["src/App/Main.fl"] });
    assert_eq!(narrow["scope"], one);
    // the commit of the working tree is its own
    here.commit("v2");
    let last = compared(&here);
    assert_eq!(digest(&last), digest(&first));
    let head = git(&here.dir, &["rev-parse", "v2"]);
    assert_eq!(last["candidate"]["commit"], head.trim());
    assert_ne!(last["candidate"]["commit"], last["baseline"]["commit"]);
}

#[test]
fn one_byte_of_what_is_read_gives_another_digest() {
    let repository = shop("against_digest_byte");
    let first = compared(&repository);
    let mut seen = vec![digest(&first).to_owned()];
    for path in [
        "apps/shop/flick.toml",
        "apps/shop/flick.lock",
        "apps/shop/src/App/Main.fl",
        "apps/shop/src/App/host.mjs",
        "apps/low/src/Low.fl",
        "apps/shop/package.json",
        "pnpm-lock.yaml",
    ] {
        let file = repository.dir.join(path);
        let mut text = fs::read_to_string(&file).expect("a file");
        text.push('\n');
        repository.write(path, &text);
        let changed = compared(&repository);
        let digest = digest(&changed).to_owned();
        assert!(!seen.contains(&digest), "{path}");
        seen.push(digest);
    }
}
