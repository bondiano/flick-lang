//! A real action: the package manifests of a compiled project, keyed on the
//! files its compilation reads. Cold and warm runs, a hit after an edit the
//! action does not read, a miss on each meaningful change, and every hit
//! equal to a clean run at the same snapshot.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::time::Instant;

use super::super::package_tests::{TempDir, build_project, graph, publish, write_graph};
use super::bytes;
use crate::iface::IFACE_VERSION;
use crate::ir::identity::vectors::hex;
use crate::ir::identity::{
    ActionError, ActionKey, ContentStore, DirectoryHost, StoreHost, VerifiedObject,
};
use crate::project::cache::Key;

const PROVIDER: &str = "flick:package-manifests:v1";

/// The key over every source and manifest under `base`, by its path there,
/// and the compiler's versions; the toolchain is otherwise fixed here.
fn key(base: &Path) -> ActionKey {
    let mut key = Key::default();
    let mut stack = vec![base.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).expect("a directory").flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "fl" || e == "toml") {
                let label = path.strip_prefix(base).expect("under base");
                key.add(label.to_string_lossy(), fs::read(&path).expect("a file"));
            }
        }
    }
    key.add("ir-version", flick_ir::VERSION);
    key.add("iface-version", IFACE_VERSION.to_string());
    key.action_key(PROVIDER)
}

/// Runs the action: compiles the project, keeps the objects its manifests
/// reference, and gives each package manifest as an output.
fn run<H: StoreHost>(store: &ContentStore<H>, base: &Path) -> BTreeMap<String, VerifiedObject> {
    let builds = build_project(&base.join("app"));
    publish(store, &builds);
    (builds.iter())
        .map(|build| {
            let name = build.manifest.identity.name.clone();
            (name, build.manifest.object().expect("an object"))
        })
        .collect()
}

#[test]
fn a_compilation_hits_warm_and_after_unread_edits_and_misses_on_each_change() {
    let checkout = TempDir::new("action-compile");
    let base = checkout.0.join("work");
    write_graph(&base, &graph("lib", "40"));
    let store = ContentStore::new(DirectoryHost::new(&checkout.0.join("store")));
    let mut table = Vec::new();
    let mut row = |case: &str, key: ActionKey, hit: bool, started: Instant| {
        let micros = started.elapsed().as_micros();
        table.push(format!(
            "{case:<28} {} {:<4} {micros:>9} µs",
            &hex(&key.to_wire())[8..24],
            if hit { "hit" } else { "miss" }
        ));
    };

    let started = Instant::now();
    let cold = key(&base);
    assert!(matches!(
        store.resolve_action(cold),
        Err(ActionError::Unrecorded)
    ));
    let built = run(&store, &base);
    store.publish_action(cold, &built).expect("published");
    row("cold", cold, false, started);

    let started = Instant::now();
    let warm = store.resolve_action(key(&base)).expect("a warm hit");
    row("warm", cold, true, started);
    // the clean path at the same snapshot gives the same bytes
    let clean = run(
        &ContentStore::new(DirectoryHost::new(&checkout.0.join("clean"))),
        &base,
    );
    assert_eq!(bytes(&warm.outputs), bytes(&clean));
    assert_eq!(
        warm.outputs.keys().collect::<Vec<_>>(),
        ["app", "base", "lib"]
    );

    // files the action does not read
    fs::write(base.join("base/README.md"), "# base\n").expect("a file");
    fs::write(base.join("app/notes.txt"), "later\n").expect("a file");
    let started = Instant::now();
    assert_eq!(key(&base), cold);
    assert!(store.resolve_action(cold).is_ok());
    row("README and notes edited", cold, true, started);

    let original = graph("lib", "40");
    let changes = [
        (
            "base source",
            "base/src/Base.fl",
            "let base = 40",
            "let base = 41",
        ),
        (
            "lib version",
            "lib/flick.toml",
            "version = \"2.0.0\"",
            "version = \"2.0.1\"",
        ),
        (
            "app source",
            "app/src/App.fl",
            "let main = answer",
            "let main = answer + 1",
        ),
    ];
    for (case, file, from, to) in changes {
        write_graph(&base, &original);
        let path = base.join(file);
        let text = fs::read_to_string(&path).expect("a file");
        assert!(text.contains(from), "{case}");
        fs::write(&path, text.replace(from, to)).expect("an edit");
        let started = Instant::now();
        let edited = key(&base);
        assert_ne!(edited, cold, "{case}");
        assert!(
            matches!(store.resolve_action(edited), Err(ActionError::Unrecorded)),
            "{case} misses"
        );
        let rebuilt = run(&store, &base);
        assert_ne!(bytes(&rebuilt), bytes(&built), "{case}");
        store.publish_action(edited, &rebuilt).expect("published");
        row(case, edited, false, started);
        assert_eq!(
            bytes(&store.resolve_action(edited).expect("a hit").outputs),
            bytes(&rebuilt)
        );
    }

    // back to the first snapshot: its result answers again
    write_graph(&base, &original);
    let started = Instant::now();
    let back = store.resolve_action(key(&base)).expect("the first result");
    row("first snapshot again", cold, true, started);
    assert_eq!(bytes(&back.outputs), bytes(&built));
    println!("{}", table.join("\n"));
}
