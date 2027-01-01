//! What the registry allows, and that the catalog says the same.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::super::{NUMBERS, PURE_VALUE};
use super::{Change, Denied, Mode, REGISTRY, Registry, Replay, Variant};

const KNOWN_TRUE: Variant = Variant {
    name: "RW-D02/literal",
    version: 1,
    profile: &PURE_VALUE,
};
const REPAIRED: Variant = Variant {
    version: 2,
    ..KNOWN_TRUE
};
const WHY: &str = "it dropped a field";

const LOG: Registry = Registry(&[
    Change::Admit(KNOWN_TRUE, Mode::Local),
    Change::Admit(KNOWN_TRUE, Mode::EGraph),
    Change::Revoke {
        name: KNOWN_TRUE.name,
        version: 1,
        why: WHY,
    },
    Change::Admit(REPAIRED, Mode::Local),
]);

fn at(version: u32) -> Registry {
    LOG.at(version).expect("a version of the log")
}

#[test]
fn a_rule_is_admitted_for_each_mode_apart() {
    let ask = |registry: Registry, mode| registry.permit(KNOWN_TRUE.name, 1, mode);
    assert_eq!(ask(at(0), Mode::Local), Err(Denied::Proposed));
    let permit = ask(at(1), Mode::Local).expect("admitted");
    assert_eq!(permit.variant(), KNOWN_TRUE);
    assert_eq!((permit.mode(), permit.registry()), (Mode::Local, 1));
    assert_eq!(ask(at(1), Mode::EGraph), Err(Denied::Mode));
    assert!(ask(at(2), Mode::EGraph).is_ok());
    assert!(ask(at(2), Mode::Local).is_ok(), "the first one stays");
    // neither another variant of the idea nor another version is meant
    for (name, version) in [("RW-D02/known", 1), ("RW-D02", 1), (KNOWN_TRUE.name, 2)] {
        let asked = at(2).permit(name, version, Mode::Local);
        assert_eq!(asked, Err(Denied::Proposed), "{name} {version}");
    }
}

#[test]
fn a_revoked_version_allows_nothing_new_and_an_old_run_is_read_as_it_was() {
    let revoked = Denied::Revoked { since: 3, why: WHY };
    for mode in [Mode::Local, Mode::EGraph] {
        assert_eq!(LOG.permit(KNOWN_TRUE.name, 1, mode), Err(revoked));
    }
    assert!(LOG.permit(KNOWN_TRUE.name, 2, Mode::Local).is_ok());

    let replay = |recorded, version| LOG.replay(recorded, KNOWN_TRUE.name, version, Mode::Local);
    assert_eq!(
        replay(1, 1),
        Ok(Replay::Revoked { since: 3, why: WHY }),
        "it was admitted then"
    );
    assert!(matches!(
        at(2).replay(1, KNOWN_TRUE.name, 1, Mode::Local),
        Ok(Replay::Stands(_))
    ));
    assert!(matches!(replay(4, 2), Ok(Replay::Stands(_))));
    // a record cannot use what came after it, or what was revoked before it
    assert_eq!(replay(1, 2), Err(Denied::Proposed));
    assert_eq!(replay(3, 1), Err(revoked));
    assert_eq!(replay(5, 2), Err(Denied::Registry { version: 5 }));
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The cells of each row that starts with a cell in code, without the marks.
fn rows(page: &str) -> Vec<Vec<String>> {
    (page.lines())
        .filter(|line| line.starts_with("| `"))
        .map(|line| {
            let line = line.trim_matches('|').replace("\\|", "\u{1}");
            line.split('|').map(|cell| cell.trim().to_owned()).collect()
        })
        .collect()
}

/// What is written as code in a cell.
fn code(cell: &str) -> Vec<&str> {
    cell.split('`').skip(1).step_by(2).collect()
}

/// The text of every file with this extension.
fn sources(dir: &Path, extension: &str, out: &mut Vec<String>) {
    for entry in fs::read_dir(dir).expect("a directory of the repository") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            sources(&path, extension, out);
        } else if path.extension().is_some_and(|found| found == extension) {
            out.push(fs::read_to_string(&path).expect("a text"));
        }
    }
}

#[test]
fn the_catalog_has_each_planned_rule_once_with_evidence_that_exists() {
    let page = root().join("docs/formal/rewrite-catalog.md");
    let page = fs::read_to_string(page).expect("the catalog");
    let planned: BTreeSet<String> = [
        ('B', 10),
        ('D', 12),
        ('N', 12),
        ('C', 12),
        ('L', 8),
        ('M', 8),
        ('O', 8),
    ]
    .into_iter()
    .flat_map(|(family, rules)| (1..=rules).map(move |n| format!("RW-{family}{n:02}")))
    .collect();
    assert_eq!(planned.len(), 70);

    let table = |is: &dyn Fn(&[String]) -> bool| -> BTreeMap<String, Vec<String>> {
        let found: Vec<_> = (rows(&page).into_iter())
            .filter(|row| row[0].starts_with("`RW-") && !row[0].contains('/') && is(row))
            .map(|mut row| (row.remove(0).trim_matches('`').to_owned(), row))
            .collect();
        let table: BTreeMap<_, _> = found.iter().cloned().collect();
        assert_eq!(table.len(), found.len(), "a rule stands twice");
        assert!(table.keys().eq(&planned), "{:?}", table.keys());
        table
    };
    let priority = |row: &[String]| row[5].parse::<u8>().is_ok();
    let rules = table(&|row| !priority(row));
    let evidence = table(&priority);

    for (id, row) in &rules {
        let [_, relation, _, needs, modes] = &row[..] else {
            panic!("{id}: {row:?}")
        };
        let relations = ["value", "every run", "may", "machine", "same search"];
        assert!(relations.contains(&&**relation), "{id}: {relation}");
        let known = ["local", "local, e-graph", "module", "engine"];
        assert!(known.contains(&&**modes), "{id}: {modes}");
        // equality saturation has no order of evaluation
        assert!(relation == "value" || !modes.contains("e-graph"), "{id}");
        for need in code(needs) {
            assert!(rules.contains_key(need), "{id} needs {need}");
        }
    }

    let passes = root().join("flick-backend-support/src/opt");
    let (mut tests, mut proofs) = (Vec::new(), Vec::new());
    sources(&passes, "rs", &mut tests);
    sources(&root().join("flick-core/src/opt"), "rs", &mut tests);
    sources(&root().join("formal/Formal"), "lean", &mut proofs);
    let theorems: BTreeSet<&str> = (proofs.iter().flat_map(|text| text.lines()))
        .filter_map(|line| line.strip_prefix("theorem ")?.split([' ', ':']).next())
        .collect();
    for (id, row) in &evidence {
        let [pass, test, lean, certificate, _] = &row[..] else {
            panic!("{id}: {row:?}")
        };
        for pass in code(pass) {
            let found = rules.contains_key(pass) || pass == "Bool" || passes.join(pass).is_file();
            assert!(found, "{id}: no pass {pass}");
        }
        assert!(pass != "—" || test == "—", "{id}: a test of no pass");
        for test in code(test) {
            let head = format!("fn {test}()");
            let found = tests.iter().any(|text| text.contains(&head));
            assert!(found, "{id}: no test {test}");
        }
        for theorem in code(lean) {
            let found = theorems
                .iter()
                .any(|name| theorem == *name || theorem.ends_with(&format!(".{name}")));
            assert!(found, "{id}: no theorem {theorem}");
        }
        let admitted = REGISTRY.0.iter().find_map(|change| match change {
            Change::Admit(variant, _) => {
                let of_rule = variant.name.starts_with(&format!("{id}/"));
                of_rule.then_some(variant.profile)
            }
            Change::Revoke { .. } => None,
        });
        let writer = match admitted {
            Some(profile) if *profile == NUMBERS => "`numbers.rs`",
            Some(_) => "`certify.rs`",
            None => "—",
        };
        assert_eq!(certificate, writer, "{id}");
    }
}

#[test]
fn what_the_catalog_calls_admitted_is_the_registry() {
    let page = root().join("docs/formal/rewrite-catalog.md");
    let page = fs::read_to_string(page).expect("the catalog");
    assert!(page.contains(&format!(
        "The registry is at version {}.",
        REGISTRY.version()
    )));
    let mut listed = Vec::new();
    for (since, change) in (1..).zip(REGISTRY.0) {
        let Change::Admit(variant, mode) = change else {
            panic!("no rule is revoked yet");
        };
        let mode = match mode {
            Mode::Local => "local",
            Mode::EGraph => "e-graph",
        };
        let (name, version) = (variant.name, variant.version);
        let keeps = variant.profile.name;
        listed.push(format!(
            "| `{name}` | {version} | `{keeps}` | {mode} | {since} | |"
        ));
    }
    let table = (page.lines())
        .skip_while(|line| !line.starts_with("| Variant | Version |"))
        .skip(2)
        .take_while(|line| !line.is_empty());
    assert_eq!(table.collect::<Vec<_>>(), listed);

    // a pass with tests and a theorem is still only proposed
    for name in ["RW-B01", "RW-L01", "RW-D02/known"] {
        for mode in [Mode::Local, Mode::EGraph] {
            assert_eq!(REGISTRY.permit(name, 1, mode), Err(Denied::Proposed));
        }
    }
}
