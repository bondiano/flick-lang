//! `examples/traced-upload`: the uploader beside its machine, the same with
//! one fault at a time, and the record of a run with one.

use std::collections::BTreeMap;

use super::spec_trace::{check, digest, record};
use crate::common::{example, flick_in};

/// The conditions of each spec that do not hold, and why where a step has no
/// match.
const FAULTS: [(&str, &[&str]); 10] = [
    ("UploadRules", &[]),
    ("UploaderFollows", &[]),
    ("LateRename", &["every step has a match", "LateStore"]),
    ("EarlyAnswer", &["every step has a match", "OtherOutcome"]),
    ("AnyAnswer", &["every step has a match", "OtherDecision"]),
    ("WrongName", &["every step has a match", "OtherAttempt"]),
    ("HastyCommand", &["every step has a match", "OtherDecision"]),
    ("LateCommand", &["every step has a match", "OtherDecision"]),
    ("TwoEnds", &["every step has a match", "SecondEnd"]),
    // every step has a match, and nothing comes of it
    (
        "SilentRetry",
        &[
            "what is hidden comes to an end",
            "Matched",
            "an answer or none",
        ],
    ),
];

#[test]
fn the_uploader_follows_its_machine_and_each_fault_is_found() {
    let dir = example("traced-upload", "examples/simulation");
    let out = flick_in(&dir, &["spec", "verify"]);
    let said = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{out:?}");

    let mut found = BTreeMap::<&str, Vec<&str>>::new();
    let mut spec = "";
    for line in said.lines() {
        if let Some((name, "Shop.Rules")) = line.split_once(" in ") {
            spec = name;
            found.entry(spec).or_default();
        } else if let Some(condition) = line.strip_prefix("  FAIL      ") {
            found.entry(spec).or_default().push(condition);
        } else if let Some((_, state)) = line.split_once("does not hold in ") {
            let why = state.rsplit_once("why = ").map_or(state, |(_, why)| why);
            let why = why.trim_end_matches([' ', '}', '`']);
            found.entry(spec).or_default().push(why);
        }
    }
    let wanted = FAULTS.map(|(spec, why)| (spec, why.to_vec()));
    assert_eq!(found, BTreeMap::from(wanted), "{said}");

    // what is proved of the machine holds of whoever follows it
    let out = flick_in(
        &dir,
        &["spec", "verify", "UploadRules", "--backend", "proof"],
    );
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{said}");
    assert_eq!(said.matches("  proved    ").count(), 3, "{said}");
}

/// A record shows the first three faults. It has no line for a directory that
/// is removed twice, nor for a rename that is tried again in silence.
#[test]
fn a_faulty_record_is_refused_at_its_first_step() {
    let dir = example("traced-upload", "examples/simulation-records");
    let run = record(&dir, &digest(&dir, "Shop.Upload"));
    let lines: Vec<&str> = run.lines().collect();
    let late = (lines.iter())
        .position(|line| line.contains("\"Late\""))
        .expect("a late answer");
    let refused = (lines.iter())
        .position(|line| line.contains("Denied Pending"))
        .expect("a refusal");
    let recorded = |lines: &[String]| {
        let end = format!(
            "{{\"_tag\":\"End\",\"_0\":{{\"lines\":{},\"turns\":10}}}}",
            lines.len() - 2
        );
        [&lines[..lines.len() - 1], &[end, String::new()]]
            .concat()
            .join("\n")
    };
    let owned = || lines.iter().map(ToString::to_string).collect::<Vec<_>>();
    assert_eq!(recorded(&owned()), run, "the record that is changed below");

    let mut swapped = owned();
    swapped[refused - 1] = swapped[refused - 1].replace("rename-1", "rename-2");

    // the late answer is taken for one to the second rename
    let mut stale = owned();
    stale[late + 1] = stale[late + 1].replace("rename-2", "rename-1");
    stale.remove(late);

    let mut hasty = owned();
    let sent = "{\"_tag\":\"Sent\",\"_0\":{\"attempt\":\"rename-3\",\"command\":2,\"turn\":6}}";
    hasty.insert(refused + 1, sent.to_owned());

    let faults = [
        (
            swapped,
            "line 8, turn 5: an outcome",
            "no such attempt was sent",
        ),
        (
            stale,
            "line 14, turn 9: an outcome",
            "it is late: it has its outcome already",
        ),
        (
            hasty,
            "line 10, turn 6: a command",
            "that turn asked for no such command",
        ),
    ];
    for (lines, place, why) in faults {
        let said = check(&dir, &recorded(&lines), &[], 1);
        assert!(said.contains(place) && said.contains(why), "{said}");
    }
}
