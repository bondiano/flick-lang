//! The manifest of the pairs of revisions, and what is wrong with it.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub(super) struct Manifest {
    pub(super) schema_version: u32,
    pub(super) cases: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub(super) struct Case {
    pub(super) id: String,
    /// The function, with its module.
    pub(super) compare: String,
    /// Of a pair whose functions are compared.
    pub(super) obligations: Option<Obligations>,
    pub(super) outcome: Outcome,
    /// Why nothing is asked of the others.
    pub(super) reason: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Obligations {
    pub(super) own: Own,
    pub(super) domain: Status,
    pub(super) guarantee: Status,
    pub(super) body: Status,
}

#[derive(Deserialize, Debug, Clone, PartialEq)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub(super) enum Own {
    Proved,
    /// The first error of the revision `in`, and an input it happens at.
    Refuted {
        #[serde(rename = "in")]
        revision: Revision,
        code: String,
        at: Vec<i64>,
    },
    EmptyDomain,
    Refused,
    Exhausted,
}

#[derive(Deserialize, Debug, Clone, PartialEq)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub(super) enum Status {
    Proved,
    /// The arguments, then for `guarantee` the result the new promise allows;
    /// for `body` also what each revision returns there.
    Refuted {
        at: Vec<i64>,
        values: Option<[i64; 2]>,
    },
    Refused,
    Exhausted,
    NotChecked,
}

#[derive(Deserialize, Debug, Clone, Copy, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Outcome {
    Preserved,
    Changed,
    Incomplete,
}

#[derive(Deserialize, Debug, Clone, Copy, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Revision {
    Baseline,
    Candidate,
}

impl Revision {
    pub(super) fn directory(self) -> &'static str {
        match self {
            Revision::Baseline => "baseline",
            Revision::Candidate => "candidate",
        }
    }
}

impl Outcome {
    pub(super) fn word(self) -> &'static str {
        match self {
            Outcome::Preserved => "preserved",
            Outcome::Changed => "changed",
            Outcome::Incomplete => "incomplete",
        }
    }
}

impl Own {
    /// What `flick prove` reports of the baseline and of the candidate.
    pub(super) fn codes(&self) -> [Option<&str>; 2] {
        match self {
            Own::Proved => [None, None],
            Own::Refuted { revision, code, .. } => match revision {
                Revision::Baseline => [Some(code), None],
                Revision::Candidate => [None, Some(code)],
            },
            Own::EmptyDomain => [Some("FLICK-T146"); 2],
            Own::Refused => [Some("FLICK-T082"); 2],
            Own::Exhausted => [Some("FLICK-T084"); 2],
        }
    }
}

impl Obligations {
    pub(super) fn others(&self) -> [(&'static str, &Status); 3] {
        [
            ("domain", &self.domain),
            ("guarantee", &self.guarantee),
            ("body", &self.body),
        ]
    }

    /// Each as `flick prove --against` writes it.
    pub(super) fn words(&self) -> [(&'static str, &'static str); 4] {
        let own = match self.own {
            Own::Proved => "proved",
            Own::Refuted { .. } => "refuted",
            Own::EmptyDomain => "empty-domain",
            Own::Refused => "refused",
            Own::Exhausted => "exhausted",
        };
        let [domain, guarantee, body] = self.others().map(|(name, status)| {
            let word = match status {
                Status::Proved => "proved",
                Status::Refuted { .. } => "refuted",
                Status::Refused => "refused",
                Status::Exhausted => "exhausted",
                Status::NotChecked => "not-checked",
            };
            (name, word)
        });
        [("own", own), domain, guarantee, body]
    }

    /// The outcomes these results allow. A candidate that breaks its own
    /// contract changed only what the baseline allowed, which a run decides.
    fn outcomes(&self) -> &'static [Outcome] {
        let refuted = |status: &Status| matches!(status, Status::Refuted { .. });
        match &self.own {
            Own::Refuted {
                revision: Revision::Candidate,
                ..
            } => &[Outcome::Changed, Outcome::Incomplete],
            Own::Refuted { .. } | Own::EmptyDomain => &[Outcome::Incomplete],
            _ if self.others().iter().any(|(_, status)| refuted(status)) => &[Outcome::Changed],
            Own::Proved if self.others().iter().all(|(_, s)| **s == Status::Proved) => {
                &[Outcome::Preserved]
            }
            _ => &[Outcome::Incomplete],
        }
    }
}

/// What is wrong with the manifest itself, given the directories beside it.
pub(super) fn problems(manifest: &Manifest, directories: &BTreeSet<String>) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    if manifest.schema_version != 1 {
        out.push("unknown schema version".to_owned());
    }
    for case in &manifest.cases {
        let id = &case.id;
        if !seen.insert(id.clone()) {
            out.push(format!("{id}: the ID is used twice"));
        }
        if !directories.contains(id) {
            out.push(format!("{id}: no such directory"));
        }
        let Some(obligations) = &case.obligations else {
            if case.reason.is_none() {
                out.push(format!("{id}: no results and no reason"));
            }
            continue;
        };
        if case.reason.is_some() {
            out.push(format!("{id}: its results are the reason"));
        }
        if !obligations.outcomes().contains(&case.outcome) {
            out.push(format!(
                "{id}: the outcome does not follow from the results"
            ));
        }
        let stopped = matches!(obligations.own, Own::Refuted { .. } | Own::EmptyDomain);
        for (name, status) in obligations.others() {
            if (*status == Status::NotChecked) != stopped {
                out.push(format!(
                    "{id}: `{name}` is checked exactly when `own` allows it"
                ));
            }
            if let Status::Refuted { values, .. } = status
                && values.is_some() != (name == "body")
            {
                out.push(format!("{id}: only `body` returns values, and it must"));
            }
        }
    }
    out.extend(
        (directories.iter().filter(|d| !seen.contains(*d))).map(|d| format!("{d}: no case")),
    );
    out
}

pub(super) fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/revisions")
}

pub(super) fn corpus() -> (String, BTreeSet<String>) {
    let text = fs::read_to_string(root().join("manifest.json")).expect("the manifest");
    let directories = (fs::read_dir(root()).expect("the corpus"))
        .map(|entry| entry.expect("an entry"))
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().into_string().expect("a UTF-8 name"))
        .collect();
    (text, directories)
}

#[test]
fn a_manifest_that_skips_or_repeats_a_case_is_rejected() {
    let (text, directories) = corpus();
    let after = |from: &str, to: &str| {
        assert!(text.contains(from), "{from}");
        let manifest = serde_json::from_str(&text.replacen(from, to, 1)).expect("a manifest");
        problems(&manifest, &directories)
    };
    assert_eq!(
        after("\"id\": \"bool-decision\"", "\"id\": \"simplified-branch\""),
        [
            "simplified-branch: the ID is used twice",
            "bool-decision: no case"
        ]
    );
    assert_eq!(
        after("\"outcome\": \"preserved\"", "\"outcome\": \"changed\""),
        ["simplified-branch: the outcome does not follow from the results"]
    );
    assert_eq!(
        after("\"domain\": \"proved\"", "\"domain\": \"not-checked\""),
        [
            "simplified-branch: the outcome does not follow from the results",
            "simplified-branch: `domain` is checked exactly when `own` allows it"
        ]
    );
    assert_eq!(
        after(", \"values\": [0, 1]", ""),
        ["wrong-result: only `body` returns values, and it must"]
    );
    let mut manifest: Manifest = serde_json::from_str(&text).expect("a manifest");
    manifest.cases[0].obligations = None;
    assert_eq!(
        problems(&manifest, &directories),
        ["simplified-branch: no results and no reason"]
    );
    manifest.cases.remove(0);
    assert_eq!(
        problems(&manifest, &directories),
        ["simplified-branch: no case"]
    );
}
