//! A theorem that a prover outside Flick accepted about one function, as part
//! of a [`Report`](crate::Report).
//!
//! It is of another kind than a [`Record`](crate::Record): nothing of it is
//! about a machine, and Flick cannot check it. So no replay counts it as
//! something that holds. It says what has to be run for that.

use serde::{Deserialize, Serialize};

use crate::record::Tool;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Theorem {
    /// The full name that the prover knows it by.
    pub name: String,
    pub prover: Tool,
    /// The digest of the file that states and proves it.
    pub proof: String,
    pub subject: Function,
    /// What of a run it speaks of.
    pub observes: String,
    /// From the source down, each thing that the function was turned into.
    pub artifacts: Vec<Artifact>,
    /// What has to be true besides, for it to say something of a run.
    pub assumptions: Vec<String>,
    /// The commands that make the artifacts again and check it.
    pub replay: Vec<String>,
}

/// A function of a program in one build.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    pub module: String,
    pub name: String,
    /// The address of its code with all that it reaches.
    pub code: String,
    /// The address of its body alone.
    pub body: String,
    /// The digest of what the modules of the program declare.
    pub interfaces: String,
    /// Such as `release`.
    pub profile: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Artifact {
    /// Such as `bytecode`.
    pub name: String,
    pub digest: String,
    /// Whether the theorem is about it. What was made after the last thing it
    /// is about is listed too, so that nobody takes it for covered.
    pub covered: bool,
}

impl Theorem {
    /// What the program has now in place of something that the theorem is
    /// about. `None` when it is about `subject` and `artifacts`, and then it
    /// still has to be checked.
    #[must_use]
    pub fn stale(&self, subject: &Function, artifacts: &[Artifact]) -> Option<String> {
        let then = &self.subject;
        let parts = [
            (
                "name",
                [&then.module, &then.name],
                [&subject.module, &subject.name],
            ),
            ("body", [&then.body; 2], [&subject.body; 2]),
            ("code it reaches", [&then.code; 2], [&subject.code; 2]),
            (
                "declarations",
                [&then.interfaces; 2],
                [&subject.interfaces; 2],
            ),
            ("profile", [&then.profile; 2], [&subject.profile; 2]),
        ];
        let other = parts.iter().find(|(_, then, now)| then != now);
        let other = other.map(|(part, ..)| format!("the {part} of the function"));
        other.or_else(|| {
            let covered = self.artifacts.iter().filter(|artifact| artifact.covered);
            let mut other = covered.filter(|artifact| !artifacts.contains(artifact));
            other.next().map(|artifact| format!("`{}`", artifact.name))
        })
    }

    /// What it has to say and does not.
    pub(crate) fn flaw(&self) -> Option<&'static str> {
        if !self.artifacts.iter().any(|artifact| artifact.covered) {
            return Some("nothing that it is about");
        }
        // what comes after something that is not covered is not reached either
        if !self
            .artifacts
            .is_sorted_by_key(|artifact| !artifact.covered)
        {
            return Some("a gap between the things that it is about");
        }
        if self.assumptions.is_empty() {
            return Some("no assumptions");
        }
        self.replay.is_empty().then_some("no way to check it again")
    }
}
