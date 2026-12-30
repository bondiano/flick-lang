//! What a condition needs to pass: `--require` for all of them, and the file
//! of `--policy` for those that it names:
//!
//! ```toml
//! [UploadSafety]
//! resolution = "finite"
//! "one outstanding commit" = { require = "finite", states = 26 }
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use flick_explore::Evidence;
use serde::Deserialize;

use crate::args::{NeedArguments, Required};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(
    untagged,
    expecting = "expected \"bounded\", \"finite\" or { require = \"finite\", states = 26 }"
)]
enum Need {
    Kind(Required),
    Scope(Scope),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    require: Required,
    /// The search has to reach as many, so that a smaller one is noticed.
    states: usize,
}

/// The conditions by their spec.
type Needs = BTreeMap<String, BTreeMap<String, Need>>;

pub struct Policy {
    /// For the conditions that the file does not name.
    require: Required,
    /// Whether the user asked for something, so that nothing is not enough.
    asked: bool,
    needs: Needs,
    checked: BTreeSet<(String, String)>,
}

impl Policy {
    /// An error says what is wrong with the file.
    pub fn read(arguments: &NeedArguments) -> Result<Policy, String> {
        let needs = arguments.policy.as_deref().map(read).transpose()?;
        Ok(Policy {
            require: arguments.require.unwrap_or(Required::Bounded),
            asked: arguments.require.is_some() || needs.is_some(),
            needs: needs.unwrap_or_default(),
            checked: BTreeSet::new(),
        })
    }

    /// Why this evidence of a condition is not enough. None when it is.
    pub fn lacks(&mut self, spec: &str, name: &str, evidence: &Evidence) -> Option<String> {
        self.checked.insert((spec.to_owned(), name.to_owned()));
        let need = self.needs.get(spec).and_then(|names| names.get(name));
        let (require, states) = match need {
            None => (self.require, 0),
            Some(Need::Kind(require)) => (*require, 0),
            Some(Need::Scope(scope)) => (scope.require, scope.states),
        };
        let (is, reached) = match evidence {
            Evidence::FiniteGraph { graph } => (Required::Finite, graph.states),
            Evidence::BoundedSearch { graph, .. } => (Required::Bounded, graph.states),
            // it is of one run
            Evidence::Trace { .. } => (Required::Bounded, 0),
            other => {
                let value = serde_json::to_value(other).expect("JSON");
                let kind = value["kind"].as_str().unwrap_or_default();
                return Some(format!("`{kind}` does not pass"));
            }
        };
        if is < require {
            Some("a search of every state and input is required".into())
        } else if reached < states {
            Some(format!("{states} states are required, not {reached}"))
        } else {
            None
        }
    }

    /// The required conditions that were not checked at all.
    pub fn unchecked(&self) -> Vec<String> {
        let all = self.needs.iter();
        let all = all.flat_map(|(spec, names)| names.keys().map(move |name| (spec, name)));
        let left = all.filter(|(spec, name)| {
            !(self.checked).contains(&((*spec).to_owned(), (*name).to_owned()))
        });
        let left: Vec<_> = left.map(|(spec, name)| format!("{spec}: {name}")).collect();
        if left.is_empty() && self.asked && self.checked.is_empty() {
            return vec!["any condition".into()];
        }
        left
    }
}

fn read(file: &Path) -> Result<Needs, String> {
    let shown = file.display();
    let text = fs::read_to_string(file).map_err(|e| format!("cannot read `{shown}`: {e}"))?;
    let needs: Needs = toml::from_str(&text)
        .map_err(|e| format!("cannot use `{shown}`: {}", e.to_string().trim_end()))?;
    if needs.values().all(BTreeMap::is_empty) {
        return Err(format!("`{shown}` names no condition"));
    }
    Ok(needs)
}
