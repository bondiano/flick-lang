//! What a condition needs to pass: `--require` for all of them, and the file
//! of `--policy` for those that it names:
//!
//! ```toml
//! [UploadSafety]
//! resolution = "finite"
//! "one outstanding commit" = { require = "finite", states = 26 }
//! ```
//!
//! A table is for every spec of this name. One that also has the module, as
//! `["App.Rules.UploadSafety"]`, is for that spec instead.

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
    /// The conditions, each after the module and the name of its spec.
    checked: BTreeSet<[String; 3]>,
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

    /// The name of the table for a spec.
    fn table(&self, module: &str, spec: &str) -> Option<&str> {
        let whole = format!("{module}.{spec}");
        let own = (self.needs.get_key_value(&whole)).or_else(|| self.needs.get_key_value(spec));
        own.map(|(table, _)| &**table)
    }

    /// Why this evidence of a condition is not enough. None when it is.
    /// `spec` has its module before it.
    pub fn lacks(
        &mut self,
        [module, spec]: [&str; 2],
        name: &str,
        evidence: &Evidence,
    ) -> Option<String> {
        self.checked.insert([module, spec, name].map(str::to_owned));
        let table = self.table(module, spec);
        let need = table.and_then(|table| self.needs[table].get(name));
        let (require, states) = match need {
            None => (self.require, 0),
            Some(Need::Kind(require)) => (*require, 0),
            Some(Need::Scope(scope)) => (scope.require, scope.states),
        };
        let (is, reached) = match evidence {
            Evidence::FiniteGraph { graph } => (Required::Finite, graph.states),
            Evidence::Inductive { .. } => (Required::Finite, usize::MAX),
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

    /// The required conditions that were not checked at all. `specs` are those
    /// of the run, each after its module.
    pub fn unchecked<'s>(&'s self, specs: impl Iterator<Item = [&'s str; 2]>) -> Vec<String> {
        // a recorded run is of a machine, and has no spec
        let checked = self.checked.iter();
        let specs: BTreeSet<_> = specs
            .chain(checked.map(|[module, spec, _]| [&**module, &**spec]))
            .collect();
        let mut left = Vec::new();
        for (table, names) in &self.needs {
            let own: Vec<_> = (specs.iter())
                .filter(|[module, spec]| self.table(module, spec) == Some(table))
                .collect();
            for name in names.keys() {
                if own.is_empty() {
                    left.push(format!("{table}: {name}"));
                }
                for [module, spec] in &own {
                    let whole = [*module, *spec, name].map(str::to_owned);
                    if !self.checked.contains(&whole) {
                        left.push(format!("{spec} in {module}: {name}"));
                    }
                }
            }
        }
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
