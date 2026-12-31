//! Where the source has the states and the rules that a graph names. It is
//! kept apart from the graph, which says the same after a change of layout.

use std::collections::BTreeMap;

use flick_ir::Span;
use flick_spec::Machine;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::source::{SourceFile, SourceMap};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MachineSource {
    pub file: String,
    /// The SHA-256 of the text that the places are of. In another text they
    /// say nothing.
    pub digest: String,
    pub states: BTreeMap<String, Range>,
    pub rules: BTreeMap<String, RuleRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleRange {
    #[serde(flatten)]
    pub all: Range,
    /// The condition of the rule.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub when: Option<Range>,
}

/// As the language server protocol has one: counted from zero, a character
/// is a unit of UTF-16, and `end` is the place after the last one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

impl Range {
    pub(super) fn of(file: &SourceFile, span: Span) -> Self {
        let [start, end] = [span.start, span.end].map(|at| {
            let (line, character) = file.utf16_position(at);
            Position { line, character }
        });
        Range { start, end }
    }
}

impl MachineSource {
    /// None for a machine without a place in one of `sources`.
    pub fn new(machine: &Machine, sources: &SourceMap) -> Option<Self> {
        let outline = &machine.outline;
        let file = sources.get(outline.states.first()?.at.0?.file);
        let range = |span: Span| Range::of(file, span);
        let states = (outline.states.iter())
            .filter_map(|state| Some((state.name.clone(), range(state.at.0?))))
            .collect();
        let rules = (outline.rules.iter())
            .filter_map(|rule| {
                let (all, when) = (range(rule.at.0?), rule.when_at.0.map(range));
                Some((rule.id.clone(), RuleRange { all, when }))
            })
            .collect();
        Some(MachineSource {
            file: file.path.clone(),
            digest: format!("{:x}", Sha256::digest(file.text.as_bytes())),
            states,
            rules,
        })
    }
}
