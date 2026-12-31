//! What the last check of a project recorded that a module depends on, and
//! what depends on it. Reads a saved graph and asks nothing anew.

use std::collections::{HashMap, HashSet, VecDeque};

use serde::Serialize;

use super::Checking;
use super::facts::{Site, Source};
use super::queries::{CHECKED, LOWERED};
use super::report::Question;
use crate::query::{Edges, Graph, Query};

/// How many questions a walk goes to in each direction.
const MOST: usize = 2000;

/// The questions around one module. An edge goes from an answer to what its
/// provider read; the query of its end says what kind of read it is.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Dependencies {
    pub module: String,
    /// What the check of the module stands on, the nearest first.
    pub reads: Vec<Asked>,
    /// What stands on the module, the nearest first.
    pub read_by: Vec<Asked>,
    /// There is more than these lists hold.
    pub truncated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Asked {
    /// Names the question in the edges of the others.
    pub id: String,
    #[serde(flatten)]
    pub question: Question,
    /// The answer is that there is no such module.
    #[serde(skip_serializing_if = "is_false")]
    pub absent: bool,
    /// The ends of its edges: in `reads` in the order they were read, in
    /// `read-by` by name.
    pub edges: Vec<String>,
}

#[allow(clippy::trivially_copy_pass_by_ref)]
fn is_false(value: &bool) -> bool {
    !*value
}

impl Question {
    fn id(&self) -> String {
        let by = (self.by.as_ref()).map_or_else(String::new, |by| format!(" by {by}"));
        format!("{} {}{by}", self.query, self.of)
    }
}

/// What the saved `graph` tells of `module`; `None` when it is no graph, or
/// has no check of such a module.
pub fn dependencies(graph: &[u8], module: &str) -> Option<Dependencies> {
    let edges = Graph::restore(graph)?.edges();
    let source = <Source as Query<Checking<'_>>>::NAME;
    let names: HashMap<&str, &str> = (edges.nodes.iter())
        .filter(|node| node.query == source)
        .filter_map(|node| Some((&*node.key, str::from_utf8(node.inline.as_deref()?).ok()?)))
        .collect();
    let name = |path: &str| names.get(path).map(|&name| name.to_owned());
    let questions: Vec<Question> = (edges.nodes.iter())
        .map(|node| Question::of(&node.query, &node.key, &name))
        .collect();
    let roots: Vec<usize> = (questions.iter().enumerate())
        .filter(|(_, q)| q.of == module && (q.query == CHECKED || q.query == LOWERED))
        .map(|(at, _)| at)
        .collect();
    if roots.is_empty() {
        return None;
    }
    let forward: Vec<Vec<usize>> = edges.nodes.iter().map(|node| node.reads.clone()).collect();
    let mut backward = vec![Vec::new(); forward.len()];
    for (reader, reads) in forward.iter().enumerate() {
        for &read in reads {
            backward[read].push(reader);
        }
    }
    for readers in &mut backward {
        readers.sort_by_key(|&at| &questions[at]);
    }
    let walk = Walk {
        edges: &edges,
        questions: &questions,
    };
    let (reads, more) = walk.from(&roots, &forward);
    let (read_by, most) = walk.from(&roots, &backward);
    Some(Dependencies {
        module: module.to_owned(),
        reads,
        read_by,
        truncated: more || most,
    })
}

struct Walk<'a> {
    edges: &'a Edges,
    questions: &'a [Question],
}

impl Walk<'_> {
    /// The questions that `next` leads to from `roots`, the nearest first,
    /// and whether some were left out.
    fn from(&self, roots: &[usize], next: &[Vec<usize>]) -> (Vec<Asked>, bool) {
        let mut seen: HashSet<usize> = roots.iter().copied().collect();
        let mut left: VecDeque<usize> = roots.iter().copied().collect();
        let mut found = Vec::new();
        while let Some(at) = left.pop_front() {
            if found.len() == MOST {
                return (found, true);
            }
            found.push(Asked {
                id: self.questions[at].id(),
                question: self.questions[at].clone(),
                absent: self.is_absent(at),
                edges: (next[at].iter())
                    .map(|&to| self.questions[to].id())
                    .collect(),
            });
            left.extend(next[at].iter().copied().filter(|&to| seen.insert(to)));
        }
        (found, false)
    }

    fn is_absent(&self, at: usize) -> bool {
        let node = &self.edges.nodes[at];
        node.query == <Site as Query<Checking<'_>>>::NAME
            && <Site as Query<Checking<'_>>>::fingerprint(&None) == Some(node.fingerprint)
    }
}
