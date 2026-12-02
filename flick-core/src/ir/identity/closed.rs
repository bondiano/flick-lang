//! Runtime reference groups. Graph edges come solely from the supported
//! executable body projection, independently of inference and inlining.
use std::collections::{BTreeMap, BTreeSet};

use ciborium::Value;
use flick_ir::{ItemKind, Module};

use super::{BodyHash, canonical_body, frame};

/// A runtime value's locked package, qualified module, and declaration name.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ValueId {
    pub origin: String,
    pub module: String,
    pub name: String,
}

impl ValueId {
    pub(super) fn new(
        origins: &BTreeMap<String, String>,
        module: &str,
        name: &str,
    ) -> Option<Self> {
        Some(Self {
            origin: origins.get(module)?.clone(),
            module: module.into(),
            name: name.into(),
        })
    }

    pub(super) fn wire(&self) -> Value {
        Value::Array(vec![
            self.origin.as_str().into(),
            self.module.as_str().into(),
            self.name.as_str().into(),
        ])
    }
}

/// BLAKE3-256 of a complete framed code group.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct CodeHash([u8; 32]);

impl CodeHash {
    /// Digest in standard BLAKE3 byte order.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// An immutable group and the position of a member in logical-ID order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CodeRef {
    pub group: CodeHash,
    pub member: u32,
}

struct Definition {
    body: BodyHash,
    reads: BTreeSet<ValueId>,
}

/// Closes canonical value bodies over the runtime code-reference graph.
///
/// A missing, unsupported or ambiguous definition withholds its own reference
/// and that of every dependent. An independent complete component can be used.
/// Code references describe immutable code, never the state of an initializer.
pub fn closed_code(
    modules: &[Module],
    origins: &BTreeMap<String, String>,
) -> BTreeMap<ValueId, CodeRef> {
    visit_code_groups(modules, origins, |_, _| {})
}

/// Visits the canonical bytes of each complete group in dependency order and
/// returns its declaration-to-member mapping. A store can publish each group
/// before publishing any group that refers to it.
pub fn visit_code_groups(
    modules: &[Module],
    origins: &BTreeMap<String, String>,
    mut visit: impl FnMut(CodeHash, &[u8]),
) -> BTreeMap<ValueId, CodeRef> {
    let mut defs = BTreeMap::new();
    let mut duplicates = BTreeSet::new();
    for module in modules {
        for item in &module.items {
            let ItemKind::Value { name, .. } = &item.kind else {
                continue;
            };
            let Some(id) = ValueId::new(origins, &module.name, name) else {
                continue;
            };
            let def = canonical_body(item, origins).map(|local| Definition {
                body: local.hash(),
                reads: local.references,
            });
            if defs.insert(id.clone(), def).is_some() {
                duplicates.insert(id);
            }
        }
    }
    defs.retain(|id, _| !duplicates.contains(id));
    let ids: Vec<_> = defs.keys().cloned().collect();
    let indices: BTreeMap<_, _> = ids.iter().enumerate().map(|(i, id)| (id, i)).collect();
    let definitions: Vec<_> = defs.into_values().collect();
    let edges: Vec<Vec<usize>> = definitions
        .iter()
        .map(|def| {
            def.as_ref()
                .into_iter()
                .flat_map(|d| d.reads.iter().filter_map(|r| indices.get(r).copied()))
                .collect()
        })
        .collect();
    let mut closed = BTreeMap::new();
    for group in components(&edges) {
        let local: BTreeMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(slot, &i)| (&ids[i], slot))
            .collect();
        let member = |&i: &usize| {
            let def = definitions[i].as_ref()?;
            let read = |id: &ValueId| {
                if let Some(&slot) = local.get(id) {
                    Some(Value::Array(vec![
                        0.into(),
                        u32::try_from(slot).ok()?.into(),
                    ]))
                } else {
                    let r: &CodeRef = closed.get(id)?;
                    Some(Value::Array(vec![
                        1.into(),
                        Value::Bytes(r.group.0.into()),
                        r.member.into(),
                    ]))
                }
            };
            let refs = def.reads.iter().map(read).collect::<Option<Vec<_>>>()?;
            Some(Value::Array(vec![
                ids[i].wire(),
                Value::Bytes(def.body.as_bytes().to_vec()),
                Value::Array(refs),
            ]))
        };
        let Some(members) = group.iter().map(member).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let Some(bytes) = frame("flick:code-group:v1", Value::Array(members)) else {
            continue;
        };
        let hash = CodeHash(*blake3::hash(&bytes).as_bytes());
        visit(hash, &bytes);
        for (index, &i) in group.iter().enumerate() {
            if let Ok(member) = u32::try_from(index) {
                closed.insert(
                    ids[i].clone(),
                    CodeRef {
                        group: hash,
                        member,
                    },
                );
            }
        }
    }
    closed
}

/// Kosaraju on the reverse graph first yields callee components before their
/// callers. Heap stacks bound native stack use even for a long import chain.
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut reverse = vec![vec![]; edges.len()];
    for (from, targets) in edges.iter().enumerate() {
        for &target in targets {
            reverse[target].push(from);
        }
    }
    let mut seen = vec![false; edges.len()];
    let mut order = Vec::new();
    for start in 0..edges.len() {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        let mut stack = vec![(start, 0)];
        while let Some((v, next)) = stack.last_mut() {
            if let Some(&w) = reverse[*v].get(*next) {
                *next += 1;
                if !std::mem::replace(&mut seen[w], true) {
                    stack.push((w, 0));
                }
            } else {
                order.push(*v);
                stack.pop();
            }
        }
    }
    seen.fill(false);
    let mut groups = Vec::new();
    for start in order.into_iter().rev() {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![start];
        while let Some(v) = stack.pop() {
            group.push(v);
            for &w in &edges[v] {
                if !std::mem::replace(&mut seen[w], true) {
                    stack.push(w);
                }
            }
        }
        group.sort_unstable();
        groups.push(group);
    }
    groups
}
