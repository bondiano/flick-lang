//! Deterministic runtime SCC addressing for recursive code groups (`"flick:code-group:v1"`).
//!
//! Condenses the complete runtime code-reference graph — top-level values, self-recursion,
//! local `Stmt::Fun rec` bodies, explicit dictionaries (`Dict::Value`), and class instances
//! (`Dict::Instance` -> `ItemKind::Instance`, including superclasses, defaults, and derived
//! evidence) — into strongly connected components using iterative Kosaraju, strictly decoupled
//! from type-inference groups and module import levels.
//!
//! Each SCC is encoded as one immutable `"flick:code-group:v1"` D04 CBOR object whose members
//! are sorted by stable logical declaration identity ([`CodeMemberId`]), with internal references
//! encoded as `[0, slot]` and external callees pinned as `[1, group_digest_32b, member_index]`.
//! Every addressed member receives a [`CodeRef`] pairing its group [`CodeHash`] with its slot.
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use std::collections::BTreeMap;
//! use flick_core::ir::identity::{
//!     AddressError, BodyHash, CodeGraphNode, CodeGroup, CodeMemberId, CodeTarget, DecodeLimits,
//!     LocalCodeDigest, ValueId, condense_code_graph,
//! };
//!
//! let leaf_id = CodeMemberId::value("workspace:ex", "App", "leaf");
//! let even_id = CodeMemberId::value("workspace:ex", "App", "even");
//! let odd_id = CodeMemberId::value("workspace:ex", "App", "odd");
//! let digest = |tag: u8| -> Result<LocalCodeDigest, AddressError> {
//!     let mut wire = [0_u8; 36];
//!     wire[..4].copy_from_slice(&[1, 1, BodyHash::DOMAIN_TAG, 1]);
//!     wire[4..].fill(tag);
//!     Ok(LocalCodeDigest::Body(BodyHash::from_wire(&wire)?))
//! };
//! let closed = condense_code_graph(
//!     &[
//!         CodeGraphNode {
//!             id: odd_id.clone(),
//!             digest: digest(2)?,
//!             references: vec![even_id.clone(), leaf_id.clone()],
//!         },
//!         CodeGraphNode {
//!             id: leaf_id.clone(),
//!             digest: digest(1)?,
//!             references: vec![],
//!         },
//!         CodeGraphNode {
//!             id: even_id.clone(),
//!             digest: digest(3)?,
//!             references: vec![odd_id.clone()],
//!         },
//!     ],
//!     &BTreeMap::new(),
//! );
//! let even_ref = closed.get(&even_id).ok_or("missing even")?;
//! let odd_ref = closed.get(&odd_id).ok_or("missing odd")?;
//! assert_eq!(even_ref.group, odd_ref.group);
//! assert_eq!((even_ref.member, odd_ref.member), (0, 1));
//!
//! let group = closed.group(even_ref.group).ok_or("missing group")?;
//! let decoded = CodeGroup::decode(group.bytes(), DecodeLimits::DEFAULT)?;
//! assert_eq!(decoded, *group);
//! assert_eq!(decoded.members()[0].targets, vec![CodeTarget::Internal { member: 1 }]);
//! assert!(closed.get_value(&ValueId {
//!     origin: "workspace:ex".into(),
//!     module: "App".into(),
//!     name: "leaf".into(),
//! }).is_some());
//! # Ok(())
//! # }
//! ```

mod codec;
mod extract;
mod free_vars;
mod model;
mod scc;

#[cfg(feature = "native-project")]
pub(in crate::ir::identity) use extract::code_named_by;
pub(in crate::ir::identity) use free_vars::collect_free_type_vars_for_value;

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Module, Program};

pub use model::{
    ClosedCode, CodeGraphNode, CodeGroup, CodeGroupMember, CodeMemberId, CodeRef, CodeTarget,
    LocalCodeDigest, ValueId,
};

use super::address::CodeHash;
use super::logical::ModuleIdentity;
use super::sidecar::{SemanticSidecar, SidecarError};

use extract::{ExtractedGraph, LocalDef};

/// Closes canonical value and instance bodies over the runtime code-reference graph.
///
/// A missing, unsupported or ambiguous definition withholds its own reference
/// and that of every dependent. An independent complete component can be used.
/// Code references describe immutable code, never the state of an initializer.
pub fn closed_code<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    origins: &BTreeMap<String, String>,
) -> BTreeMap<ValueId, CodeRef> {
    visit_code_groups(modules, origins, |_, _| {})
}

/// [`closed_code`] of code that may call functions of the host whose meaning
/// the caller fixes, each by its package, module and name.
pub fn closed_code_over<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    origins: &BTreeMap<String, String>,
    host: impl IntoIterator<Item = [&'a str; 3]>,
) -> BTreeMap<ValueId, CodeRef> {
    let external = (host.into_iter())
        .map(|[package, module, name]| {
            // no frame of a code group starts so
            let group = CodeHash::from_frame(format!("host {package} {module}.{name}").as_bytes());
            let id = CodeMemberId::value(package, module, name);
            (id, CodeRef { group, member: 0 })
        })
        .collect();
    let extracted = extract::extract_from_modules_with_origins(modules, origins);
    condense_extracted(extracted, &external, &mut |_, _| {}).value_refs()
}

/// Visits the canonical bytes of each complete group in dependency order and
/// returns its source-value declaration-to-member mapping. A store can publish
/// each group before publishing any group that refers to it.
pub fn visit_code_groups<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    origins: &BTreeMap<String, String>,
    mut visit: impl FnMut(CodeHash, &[u8]),
) -> BTreeMap<ValueId, CodeRef> {
    let extracted = extract::extract_from_modules_with_origins(modules, origins);
    let closed = condense_extracted(extracted, &BTreeMap::new(), &mut visit);
    closed.value_refs()
}

/// Closes the full runtime code-reference graph (values and instances) of `modules` under
/// validated [`ModuleIdentity`] provenance, preserving generative application sites.
#[must_use]
pub fn close_modules(
    modules: &[Module],
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> ClosedCode {
    close_modules_with_external(modules, provenance, &BTreeMap::new())
}

/// Closes the full runtime code-reference graph of `modules` under `provenance`, allowing
/// references outside the local module set to resolve against pre-pinned `external` [`CodeRef`]s.
#[must_use]
pub fn close_modules_with_external(
    modules: &[Module],
    provenance: &BTreeMap<String, ModuleIdentity>,
    external: &BTreeMap<CodeMemberId, CodeRef>,
) -> ClosedCode {
    let extracted = extract::extract_from_modules_with_provenance(modules, provenance);
    condense_extracted(extracted, external, &mut |_, _| {})
}

/// Validates `sidecar` against `program` and closes the complete runtime code-reference graph
/// over all resolved value and instance items using the sidecar's checked provenance and
/// concrete [`InstanceHash`](super::InstanceHash) fingerprints.
///
/// # Errors
///
/// Returns [`SidecarError`] if `sidecar` fails strict cross-validation against `program`.
pub fn close_program_with_sidecar(
    program: &Program,
    sidecar: &SemanticSidecar,
) -> Result<ClosedCode, SidecarError> {
    close_program_with_sidecar_and_external(program, sidecar, &BTreeMap::new())
}

/// Validates `sidecar` against `program` and closes the runtime code-reference graph while
/// resolving out-of-program targets against pre-pinned `external` [`CodeRef`]s.
///
/// # Errors
///
/// Returns [`SidecarError`] if `sidecar` fails strict cross-validation against `program`.
pub fn close_program_with_sidecar_and_external(
    program: &Program,
    sidecar: &SemanticSidecar,
    external: &BTreeMap<CodeMemberId, CodeRef>,
) -> Result<ClosedCode, SidecarError> {
    let extracted = extract::extract_from_program_and_sidecar(program, sidecar)?;
    Ok(condense_extracted(extracted, external, &mut |_, _| {}))
}

/// Condenses an explicit set of canonicalized runtime graph nodes into deterministic SCC groups.
///
/// Input node order, reference order, and duplicate references do not affect the resulting
/// groups, canonical CBOR bytes, [`CodeHash`]es, or member indices. Duplicate node IDs are
/// conservatively withheld along with their dependents.
#[must_use]
pub fn condense_code_graph(
    nodes: &[CodeGraphNode],
    external: &BTreeMap<CodeMemberId, CodeRef>,
) -> ClosedCode {
    let mut extracted = ExtractedGraph::default();
    for node in nodes {
        let def = LocalDef {
            digest: node.digest,
            reads: node.references.iter().cloned().collect(),
        };
        if extracted.duplicates.contains(&node.id) {
            continue;
        }
        if extracted.defs.contains_key(&node.id) {
            extracted.defs.remove(&node.id);
            extracted.local_bodies.remove(&node.id);
            extracted.local_instances.remove(&node.id);
            extracted.duplicates.insert(node.id.clone());
            continue;
        }
        match def.digest {
            LocalCodeDigest::Body(hash) => {
                extracted.local_bodies.insert(node.id.clone(), hash);
            }
            LocalCodeDigest::Instance(hash) => {
                extracted.local_instances.insert(node.id.clone(), hash);
            }
        }
        extracted.defs.insert(node.id.clone(), Some(def));
    }
    condense_extracted(extracted, external, &mut |_, _| {})
}

fn condense_extracted(
    extracted: ExtractedGraph,
    external: &BTreeMap<CodeMemberId, CodeRef>,
    visit: &mut impl FnMut(CodeHash, &[u8]),
) -> ClosedCode {
    let mut known_local: BTreeSet<CodeMemberId> = extracted.defs.keys().cloned().collect();
    known_local.extend(extracted.duplicates.iter().cloned());

    let mut withheld = extracted.duplicates;
    let ids: Vec<CodeMemberId> = extracted.defs.keys().cloned().collect();
    let indices: BTreeMap<&CodeMemberId, usize> =
        ids.iter().enumerate().map(|(i, id)| (id, i)).collect();
    let definitions: Vec<Option<LocalDef>> = extracted.defs.into_values().collect();
    let edges: Vec<Vec<usize>> = definitions
        .iter()
        .map(|def| {
            def.as_ref()
                .into_iter()
                .flat_map(|d| d.reads.iter().filter_map(|r| indices.get(r).copied()))
                .collect()
        })
        .collect();

    let mut groups = Vec::new();
    let mut refs = BTreeMap::new();
    for group in scc::condense_sccs(&edges) {
        let local_slots: BTreeMap<&CodeMemberId, usize> = group
            .iter()
            .enumerate()
            .map(|(slot, &i)| (&ids[i], slot))
            .collect();

        let build_member = |&i: &usize| -> Option<CodeGroupMember> {
            let def = definitions[i].as_ref()?;
            let mut targets = Vec::with_capacity(def.reads.len());
            for target_id in &def.reads {
                let target = if let Some(&slot) = local_slots.get(target_id) {
                    CodeTarget::Internal {
                        member: u32::try_from(slot).ok()?,
                    }
                } else if let Some(&code_ref) = refs.get(target_id) {
                    CodeTarget::External(code_ref)
                } else if !known_local.contains(target_id)
                    && let Some(&code_ref) = external.get(target_id)
                {
                    CodeTarget::External(code_ref)
                } else {
                    return None;
                };
                targets.push(target);
            }
            Some(CodeGroupMember {
                id: ids[i].clone(),
                digest: def.digest,
                targets,
            })
        };

        let Some(members) = group.iter().map(build_member).collect::<Option<Vec<_>>>() else {
            for &i in &group {
                withheld.insert(ids[i].clone());
            }
            continue;
        };
        let Some(bytes) = codec::encode_group(&members) else {
            for &i in &group {
                withheld.insert(ids[i].clone());
            }
            continue;
        };
        let hash = CodeHash::from_frame(&bytes);
        visit(hash, &bytes);
        for (slot, &i) in group.iter().enumerate() {
            if let Ok(member) = u32::try_from(slot) {
                refs.insert(
                    ids[i].clone(),
                    CodeRef {
                        group: hash,
                        member,
                    },
                );
            }
        }
        groups.push(CodeGroup {
            hash,
            bytes,
            members,
        });
    }

    ClosedCode {
        groups,
        refs,
        local_bodies: extracted.local_bodies,
        local_instances: extracted.local_instances,
        withheld,
    }
}

#[cfg(test)]
pub(in crate::ir::identity) fn condense_sccs_with_start_order_for_test(
    edges: &[Vec<usize>],
    start_order: &[usize],
) -> Vec<Vec<usize>> {
    scc::condense_sccs_with_start_order(edges, start_order)
}
