//! Core data model for closed runtime code groups and member references.

use std::collections::{BTreeMap, BTreeSet};

use crate::iface::Namespace;

use super::{codec, extract};
use crate::ir::identity::address::{BodyHash, CodeHash, InstanceHash};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, FrameError};
use crate::ir::identity::evidence::InstanceId;
use crate::ir::identity::logical::{DefId, ModuleId, ModuleIdentity};

/// A runtime value's locked package, qualified module, and declaration name.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ValueId {
    pub origin: String,
    pub module: String,
    pub name: String,
}

impl ValueId {
    pub(in crate::ir::identity) fn new(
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

    pub(in crate::ir::identity) fn wire(&self) -> CborValue {
        CborValue::Array(vec![
            self.origin.as_str().into(),
            self.module.as_str().into(),
            self.name.as_str().into(),
        ])
    }
}

/// Stable logical declaration identity of one member inside a closed runtime code group.
///
/// Ordered deterministically by member kind (`Value` before `Instance`) and UTF-8
/// `(origin, module, name, application)`. Renaming a member in v1 changes its `CodeMemberId`
/// and may change both its SCC slot index and the group's [`CodeHash`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CodeMemberId {
    /// A top-level runtime value (`ItemKind::Value`), optionally inside a generative module
    /// application site.
    Value {
        origin: String,
        module: String,
        name: String,
        application: Option<ModuleId>,
    },
    /// A declared class instance (`ItemKind::Instance`), optionally inside a generative module
    /// application site.
    Instance {
        origin: String,
        module: String,
        name: String,
        application: Option<ModuleId>,
    },
}

impl CodeMemberId {
    /// Constructs a source-module value member ID (`application = None`).
    #[must_use]
    pub fn value(
        origin: impl Into<String>,
        module: impl Into<String>,
        name: impl Into<String>,
    ) -> Self {
        Self::Value {
            origin: origin.into(),
            module: module.into(),
            name: name.into(),
            application: None,
        }
    }

    /// Constructs a value member ID with an optional generative module application site.
    #[must_use]
    pub fn value_at(
        origin: impl Into<String>,
        module: impl Into<String>,
        name: impl Into<String>,
        application: Option<ModuleId>,
    ) -> Self {
        Self::Value {
            origin: origin.into(),
            module: module.into(),
            name: name.into(),
            application,
        }
    }

    /// Constructs a source-module instance member ID (`application = None`).
    #[must_use]
    pub fn instance(
        origin: impl Into<String>,
        module: impl Into<String>,
        name: impl Into<String>,
    ) -> Self {
        Self::Instance {
            origin: origin.into(),
            module: module.into(),
            name: name.into(),
            application: None,
        }
    }

    /// Constructs an instance member ID with an optional generative module application site.
    #[must_use]
    pub fn instance_at(
        origin: impl Into<String>,
        module: impl Into<String>,
        name: impl Into<String>,
        application: Option<ModuleId>,
    ) -> Self {
        Self::Instance {
            origin: origin.into(),
            module: module.into(),
            name: name.into(),
            application,
        }
    }

    /// Converts a resolved value-namespace [`DefId`] into its runtime [`CodeMemberId`].
    #[must_use]
    pub fn from_def_id(def_id: &DefId) -> Option<Self> {
        if def_id.entity().namespace != Namespace::Value {
            return None;
        }
        Some(Self::Value {
            origin: def_id.origin().to_owned(),
            module: def_id.entity().module.clone(),
            name: def_id.entity().name.clone(),
            application: def_id.application().cloned(),
        })
    }

    /// Converts a logical [`InstanceId`] into its runtime [`CodeMemberId`].
    #[must_use]
    pub fn from_instance_id(instance_id: &InstanceId) -> Self {
        match &instance_id.module {
            ModuleIdentity::Source(id) => Self::Instance {
                origin: id.package.clone(),
                module: id.name.clone(),
                name: instance_id.name.clone(),
                application: None,
            },
            ModuleIdentity::Application { template, site } => Self::Instance {
                origin: template.package.clone(),
                module: template.name.clone(),
                name: instance_id.name.clone(),
                application: Some(site.clone()),
            },
        }
    }

    /// Resolves a runtime value `(module, name)` against `provenance`.
    #[must_use]
    pub fn from_provenance_value(
        provenance: &BTreeMap<String, ModuleIdentity>,
        module: &str,
        name: &str,
    ) -> Option<Self> {
        extract::value_member_from_provenance(provenance, module, name)
    }

    /// Resolves a declared instance `(module, name)` against `provenance`.
    #[must_use]
    pub fn from_provenance_instance(
        provenance: &BTreeMap<String, ModuleIdentity>,
        module: &str,
        name: &str,
    ) -> Option<Self> {
        extract::instance_member_from_provenance(provenance, module, name)
    }

    /// The defining logical package origin.
    #[must_use]
    pub fn origin(&self) -> &str {
        match self {
            Self::Value { origin, .. } | Self::Instance { origin, .. } => origin,
        }
    }

    /// The canonical defining module name (or template name for a generative application).
    #[must_use]
    pub fn module(&self) -> &str {
        match self {
            Self::Value { module, .. } | Self::Instance { module, .. } => module,
        }
    }

    /// The declaration or instance head name.
    #[must_use]
    pub fn name(&self) -> &str {
        match self {
            Self::Value { name, .. } | Self::Instance { name, .. } => name,
        }
    }

    /// The generative module application site, when present.
    #[must_use]
    pub fn application(&self) -> Option<&ModuleId> {
        match self {
            Self::Value { application, .. } | Self::Instance { application, .. } => {
                application.as_ref()
            }
        }
    }

    /// Returns `true` when this member is a top-level value definition.
    #[must_use]
    pub const fn is_value(&self) -> bool {
        matches!(self, Self::Value { .. })
    }

    /// Returns `true` when this member is a declared class instance.
    #[must_use]
    pub const fn is_instance(&self) -> bool {
        matches!(self, Self::Instance { .. })
    }

    /// Projects a source-module value member (`application == None`) to a [`ValueId`].
    #[must_use]
    pub fn as_value_id(&self) -> Option<ValueId> {
        match self {
            Self::Value {
                origin,
                module,
                name,
                application: None,
            } => Some(ValueId {
                origin: origin.clone(),
                module: module.clone(),
                name: name.clone(),
            }),
            _ => None,
        }
    }
}

impl From<ValueId> for CodeMemberId {
    fn from(id: ValueId) -> Self {
        Self::Value {
            origin: id.origin,
            module: id.module,
            name: id.name,
            application: None,
        }
    }
}

/// An immutable code group and the 0-based position of a member in canonical logical-ID order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CodeRef {
    pub group: CodeHash,
    pub member: u32,
}

/// Canonical local digest carried by one member inside a closed code group.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum LocalCodeDigest {
    /// Canonical local executable body digest of a value item (`"flick:body:v1"`).
    Body(BodyHash),
    /// Concrete Level 3 implementation digest of a class instance (`"flick:instance:v1"`).
    Instance(InstanceHash),
}

impl LocalCodeDigest {
    /// Raw 32-byte BLAKE3 digest in standard byte order.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; 32] {
        match self {
            Self::Body(hash) => hash.as_bytes(),
            Self::Instance(hash) => hash.as_bytes(),
        }
    }

    /// Returns the [`BodyHash`] when this member is a value definition.
    #[must_use]
    pub const fn body_hash(&self) -> Option<BodyHash> {
        match self {
            Self::Body(hash) => Some(*hash),
            Self::Instance(_) => None,
        }
    }

    /// Returns the [`InstanceHash`] when this member is a class instance.
    #[must_use]
    pub const fn instance_hash(&self) -> Option<InstanceHash> {
        match self {
            Self::Instance(hash) => Some(*hash),
            Self::Body(_) => None,
        }
    }
}

/// One resolved runtime reference target inside a [`CodeGroupMember`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CodeTarget {
    /// Reference to a member (including self) in the same SCC (`[0, member]`).
    Internal { member: u32 },
    /// Reference pinned to a member of a previously closed external SCC (`[1, group, member]`).
    External(CodeRef),
}

/// One canonically ordered member entry inside an immutable [`CodeGroup`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeGroupMember {
    pub id: CodeMemberId,
    pub digest: LocalCodeDigest,
    pub targets: Vec<CodeTarget>,
}

/// One closed, immutable SCC object framed as `"flick:code-group:v1"` D04 CBOR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeGroup {
    pub(super) hash: CodeHash,
    pub(super) bytes: Vec<u8>,
    pub(super) members: Vec<CodeGroupMember>,
}

impl CodeGroup {
    /// Content address of this code group's framed CBOR bytes.
    #[must_use]
    pub const fn hash(&self) -> CodeHash {
        self.hash
    }

    /// Framed D04 canonical CBOR bytes (`["flick:code-group:v1", 1, members]`).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Members of this SCC in strictly ascending [`CodeMemberId`] order.
    #[must_use]
    pub fn members(&self) -> &[CodeGroupMember] {
        &self.members
    }

    /// Looks up the 0-based SCC slot of `id` inside this group.
    #[must_use]
    pub fn member_index(&self, id: &CodeMemberId) -> Option<u32> {
        let idx = self
            .members
            .binary_search_by(|member| member.id.cmp(id))
            .ok()?;
        u32::try_from(idx).ok()
    }

    /// Returns the [`CodeRef`] for `id` when it belongs to this group.
    #[must_use]
    pub fn code_ref(&self, id: &CodeMemberId) -> Option<CodeRef> {
        Some(CodeRef {
            group: self.hash,
            member: self.member_index(id)?,
        })
    }

    /// Decodes and validates a framed `"flick:code-group:v1"` D04 CBOR object.
    ///
    /// Rejects non-canonical CBOR, empty groups, unsorted or duplicate member IDs, invalid
    /// digest lengths, and out-of-bounds internal SCC slots.
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] on malformed framing, limit violations, or invalid group structure.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        codec::decode_group(bytes, limits)
    }
}

/// One canonicalized runtime node supplied directly to [`super::condense_code_graph`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeGraphNode {
    pub id: CodeMemberId,
    pub digest: LocalCodeDigest,
    pub references: Vec<CodeMemberId>,
}

/// Complete output of condensing a runtime code-reference graph into closed SCC groups.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ClosedCode {
    pub(super) groups: Vec<CodeGroup>,
    pub(super) refs: BTreeMap<CodeMemberId, CodeRef>,
    pub(super) local_bodies: BTreeMap<CodeMemberId, BodyHash>,
    pub(super) local_instances: BTreeMap<CodeMemberId, InstanceHash>,
    pub(super) withheld: BTreeSet<CodeMemberId>,
}

impl ClosedCode {
    /// All closed SCC groups in deterministic callee-before-caller dependency order.
    #[must_use]
    pub fn groups(&self) -> &[CodeGroup] {
        &self.groups
    }

    /// Looks up a closed [`CodeGroup`] by its [`CodeHash`].
    #[must_use]
    pub fn group(&self, hash: CodeHash) -> Option<&CodeGroup> {
        self.groups.iter().find(|group| group.hash == hash)
    }

    /// Complete mapping from every closed [`CodeMemberId`] to its pinned [`CodeRef`].
    #[must_use]
    pub const fn refs(&self) -> &BTreeMap<CodeMemberId, CodeRef> {
        &self.refs
    }

    /// Looks up the pinned [`CodeRef`] for `id`.
    #[must_use]
    pub fn get(&self, id: &CodeMemberId) -> Option<CodeRef> {
        self.refs.get(id).copied()
    }

    /// Looks up the pinned [`CodeRef`] for a source-module [`ValueId`].
    #[must_use]
    pub fn get_value(&self, id: &ValueId) -> Option<CodeRef> {
        self.get(&CodeMemberId::from(id.clone()))
    }

    /// Looks up the pinned [`CodeRef`] for a value-namespace [`DefId`].
    #[must_use]
    pub fn get_def(&self, def_id: &DefId) -> Option<CodeRef> {
        self.get(&CodeMemberId::from_def_id(def_id)?)
    }

    /// Looks up the pinned [`CodeRef`] for a declared class [`InstanceId`].
    #[must_use]
    pub fn get_instance(&self, instance_id: &InstanceId) -> Option<CodeRef> {
        self.get(&CodeMemberId::from_instance_id(instance_id))
    }

    /// Returns the local [`BodyHash`] of a canonicalized value definition (even if its closed
    /// [`CodeRef`] was withheld due to a missing callee).
    #[must_use]
    pub fn body_hash(&self, id: &CodeMemberId) -> Option<BodyHash> {
        self.local_bodies.get(id).copied()
    }

    /// Returns the local [`InstanceHash`] of a canonicalized class instance.
    #[must_use]
    pub fn instance_hash(&self, id: &CodeMemberId) -> Option<InstanceHash> {
        self.local_instances.get(id).copied()
    }

    /// Definitions withheld because their own body was unsupported/ambiguous or depended on a
    /// missing or withheld runtime target.
    #[must_use]
    pub const fn withheld(&self) -> &BTreeSet<CodeMemberId> {
        &self.withheld
    }

    /// Projects source-module value entries (`application == None`) to a [`ValueId`] map.
    #[must_use]
    pub fn value_refs(&self) -> BTreeMap<ValueId, CodeRef> {
        self.refs
            .iter()
            .filter_map(|(id, &code_ref)| Some((id.as_value_id()?, code_ref)))
            .collect()
    }
}
