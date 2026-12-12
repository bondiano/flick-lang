//! Data model for the three independently inspectable [`SemanticSidecar`](super::SemanticSidecar)
//! projections and stable [`flick_ir::Program`] linking coordinates.

use std::collections::BTreeMap;

use crate::iface::{Entity, Interface};
use crate::ir::identity::address::{
    ArtifactHash, BodyHash, EvidenceHash, FactHash, InstanceHash, InterfaceHash, TypeHash,
};
use crate::ir::identity::cbor::encode_canonical;
use crate::ir::identity::closed::ValueId;
use crate::ir::identity::evidence::{EvidenceMode, InstanceId};
use crate::ir::identity::logical::{DefId, ModuleIdentity, TypeId};
use crate::ir::identity::metadata::{SourceMetadata, SourceMetadataKey};

use super::codec_encode;
use super::error::SidecarError;

/// Stable index into `Program.modules[module_index].items[item_index]`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ItemRef {
    pub module_index: u32,
    pub item_index: u32,
}

/// Stable index into `Program.modules[module_index].types[type_index]`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TypeDeclRef {
    pub module_index: u32,
    pub type_index: u32,
}

/// Which root expression inside an IR `Item` a [`NodeRef`] starts from.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ExprRoot {
    /// Root `body` of `ItemKind::Value` or `ItemKind::Destructure`.
    Body,
    /// Named method body of `ItemKind::Instance`.
    InstanceMethod(String),
    /// `catch` body of `ItemKind::Foreign`.
    ForeignCatch,
}

/// Stable coordinate addressing an executable `flick_ir::Expr` node inside a `Program`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeRef {
    pub item: ItemRef,
    pub root: ExprRoot,
    /// 0-based child indices along [`flick_ir::Expr::each_child`] (empty = root expression).
    pub steps: Vec<u32>,
}

/// Whether a declaration contract belongs to the module's public `Interface` or private `declarations`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ContractVisibility {
    Exposed,
    Private,
}

/// Framed `"flick:interface:v1"` contract bytes paired with their derived [`InterfaceHash`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalContractBytes {
    pub interface_hash: InterfaceHash,
    pub bytes: Vec<u8>,
}

/// Checked semantic contract for one declaration, preserving facts erased by `IrType`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationContract {
    /// Stable checkout-independent logical declaration identity.
    pub def_id: DefId,
    /// Exposed (importer-facing) vs private (module-internal) contract visibility.
    pub visibility: ContractVisibility,
    /// Optional link to the lowered `flick_ir::Item` in `Program`.
    pub item_ref: Option<ItemRef>,
    /// Optional link to the lowered `flick_ir::TypeDecl` in `Program`.
    pub type_decl_ref: Option<TypeDeclRef>,
    /// Nominal [`TypeId`] when this declaration introduces a nominal type (`Adt`, `Opaque`,
    /// `Abstract`, `Error`, or `Service`).
    pub type_id: Option<TypeId>,
    /// Canonical [`InterfaceHash`] of `export_bytes` (`["flick:interface:v1", 1, [2, export_node]]`).
    pub interface_hash: InterfaceHash,
    /// Canonical [`TypeHash`] of the declaration's checked type scheme (`["flick:type:v1", 1, type_node]`),
    /// capturing service, error, capture, region, ownership, `direct`, and `provides` facts.
    pub type_hash: Option<TypeHash>,
    /// Canonical [`InterfaceHash`] of the declaration's `TypeDef` (`["flick:interface:v1", 1, [1, type_def]]`),
    /// capturing kind, `Form`, variance, `@stores`, `@native`, `waits`, and ownership.
    pub type_def_hash: Option<InterfaceHash>,
    /// Framed D04 canonical CBOR (`["flick:interface:v1", 1, [2, export_node]]`).
    pub export_bytes: Vec<u8>,
}

/// Non-public `TypeDef` required to interpret an exposed type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SupportTypeContract {
    pub entity: Entity,
    pub owner_path: Vec<String>,
    pub interface_hash: InterfaceHash,
    pub type_def_bytes: Vec<u8>,
}

/// Interface-level class instance contract declared by this module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceContract {
    pub instance_id: InstanceId,
    pub item_ref: Option<ItemRef>,
    pub interface_hash: InterfaceHash,
    pub instance_bytes: Vec<u8>,
}

/// Checked semantic contracts for one module in the linked `Program`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleContracts {
    pub module_index: u32,
    pub module_name: String,
    pub module_identity: ModuleIdentity,
    /// Exposed semantic interface fingerprint covering exposed declarations, support types,
    /// declared instances, optional module signature, and suspended argument positions.
    pub exposed_interface_hash: InterfaceHash,
    /// Complete module semantic fingerprint covering both exposed and private declarations.
    pub private_interface_hash: InterfaceHash,
    /// Parameterized module contract (`Interface.parameterized`), when present.
    pub module_signature: Option<CanonicalContractBytes>,
    /// Exposed and private declarations defined by this module, sorted by `def_id`.
    pub declarations: Vec<DeclarationContract>,
    /// Non-public support types required to interpret exposed types, sorted by `(entity, owner_path)`.
    pub support_types: Vec<SupportTypeContract>,
    /// Declared class instances owned by this module, sorted by `instance_id`.
    pub instances: Vec<InstanceContract>,
    /// Exported value parameters marked `~` (suspended), keyed by declaration name.
    pub suspended: BTreeMap<String, Vec<u32>>,
}

impl ModuleContracts {
    /// Looks up a declaration contract by its logical [`DefId`].
    #[must_use]
    pub fn declaration(&self, def_id: &DefId) -> Option<&DeclarationContract> {
        self.declarations
            .binary_search_by(|entry| entry.def_id.cmp(def_id))
            .ok()
            .map(|idx| &self.declarations[idx])
    }

    /// Looks up a declaration contract by declaration name (returning the first match in `DefId` order).
    #[must_use]
    pub fn declaration_by_name(&self, name: &str) -> Option<&DeclarationContract> {
        self.declarations
            .iter()
            .find(|entry| entry.def_id.entity().name == name)
    }

    /// Iterates over exposed declaration contracts only.
    pub fn exposed_declarations(&self) -> impl Iterator<Item = &DeclarationContract> {
        self.declarations
            .iter()
            .filter(|entry| entry.visibility == ContractVisibility::Exposed)
    }

    /// Iterates over private declaration contracts only.
    pub fn private_declarations(&self) -> impl Iterator<Item = &DeclarationContract> {
        self.declarations
            .iter()
            .filter(|entry| entry.visibility == ContractVisibility::Private)
    }
}

/// Projection 1: Exposed and private checked semantic contracts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractsProjection {
    pub schema: u8,
    pub modules: Vec<ModuleContracts>,
}

impl ContractsProjection {
    /// Looks up contracts for `module_name`.
    #[must_use]
    pub fn module(&self, module_name: &str) -> Option<&ModuleContracts> {
        self.modules.iter().find(|m| m.module_name == module_name)
    }

    /// Looks up contracts by `Program.modules` index.
    #[must_use]
    pub fn module_by_index(&self, module_index: u32) -> Option<&ModuleContracts> {
        self.modules
            .binary_search_by_key(&module_index, |m| m.module_index)
            .ok()
            .map(|idx| &self.modules[idx])
    }

    /// Looks up any declaration contract across all modules by [`DefId`].
    #[must_use]
    pub fn declaration(&self, def_id: &DefId) -> Option<&DeclarationContract> {
        self.modules.iter().find_map(|m| m.declaration(def_id))
    }

    /// Computes a standalone [`FactHash`] over this projection alone.
    pub fn fact_hash(&self) -> Result<FactHash, SidecarError> {
        let value = codec_encode::encode_contracts_projection(self)?;
        Ok(FactHash::from_payload(&encode_canonical(&value)))
    }
}

/// Kind of dictionary evidence site at a lowered IR expression node.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EvidenceSiteKind {
    /// `ExprKind::Method { dict, .. }` (`dict_index == 0`).
    Method,
    /// `ExprKind::Dicts(_, dicts)` (`dict_index` indexes `dicts`).
    DictArg,
}

/// Selected static or local dictionary evidence linked to an executable `Program` node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvidenceSite {
    pub node: NodeRef,
    pub owner: Option<DefId>,
    pub kind: EvidenceSiteKind,
    pub dict_index: u32,
    pub mode: EvidenceMode,
    pub evidence_hash: EvidenceHash,
    pub instance_hash: Option<InstanceHash>,
    pub evidence_bytes: Vec<u8>,
}

/// Whether a concrete dictionary implementation comes from a declared `instance` or explicit `dictionary`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstanceEvidenceKind {
    /// Lowered `ItemKind::Instance`, carrying its declared `InstanceId` and binder names for IR validation.
    Declared {
        instance_id: InstanceId,
        type_params: Vec<String>,
    },
    /// Lowered `ItemKind::Value` whose body is `ExprKind::Dictionary` (optionally inside `Abstract`).
    ExplicitDictionary { def_id: DefId },
}

/// Concrete Level 3 implementation fingerprint linked to an `ItemRef` in `Program`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceEvidenceEntry {
    pub item_ref: ItemRef,
    pub kind: InstanceEvidenceKind,
    pub instance_hash: InstanceHash,
    pub instance_bytes: Vec<u8>,
}

/// Projection 2: Selected static & local dictionary evidence and concrete instance fingerprints.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvidenceProjection {
    pub schema: u8,
    pub instances: Vec<InstanceEvidenceEntry>,
    pub sites: Vec<EvidenceSite>,
}

impl EvidenceProjection {
    /// Looks up a concrete instance or explicit dictionary entry by `ItemRef`.
    #[must_use]
    pub fn instance_by_item(&self, item_ref: ItemRef) -> Option<&InstanceEvidenceEntry> {
        self.instances
            .binary_search_by_key(&item_ref, |entry| entry.item_ref)
            .ok()
            .map(|idx| &self.instances[idx])
    }

    /// Looks up a declared instance fingerprint by logical [`InstanceId`].
    #[must_use]
    pub fn instance_by_id(&self, id: &InstanceId) -> Option<&InstanceEvidenceEntry> {
        self.instances.iter().find(|entry| match &entry.kind {
            InstanceEvidenceKind::Declared { instance_id, .. } => instance_id == id,
            InstanceEvidenceKind::ExplicitDictionary { .. } => false,
        })
    }

    /// Iterates over all evidence sites inside the item identified by `item_ref`.
    pub fn sites_in_item(&self, item_ref: ItemRef) -> impl Iterator<Item = &EvidenceSite> {
        self.sites
            .iter()
            .filter(move |site| site.node.item == item_ref)
    }

    /// Iterates over all evidence sites owned by logical declaration `owner`.
    pub fn sites_for_owner<'a>(
        &'a self,
        owner: &'a DefId,
    ) -> impl Iterator<Item = &'a EvidenceSite> {
        self.sites
            .iter()
            .filter(move |site| site.owner.as_ref() == Some(owner))
    }

    /// Iterates over all fully static evidence sites (`EvidenceMode::Static`).
    pub fn static_sites(&self) -> impl Iterator<Item = &EvidenceSite> {
        self.sites
            .iter()
            .filter(|site| site.mode == EvidenceMode::Static)
    }

    /// Computes a standalone [`FactHash`] over this projection alone.
    pub fn fact_hash(&self) -> Result<FactHash, SidecarError> {
        let value = codec_encode::encode_evidence_projection(self)?;
        Ok(FactHash::from_payload(&encode_canonical(&value)))
    }
}

/// Canonical executable body identity for one lowered `ItemKind::Value` in `Program`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BodyEntry {
    pub item_ref: ItemRef,
    pub def_id: DefId,
    pub value_id: ValueId,
    pub body_hash: BodyHash,
    pub references: Vec<ValueId>,
}

/// Projection 3a: Canonical executable `BodyHash` per lowered `ItemKind::Value`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BodiesProjection {
    pub schema: u8,
    pub items: Vec<BodyEntry>,
}

impl BodiesProjection {
    /// Looks up a body entry by its `ItemRef`.
    #[must_use]
    pub fn by_item(&self, item_ref: ItemRef) -> Option<&BodyEntry> {
        self.items
            .binary_search_by_key(&item_ref, |entry| entry.item_ref)
            .ok()
            .map(|idx| &self.items[idx])
    }

    /// Looks up a body entry by its logical [`DefId`].
    #[must_use]
    pub fn by_def(&self, def_id: &DefId) -> Option<&BodyEntry> {
        self.items.iter().find(|entry| &entry.def_id == def_id)
    }

    /// Looks up a body entry by its runtime [`ValueId`].
    #[must_use]
    pub fn by_value(&self, value_id: &ValueId) -> Option<&BodyEntry> {
        self.items.iter().find(|entry| &entry.value_id == value_id)
    }

    /// Computes a standalone [`FactHash`] over this projection alone.
    pub fn fact_hash(&self) -> Result<FactHash, SidecarError> {
        let value = codec_encode::encode_bodies_projection(self)?;
        Ok(FactHash::from_payload(&encode_canonical(&value)))
    }
}

/// Separately keyed [`SourceMetadata`] bound to one module in `Program`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleMetadataEntry {
    pub module_index: u32,
    pub module_name: String,
    pub artifact_hash: ArtifactHash,
    pub metadata: SourceMetadata,
}

/// Projection 3b: Separately keyed source metadata (`SourceHash`, spans, docs, expansion provenance).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetadataProjection {
    pub schema: u8,
    pub modules: Vec<ModuleMetadataEntry>,
}

impl MetadataProjection {
    /// Looks up source metadata by `Program.modules` index.
    #[must_use]
    pub fn module_by_index(&self, module_index: u32) -> Option<&ModuleMetadataEntry> {
        self.modules
            .binary_search_by_key(&module_index, |entry| entry.module_index)
            .ok()
            .map(|idx| &self.modules[idx])
    }

    /// Looks up source metadata by qualified module name.
    #[must_use]
    pub fn module(&self, module_name: &str) -> Option<&ModuleMetadataEntry> {
        self.modules
            .iter()
            .find(|entry| entry.module_name == module_name)
    }

    /// Looks up source metadata by its checkout-independent [`SourceMetadataKey`].
    #[must_use]
    pub fn by_key(&self, key: &SourceMetadataKey) -> Option<&SourceMetadata> {
        self.modules
            .iter()
            .find(|entry| &entry.metadata.key == key)
            .map(|entry| &entry.metadata)
    }
}

/// Layer-3 input describing one checked module aligned with `Program.modules[module_index]`.
pub struct SidecarModuleInput<'a> {
    pub module_index: u32,
    pub interface: &'a Interface,
    pub declarations: &'a Interface,
    pub metadata: Option<SourceMetadata>,
}
