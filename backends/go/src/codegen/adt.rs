//! Closed ADTs (including concrete `Result` instantiations) as dedicated
//! Go value structs (`A_...`, nonrecursive) or typed Go pointers (`*AR_...`,
//! recursive) carried directly across typed Go paths.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use flick_ir::Constructor;
use flick_pretty::{Document, DocumentArena, docvec};
use serde::{Deserialize, Serialize};

use super::adt_ptr::{PtrAdtGroup, attach_group_go_type};
pub(super) use super::adt_slot::{AdtSlot, align_up, native_size_align, struct_size_align};
use super::go_type::GoType;
use super::layout::call;
use super::names;

/// One field of an ADT constructor variant and its slot index in `AdtShape.slots`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct AdtField {
    pub(super) slot: AdtSlot,
    /// Index into `AdtShape.slots`, or `None` for zero-storage `AdtSlot::Unit`.
    pub(super) pool: Option<usize>,
}

/// One constructor variant of a by-value closed ADT, in declaration order.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct AdtVariant {
    pub(super) name: String,
    pub(super) tag: String,
    pub(super) fields: Vec<AdtField>,
}

/// Storage representation of a closed ADT.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum AdtRepr {
    /// Non-recursive closed ADT carried by value (`A_...` / `AI_...`).
    Value,
    /// Recursive closed ADT carried as typed pointer (`*AR_...` / `*ARI_...`):
    /// 1 nullary constructor represented as `nil` + 1 payload constructor.
    PtrNil {
        nullary_vi: usize,
        payload_vi: usize,
        type_hash: u64,
    },
    /// Recursive closed ADT carried as typed pointer (`*AR_...` / `*ARI_...`):
    /// tagged struct with `uint8` discriminant (when >1 variant) and shared
    /// package-level singletons for nullary constructors.
    PtrTagged { type_hash: u64 },
}

/// Layout and identity of an eligible closed ADT or concrete instantiation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct AdtShape {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) parameterized: bool,
    pub(super) is_result: bool,
    pub(super) repr: AdtRepr,
    pub(super) variants: Vec<AdtVariant>,
    pub(super) slots: Vec<AdtSlot>,
    pub(super) group: Option<Arc<PtrAdtGroup>>,
    pub(super) group_index: usize,
}

impl AdtShape {
    fn cmp_key(&self) -> u8 {
        match self.repr {
            AdtRepr::Value => 0,
            AdtRepr::PtrNil { .. } => 1,
            AdtRepr::PtrTagged { .. } => 2,
        }
    }
}

impl PartialEq for AdtShape {
    fn eq(&self, other: &Self) -> bool {
        if self.repr != other.repr
            || self.module != other.module
            || self.name != other.name
            || self.parameterized != other.parameterized
        {
            return false;
        }
        match self.repr {
            AdtRepr::Value => {
                self.is_result == other.is_result
                    && self.variants == other.variants
                    && self.slots == other.slots
            }
            AdtRepr::PtrNil { .. } | AdtRepr::PtrTagged { .. } => true,
        }
    }
}

impl Eq for AdtShape {}

impl PartialOrd for AdtShape {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AdtShape {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cmp_key()
            .cmp(&other.cmp_key())
            .then_with(|| self.module.cmp(&other.module))
            .then_with(|| self.name.cmp(&other.name))
            .then_with(|| self.parameterized.cmp(&other.parameterized))
            .then_with(|| self.repr.cmp(&other.repr))
            .then_with(|| match self.repr {
                AdtRepr::Value => self
                    .is_result
                    .cmp(&other.is_result)
                    .then_with(|| self.variants.cmp(&other.variants))
                    .then_with(|| self.slots.cmp(&other.slots)),
                AdtRepr::PtrNil { .. } | AdtRepr::PtrTagged { .. } => Ordering::Equal,
            })
    }
}

impl Hash for AdtShape {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.repr.hash(state);
        self.module.hash(state);
        self.name.hash(state);
        self.parameterized.hash(state);
        if self.repr == AdtRepr::Value {
            self.is_result.hash(state);
            self.variants.hash(state);
            self.slots.hash(state);
        }
    }
}

/// On-demand helper operations requested for an `AdtShape` in `adt_types.go`.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct AdtOps(u8);

impl AdtOps {
    pub(super) const EQ_WITH: Self = Self(1 << 0);
    pub(super) const ORD: Self = Self(1 << 1);
    pub(super) const HASH: Self = Self(1 << 2);
    pub(super) const SHOW: Self = Self(1 << 3);
    pub(super) const TAG: Self = Self(1 << 4);

    pub(super) const fn has(self, flag: Self) -> bool {
        (self.0 & flag.0) != 0
    }

    pub(super) const fn with(self, flag: Self) -> Self {
        Self(self.0 | flag.0)
    }

    pub(super) fn merge(&mut self, other: AdtOps) -> bool {
        let before = self.0;
        self.0 |= other.0;
        self.0 != before
    }
}

impl AdtShape {
    pub(super) fn is_pointer(&self) -> bool {
        !matches!(self.repr, AdtRepr::Value)
    }

    pub(super) fn is_nil_variant(&self, vi: usize) -> bool {
        matches!(self.repr, AdtRepr::PtrNil { nullary_vi, .. } if vi == nullary_vi)
    }

    pub(super) fn has_discriminant(&self) -> bool {
        match self.repr {
            AdtRepr::Value | AdtRepr::PtrTagged { .. } => self.variants.len() > 1,
            AdtRepr::PtrNil { .. } => false,
        }
    }

    pub(super) fn contains_value(&self) -> bool {
        if let Some(ref group) = self.group {
            return group.has_value[self.group_index];
        }
        self.slots.iter().any(AdtSlot::contains_value)
    }

    pub(super) fn has_pointers(&self) -> bool {
        self.is_pointer() || self.slots.iter().any(AdtSlot::has_pointers)
    }

    pub(super) fn size_align(&self) -> (usize, usize) {
        if self.is_pointer() {
            (8, 8)
        } else {
            struct_size_align(&self.slots, self.has_discriminant())
        }
    }

    pub(super) fn is_go_comparable(&self) -> bool {
        !self.is_pointer() && self.slots.iter().all(AdtSlot::is_go_comparable)
    }

    pub(super) fn shape_hash(&self) -> u64 {
        match self.repr {
            AdtRepr::PtrNil { type_hash, .. } | AdtRepr::PtrTagged { type_hash } => type_hash,
            AdtRepr::Value => {
                const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
                const PRIME: u64 = 0x0100_0000_01b3;
                let mut h = OFFSET;
                let mut feed = |bytes: &[u8]| {
                    for &b in bytes {
                        h ^= u64::from(b);
                        h = h.wrapping_mul(PRIME);
                    }
                };
                feed(&(self.module.len() as u64).to_le_bytes());
                feed(self.module.as_bytes());
                feed(&[0xff]);
                feed(&(self.name.len() as u64).to_le_bytes());
                feed(self.name.as_bytes());
                feed(&[0xfe, u8::from(self.parameterized)]);
                feed(&(self.variants.len() as u64).to_le_bytes());
                for v in &self.variants {
                    feed(&(v.name.len() as u64).to_le_bytes());
                    feed(v.name.as_bytes());
                    feed(&(v.fields.len() as u64).to_le_bytes());
                    for f in &v.fields {
                        f.slot.feed_hash(&mut feed);
                    }
                }
                h
            }
        }
    }

    pub(super) fn go_type_stem(&self) -> String {
        match self.repr {
            AdtRepr::Value => {
                if self.parameterized {
                    names::adt_inst_type(&self.module, &self.name, self.shape_hash())
                } else {
                    names::adt_type(&self.module, &self.name)
                }
            }
            AdtRepr::PtrNil { type_hash, .. } | AdtRepr::PtrTagged { type_hash } => {
                let base = names::adt_type(&self.module, &self.name);
                if self.parameterized {
                    format!("ARI_{}__{type_hash:016x}", &base[2..])
                } else {
                    format!("AR_{}", &base[2..])
                }
            }
        }
    }

    pub(super) fn go_type(&self) -> String {
        if self.is_pointer() {
            format!("*{}", self.go_type_stem())
        } else {
            self.go_type_stem()
        }
    }

    pub(super) fn nil_literal(&self) -> String {
        format!("({})(nil)", self.go_type())
    }

    pub(super) fn singleton_name(&self, vi: usize) -> String {
        format!("S_{}_{vi}", self.go_type_stem())
    }

    pub(super) fn box_fn(&self) -> String {
        format!("Box_{}", self.go_type_stem())
    }

    pub(super) fn unbox_fn(&self) -> String {
        format!("As_{}", self.go_type_stem())
    }

    pub(super) fn eq_fn(&self) -> String {
        format!("Eq_{}", self.go_type_stem())
    }

    pub(super) fn equal_with_fn(&self) -> String {
        format!("EqualWith_{}", self.go_type_stem())
    }

    pub(super) fn cmp_fn(&self) -> String {
        format!("Cmp_{}", self.go_type_stem())
    }

    pub(super) fn hash_fn(&self) -> String {
        format!("Hash_{}", self.go_type_stem())
    }

    pub(super) fn show_fn(&self) -> String {
        format!("Show_{}", self.go_type_stem())
    }

    pub(super) fn tag_fn(&self) -> String {
        format!("Tag_{}", self.go_type_stem())
    }

    pub(super) fn variant_index(&self, c: &Constructor) -> Option<usize> {
        if c.module != self.module || c.ty != self.name {
            return None;
        }
        self.variants
            .iter()
            .position(|v| v.name == c.name && v.fields.len() == c.arity)
    }

    pub(super) fn slot_go_type(&self, slot: &AdtSlot) -> Option<GoType> {
        let mut gt = slot.to_go_type()?;
        if let Some(ref group) = self.group {
            attach_group_go_type(&mut gt, group);
        }
        Some(gt)
    }

    pub(super) fn field_go_type(&self, vi: usize, field_idx: usize) -> Option<GoType> {
        let slot = &self.variants.get(vi)?.fields.get(field_idx)?.slot;
        self.slot_go_type(slot)
    }

    pub(super) fn slot_index(&self, vi: usize, field_idx: usize) -> Option<usize> {
        self.variants.get(vi)?.fields.get(field_idx)?.pool
    }

    pub(super) fn variant_test_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        subject: Document<'a>,
        vi: usize,
    ) -> Option<Document<'a>> {
        match self.repr {
            AdtRepr::PtrNil { nullary_vi, .. } => {
                let op = if vi == nullary_vi {
                    " == nil)"
                } else {
                    " != nil)"
                };
                Some(docvec![a, "(", subject, op])
            }
            AdtRepr::Value | AdtRepr::PtrTagged { .. } => self
                .has_discriminant()
                .then(|| docvec![a, "(", subject, ".Tag == ", vi, ")"]),
        }
    }

    pub(super) fn tag_eq_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        is_neq: bool,
        lhs: Document<'a>,
        rhs: Document<'a>,
    ) -> Option<Document<'a>> {
        let cmp = if is_neq { " != " } else { " == " };
        match self.repr {
            AdtRepr::PtrNil { .. } => Some(docvec![
                a,
                "((",
                lhs,
                " == nil)",
                cmp,
                "(",
                rhs,
                " == nil))"
            ]),
            AdtRepr::Value | AdtRepr::PtrTagged { .. } => self
                .has_discriminant()
                .then(|| docvec![a, "(", lhs, ".Tag", cmp, rhs, ".Tag)"]),
        }
    }

    pub(super) fn box_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        call(a, a.alloc_str(&self.box_fn()), [v])
    }

    pub(super) fn unbox_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        call(a, a.alloc_str(&self.unbox_fn()), [v])
    }

    pub(super) fn eq_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        lhs: Document<'a>,
        rhs: Document<'a>,
    ) -> Document<'a> {
        if self.is_go_comparable() {
            docvec![a, "(", lhs, " == ", rhs, ")"]
        } else {
            call(a, a.alloc_str(&self.eq_fn()), [lhs, rhs])
        }
    }
}
