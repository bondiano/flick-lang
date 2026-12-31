//! Pre-interned flat tag IDs, record field IDs, record shapes, and compiled
//! patterns attached to [`Prepared`] so Engine execution incurs zero runtime
//! string allocations on `Construct`, `Match`, `Record`, and `Field` paths.

use std::sync::Arc;

use flick_vm_core::DictLabelId;
use flick_vm_core::flat::c_struct::{self, CLayout};
use flick_vm_core::flat::patterns::CompiledFlatPat;
use flick_vm_core::flat::{
    DictShapeId, FieldId, ShapeId, TagId, intern_field, intern_shape, intern_tag,
};
use flick_vm_core::record_shapes::canonical_record_key_cmp;

use super::no_alloc::reads_items;
use super::opcode::{Instr, PoolNodeKind, Prepared, SwitchTagOp};

#[derive(Debug, Clone, Copy)]
pub struct CompiledSwitchArm {
    pub tag: TagId,
    pub arity: u32,
    pub dicts: u32,
    pub target_pc: u32,
}

#[derive(Debug, Clone)]
pub enum SwitchTagLookup {
    /// Direct lookup indexed by `(tag.raw() - min_tag)` when tag span `<= 256`.
    Dense { min_tag: u32, table: Box<[u16]> },
    /// Open-addressed power-of-2 hash table when tag span exceeds 256.
    Hash { mask: u32, table: Box<[u16]> },
    /// Linear scan fallback for switches exceeding `u16::MAX` arms.
    Linear,
}

#[derive(Debug, Clone)]
pub struct CompiledSwitchTag {
    pub arms: Box<[CompiledSwitchArm]>,
    pub lookup: SwitchTagLookup,
    pub default_pc: usize,
}

impl CompiledSwitchTag {
    #[inline]
    #[must_use]
    pub fn find(&self, tag: TagId) -> Option<&CompiledSwitchArm> {
        match &self.lookup {
            SwitchTagLookup::Dense { min_tag, table } => {
                let raw = tag.raw();
                if raw >= *min_tag {
                    let off = (raw - *min_tag) as usize;
                    if let Some(&idx) = table.get(off)
                        && idx != u16::MAX
                    {
                        return Some(&self.arms[usize::from(idx)]);
                    }
                }
                None
            }
            SwitchTagLookup::Hash { mask, table } => {
                let raw = tag.raw();
                let mut slot = (raw.wrapping_mul(0x9E37_79B9) >> 16) & *mask;
                loop {
                    let idx = table[slot as usize];
                    if idx == u16::MAX {
                        return None;
                    }
                    let arm = &self.arms[usize::from(idx)];
                    if arm.tag == tag {
                        return Some(arm);
                    }
                    slot = (slot + 1) & *mask;
                }
            }
            SwitchTagLookup::Linear => self.arms.iter().find(|arm| arm.tag == tag),
        }
    }

    fn build(op: &SwitchTagOp, tag_ids: &[TagId], tags: &[String]) -> Self {
        let mut arms = Vec::with_capacity(op.arms.len());
        let mut min_tag = u32::MAX;
        let mut max_tag = 0u32;
        for arm in &op.arms {
            let tag = tag_ids
                .get(arm.tag)
                .copied()
                .unwrap_or_else(|| intern_tag(&tags[arm.tag]));
            min_tag = min_tag.min(tag.raw());
            max_tag = max_tag.max(tag.raw());
            arms.push(CompiledSwitchArm {
                tag,
                arity: u32::try_from(arm.arity).expect("switch arm arity fits u32"),
                dicts: u32::try_from(arm.dicts).expect("switch arm dicts fits u32"),
                target_pc: u32::try_from(arm.target_pc).expect("switch arm target_pc fits u32"),
            });
        }
        let lookup = if arms.len() >= usize::from(u16::MAX) {
            SwitchTagLookup::Linear
        } else if !arms.is_empty() && max_tag - min_tag <= 256 {
            let span = (max_tag - min_tag) as usize + 1;
            let mut table = vec![u16::MAX; span];
            for (i, arm) in arms.iter().enumerate() {
                table[(arm.tag.raw() - min_tag) as usize] =
                    u16::try_from(i).expect("arm idx fits u16");
            }
            SwitchTagLookup::Dense {
                min_tag,
                table: table.into_boxed_slice(),
            }
        } else {
            let cap = (arms.len() * 2).next_power_of_two().max(4);
            let mask = u32::try_from(cap - 1).expect("hash mask fits u32");
            let mut table = vec![u16::MAX; cap];
            for (i, arm) in arms.iter().enumerate() {
                let mut slot = (arm.tag.raw().wrapping_mul(0x9E37_79B9) >> 16) & mask;
                while table[slot as usize] != u16::MAX {
                    slot = (slot + 1) & mask;
                }
                table[slot as usize] = u16::try_from(i).expect("arm idx fits u16");
            }
            SwitchTagLookup::Hash {
                mask,
                table: table.into_boxed_slice(),
            }
        };
        Self {
            arms: arms.into_boxed_slice(),
            lookup,
            default_pc: op.default_pc,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CompiledRecordSpec {
    pub duplicate: Option<String>,
    pub raw_shape: ShapeId,
    pub shape: ShapeId,
    /// For each slot in canonical `ShapeId` order, index into the instruction's
    /// operand `fields` slice that fills it.
    pub canon_perm: Vec<usize>,
}

#[derive(Debug, Clone, Default)]
pub struct FlatPreparedTables {
    pub tag_ids: Vec<TagId>,
    pub field_sites: Vec<FieldId>,
    pub pool_records: Vec<Option<CompiledRecordSpec>>,
    pub fn_aux: Vec<Vec<u32>>,
    pub records: Vec<CompiledRecordSpec>,
    pub field_slots: Vec<FieldId>,
    pub updates: Vec<Vec<FieldId>>,
    pub patterns: Vec<CompiledFlatPat>,
    pub switches: Vec<CompiledSwitchTag>,
    /// The resolved `Prepared::c_structs`, indexed by `ValueRep::CStruct`.
    pub c_layouts: Vec<Arc<CLayout>>,
    /// What [`sole_tags`] gives.
    pub sole_tags: Option<Arc<[TagId]>>,
}

impl FlatPreparedTables {
    #[must_use]
    pub fn matches(&self, prepared: &Prepared) -> bool {
        self.tag_ids.len() == prepared.tags.len()
            && self.c_layouts.len() == prepared.c_structs.len()
            && self.sole_tags.is_none() == reads_items(prepared)
            && (self.sole_tags.as_ref()).is_none_or(|tags| tags.len() == prepared.sole_tags.len())
            && self.field_sites.len() == prepared.record_read_sites
            && self.pool_records.len() == prepared.dict_pool.len()
            && self.fn_aux.len() == prepared.functions.len()
            // a function on a shelf is the one that the tables were built from
            && (self.fn_aux.iter())
                .zip(prepared.functions.in_memory())
                .all(|(a, f)| f.is_none_or(|f| a.len() == f.instructions.len()))
    }

    #[must_use]
    pub fn build(prepared: &Prepared) -> Self {
        let tag_ids = prepared.tags.iter().map(|t| intern_tag(t)).collect();
        let field_sites = vec![FieldId::from_raw(0); prepared.record_read_sites];
        let mut pool_records = Vec::with_capacity(prepared.dict_pool.len());
        for entry in &prepared.dict_pool {
            match &entry.kind {
                PoolNodeKind::Record { fields } => {
                    let names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
                    pool_records.push(Some(compile_record_names(&names)));
                }
                _ => pool_records.push(None),
            }
        }
        let mut tables = Self {
            tag_ids,
            field_sites,
            pool_records,
            fn_aux: Vec::with_capacity(prepared.functions.len()),
            records: Vec::new(),
            field_slots: Vec::new(),
            updates: Vec::new(),
            patterns: Vec::new(),
            switches: Vec::new(),
            c_layouts: c_struct::resolve(&prepared.c_structs),
            sole_tags: sole_tags(prepared),
        };
        for func in prepared.functions.looks() {
            let mut aux_row = Vec::with_capacity(func.instructions.len());
            for instr in &func.instructions {
                let aux = match instr {
                    Instr::Field { site, field, .. } => {
                        if let Some(slot) = tables.field_sites.get_mut(*site) {
                            *slot = intern_field(field);
                        }
                        u32::MAX
                    }
                    Instr::FieldSlot { field, .. } => {
                        let idx = u32::try_from(tables.field_slots.len()).expect("aux overflow");
                        tables.field_slots.push(intern_field(field));
                        idx
                    }
                    Instr::Record { fields, .. } | Instr::ReuseRecord { fields, .. } => {
                        let idx = u32::try_from(tables.records.len()).expect("aux overflow");
                        let names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
                        tables.records.push(compile_record_names(&names));
                        idx
                    }
                    Instr::Dictionary { entries, .. } => {
                        dictionary_shape(entries, &prepared.dictionary_label_ids).raw()
                    }
                    Instr::Update { labels, .. } => {
                        let idx = u32::try_from(tables.updates.len()).expect("aux overflow");
                        tables
                            .updates
                            .push(labels.iter().map(|l| intern_field(l)).collect());
                        idx
                    }
                    Instr::Match { pattern, .. }
                    | Instr::MatchFlag { pattern, .. }
                    | Instr::MatchBranch { pattern, .. } => {
                        let idx = u32::try_from(tables.patterns.len()).expect("aux overflow");
                        tables.patterns.push(CompiledFlatPat::compile(pattern));
                        idx
                    }
                    Instr::SwitchTag(op) => {
                        let idx = u32::try_from(tables.switches.len()).expect("aux overflow");
                        tables.switches.push(CompiledSwitchTag::build(
                            op,
                            &tables.tag_ids,
                            &prepared.tags,
                        ));
                        idx
                    }
                    _ => u32::MAX,
                };
                aux_row.push(aux);
            }
            tables.fn_aux.push(aux_row);
        }
        tables
    }
}

/// The interned `Prepared::sole_tags`, in the order of the ids, or `None` when
/// all lists have to hold objects.
pub(super) fn sole_tags(prepared: &Prepared) -> Option<Arc<[TagId]>> {
    (!reads_items(prepared)).then(|| sorted_tags(&prepared.sole_tags))
}

/// The tags with these names, in the order of their numbers.
pub(super) fn sorted_tags(names: &[String]) -> Arc<[TagId]> {
    let mut tags: Vec<TagId> = names.iter().map(|name| intern_tag(name)).collect();
    tags.sort_unstable();
    tags.into()
}

pub(super) fn dictionary_shape(
    entries: &[(usize, usize, bool)],
    labels: &[DictLabelId],
) -> DictShapeId {
    let entries: Vec<_> = (entries.iter())
        .map(|&(field, _, getter)| (labels[field], getter))
        .collect();
    DictShapeId::intern(&entries)
}

pub(super) fn compile_record_names(names: &[&str]) -> CompiledRecordSpec {
    let mut duplicate = None;
    let mut raw_fields: Vec<FieldId> = Vec::with_capacity(names.len());
    let mut keyed: Vec<(&str, FieldId, usize)> = Vec::with_capacity(names.len());
    for (i, &name) in names.iter().enumerate() {
        let fid = intern_field(name);
        if duplicate.is_none() && raw_fields.contains(&fid) {
            duplicate = Some(name.to_owned());
        }
        raw_fields.push(fid);
        keyed.push((name, fid, i));
    }
    let raw_shape = intern_shape(&raw_fields);
    for i in 1..keyed.len() {
        let mut j = i;
        while j > 0 && canonical_record_key_cmp(keyed[j - 1].0, keyed[j].0).is_gt() {
            keyed.swap(j - 1, j);
            j -= 1;
        }
    }
    let shape_fields: Vec<FieldId> = keyed.iter().map(|&(_, fid, _)| fid).collect();
    let shape = intern_shape(&shape_fields);
    let canon_perm = keyed.into_iter().map(|(_, _, idx)| idx).collect();
    CompiledRecordSpec {
        duplicate,
        raw_shape,
        shape,
        canon_perm,
    }
}

impl Prepared {
    pub fn rebuild_flat_tables(&mut self) {
        self.flat_tables = FlatPreparedTables::build(self);
    }
}
