//! Pre-interned flat tag IDs, record field IDs, record shapes, and compiled
//! patterns attached to [`Prepared`] so Engine execution incurs zero runtime
//! string allocations on `Construct`, `Match`, `Record`, and `Field` paths.

use std::sync::Arc;

use flick_vm_core::flat::c_struct::{self, CLayout};
use flick_vm_core::flat::patterns::CompiledFlatPat;
use flick_vm_core::flat::{FieldId, ShapeId, TagId, intern_field, intern_shape, intern_tag};
use flick_vm_core::record_shapes::canonical_record_key_cmp;

use super::opcode::{Instr, PoolNodeKind, Prepared};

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
    /// The resolved `Prepared::c_structs`, indexed by `ValueRep::CStruct`.
    pub c_layouts: Vec<Arc<CLayout>>,
}

impl FlatPreparedTables {
    #[must_use]
    pub fn matches(&self, prepared: &Prepared) -> bool {
        self.tag_ids.len() == prepared.tags.len()
            && self.c_layouts.len() == prepared.c_structs.len()
            && self.field_sites.len() == prepared.record_read_sites
            && self.pool_records.len() == prepared.dict_pool.len()
            && self.fn_aux.len() == prepared.functions.len()
            && self
                .fn_aux
                .iter()
                .zip(&prepared.functions)
                .all(|(a, f)| a.len() == f.instructions.len())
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
            c_layouts: c_struct::resolve(&prepared.c_structs),
        };
        for func in &prepared.functions {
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
                    _ => u32::MAX,
                };
                aux_row.push(aux);
            }
            tables.fn_aux.push(aux_row);
        }
        tables
    }
}

fn compile_record_names(names: &[&str]) -> CompiledRecordSpec {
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
