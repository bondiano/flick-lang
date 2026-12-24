//! Dictionary construction, method lookup, pooled closed-dictionary loading,
//! and structural view execution for the Engine.

use std::mem;

use flick_core::ir::memory::{CellLayout, ValueRep};

use flick_vm_core::Error;
use flick_vm_core::flat::cold::{ColdObject, FlatDictVal};
use flick_vm_core::flat::{
    FlatVal, OBJ_DICT, OBJ_FLAG_COLD_PAYLOAD, OBJ_RECORD, OBJ_TAGGED, ShapeId, TAG_TUPLE, TagId,
    UNKNOWN_TABLE_IDX, intern_field, intern_tag, word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::record_shapes::RecordShapeConfig;

use super::machine::{End, GlobalState, Machine};
use super::opcode::{PoolNodeKind, PoolVal};
use flick_vm_kernel::SavedHeapLimit;

fn charge(fuel: &mut u64, amount: usize) -> Result<(), Error> {
    let cost = u64::try_from(amount).unwrap_or(u64::MAX);
    *fuel = fuel.checked_sub(cost).ok_or(Error::OutOfFuel)?;
    Ok(())
}

impl Machine<'_, '_> {
    pub(super) fn exec_dictionary(
        &mut self,
        dst: usize,
        entries: &[(usize, usize, bool)],
    ) -> Result<(), Error> {
        for (idx, &(field_id, _, _)) in entries.iter().enumerate() {
            let label = self.image.dictionary_label_ids[field_id];
            charge(
                &mut self.fuel,
                label
                    .byte_len()
                    .saturating_add(1)
                    .saturating_mul(idx.saturating_add(1)),
            )?;
            if entries[..idx]
                .iter()
                .any(|&(prev_field, _, _)| self.image.dictionary_label_ids[prev_field] == label)
            {
                return Err(Error::DuplicateField(
                    self.image.dictionary_fields[field_id].clone(),
                ));
            }
        }
        for &(_, slot, _) in entries {
            let val = self.take_value(slot)?;
            self.scratch.push(val);
        }
        self.heap.admit_ordinary_slice(&self.scratch)?;
        let values = mem::take(&mut self.scratch);
        let built = entries
            .iter()
            .zip(values)
            .map(|(&(field_id, _, is_getter), value)| {
                let entry = if is_getter {
                    FlatDictVal::Getter(value)
                } else {
                    FlatDictVal::Value(value)
                };
                (self.image.dictionary_label_ids[field_id], entry)
            })
            .collect();
        let val = self.heap.alloc_dict(built);
        self.store_raw(dst, val);
        Ok(())
    }

    pub(super) fn exec_method(
        &mut self,
        dst: usize,
        dictionary: usize,
        field_id: usize,
    ) -> Result<(), Error> {
        let target = self.image.dictionary_label_ids[field_id];
        let receiver = self.peek_value_rep(dictionary)?;
        let ptr = self.heap.check_ptr(receiver)?;
        if word0_kind(self.heap.word0(ptr)) != OBJ_DICT {
            return Err(Error::ExpectedDictionary);
        }
        let Some(ColdObject::Dictionary { entries }) =
            self.heap.cold_get(word1_aux_id(self.heap.word1(ptr)))
        else {
            return Err(Error::ExpectedDictionary);
        };
        let mut selected = None;
        for (name, entry) in entries {
            charge(
                &mut self.fuel,
                name.byte_len()
                    .saturating_add(target.byte_len())
                    .saturating_add(1),
            )?;
            if *name == target {
                selected = Some((*entry.val(), matches!(entry, FlatDictVal::Getter(_))));
                break;
            }
        }
        let (val_rep, is_getter) = selected
            .ok_or_else(|| Error::MissingMethod(self.image.dictionary_fields[field_id].clone()))?;
        let val = self.heap.dup(val_rep)?;
        if !is_getter {
            return self.store_value(dst, val);
        }
        self.scratch.push(val);
        let recv_dup = self.heap.dup(receiver)?;
        let getter = self.scratch.pop().expect("staged getter");
        self.apply_reg(getter, recv_dup, End::Store(dst), false)
    }

    pub(super) fn try_fast_load_pool(
        &mut self,
        base: usize,
        dst: usize,
        pool_id: usize,
        hit_pc: usize,
    ) -> Option<Result<usize, Error>> {
        if self.guard_mode != super::machine::GuardMode::Normal
            || self.attn.has_debug()
            || matches!(self.sandbox.saved_heap_limit, SavedHeapLimit::Restore(_))
            || self.pool_cache.len() <= pool_id
            || self.pool_cache[pool_id].is_uninit()
        {
            return None;
        }
        let guards_ok =
            self.image.dict_pool[pool_id]
                .guard_globals
                .iter()
                .all(|&(g_idx, init_code)| {
                    self.image.globals.get(g_idx) == Some(&init_code)
                        && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
                });
        if !guards_ok {
            return None;
        }
        let cached = self.pool_cache[pool_id];
        if !cached.is_ptr() && !cached.is_reuse_null() {
            return Some(self.store_reg_at(base, dst, cached).map(|()| hit_pc));
        }
        match self.dup_reg(cached) {
            Ok(dup) => Some(self.store_reg_at(base, dst, dup).map(|()| hit_pc)),
            Err(err) => Some(Err(err)),
        }
    }

    pub(super) fn exec_load_pool(
        &mut self,
        dst: usize,
        pool_id: usize,
        hit_pc: usize,
    ) -> Result<(), Error> {
        let guards_ok = self.guard_mode == super::machine::GuardMode::Normal
            && !self.attn.has_debug()
            && !matches!(self.sandbox.saved_heap_limit, SavedHeapLimit::Restore(_))
            && self.image.dict_pool[pool_id]
                .guard_globals
                .iter()
                .all(|&(g_idx, init_code)| {
                    self.image.globals.get(g_idx) == Some(&init_code)
                        && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
                });
        if !guards_ok {
            self.record_guard_fallback();
            return Ok(());
        }
        if self.pool_cache.len() <= pool_id {
            self.pool_cache
                .resize_with(self.image.dict_pool.len(), || FlatVal::UNINIT);
        }
        if self.pool_cache[pool_id].is_uninit() {
            self.ensure_pool_materialized(pool_id)?;
        }
        let cached = self.pool_cache[pool_id];
        let dup = self.dup_reg(cached)?;
        self.store_reg(dst, dup)?;
        self.frame_mut().pc = hit_pc;
        Ok(())
    }

    pub(super) fn ensure_pool_materialized(&mut self, root_id: usize) -> Result<(), Error> {
        let mut needed = Vec::new();
        let mut stack = vec![root_id];
        let mut visited = vec![false; root_id + 1];
        visited[root_id] = true;
        while let Some(id) = stack.pop() {
            if self.pool_cache[id].is_occupied() {
                continue;
            }
            needed.push(id);
            let push_val = |val: &PoolVal, stack: &mut Vec<usize>, vis: &mut [bool]| {
                if let PoolVal::Node(child) = val
                    && !vis[*child]
                {
                    vis[*child] = true;
                    stack.push(*child);
                }
            };
            match &self.image.dict_pool[id].kind {
                PoolNodeKind::Closure { captures, .. } => {
                    for cap in captures {
                        push_val(cap, &mut stack, &mut visited);
                    }
                }
                PoolNodeKind::Dictionary { entries } => {
                    for (_, _, val) in entries {
                        push_val(val, &mut stack, &mut visited);
                    }
                }
                PoolNodeKind::Tagged { fields, dicts, .. } => {
                    for val in fields.iter().chain(dicts.iter()) {
                        push_val(val, &mut stack, &mut visited);
                    }
                }
                PoolNodeKind::Record { fields } => {
                    for (_, val) in fields {
                        push_val(val, &mut stack, &mut visited);
                    }
                }
            }
        }
        needed.sort_unstable();
        for id in needed {
            if self.pool_cache[id].is_uninit() {
                let reg = self.build_pool_node(id)?;
                self.pool_cache[id] = reg;
            }
        }
        Ok(())
    }

    pub(super) fn eval_pool_val(&mut self, val: &PoolVal) -> Result<FlatVal, Error> {
        match val {
            PoolVal::Immediate(imm) => Ok(imm.to_flat_val(self.heap)),
            PoolVal::String(s) => Ok(self.heap.alloc_string(s.clone())),
            PoolVal::StaticClosure(code) => Ok(FlatVal::static_closure(
                u32::try_from(*code).expect("pool closure code fits u32"),
                UNKNOWN_TABLE_IDX,
            )),
            PoolVal::Node(id) => self.dup_reg(self.pool_cache[*id]),
        }
    }

    fn build_pool_node(&mut self, id: usize) -> Result<FlatVal, Error> {
        let kind = self.image.dict_pool[id].kind.clone();
        match kind {
            PoolNodeKind::Closure { code, captures } => {
                if captures.is_empty() {
                    let code_idx = u32::try_from(code).expect("pool closure code fits u32");
                    return Ok(FlatVal::static_closure(code_idx, UNKNOWN_TABLE_IDX));
                }
                let mut built = Vec::with_capacity(captures.len());
                for cap in &captures {
                    match self.eval_pool_val(cap) {
                        Ok(v) => built.push(v),
                        Err(e) => {
                            let _ = self.heap.drop_values(built);
                            return Err(e);
                        }
                    }
                }
                Ok(self
                    .heap
                    .alloc_closure(self.execution, self.image.ir_codes[code], &built))
            }
            PoolNodeKind::Dictionary { entries } => {
                let mut built = Vec::with_capacity(entries.len());
                for (field_id, is_getter, val) in &entries {
                    let v = match self.eval_pool_val(val) {
                        Ok(v) => v,
                        Err(e) => {
                            let vals = built
                                .into_iter()
                                .map(|(_, dv): (_, FlatDictVal)| match dv {
                                    FlatDictVal::Value(v) | FlatDictVal::Getter(v) => v,
                                })
                                .collect();
                            let _ = self.heap.drop_values(vals);
                            return Err(e);
                        }
                    };
                    let dv = if *is_getter {
                        FlatDictVal::Getter(v)
                    } else {
                        FlatDictVal::Value(v)
                    };
                    built.push((self.image.dictionary_label_ids[*field_id], dv));
                }
                Ok(self.heap.alloc_dict(built))
            }
            PoolNodeKind::Tagged {
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => {
                let mut f_vals = Vec::with_capacity(fields.len());
                for val in &fields {
                    f_vals.push(self.eval_pool_val(val)?);
                }
                let mut d_vals = Vec::with_capacity(dicts.len());
                for val in &dicts {
                    d_vals.push(self.eval_pool_val(val)?);
                }
                self.construct_pooled(tag, f_vals, d_vals, rep, layout.as_ref())
            }
            PoolNodeKind::Record { fields } => {
                let mut vals = Vec::with_capacity(fields.len());
                for (_, val) in &fields {
                    vals.push(self.eval_pool_val(val)?);
                }
                if let Some(spec) = self
                    .flat_tables()
                    .pool_records
                    .get(id)
                    .and_then(|opt| opt.as_ref())
                {
                    if self.heap.record_shape_config() == RecordShapeConfig::Named {
                        let raw_shape = spec.raw_shape;
                        return Ok(self.heap.alloc_record_shaped(raw_shape, &vals));
                    }
                    let shape = spec.shape;
                    let sorted: Vec<FlatVal> =
                        spec.canon_perm.iter().map(|&idx| vals[idx]).collect();
                    return Ok(self.heap.alloc_record_shaped(shape, &sorted));
                }
                let named = fields
                    .iter()
                    .zip(vals)
                    .map(|((n, _), v)| (intern_field(n), v))
                    .collect();
                Ok(self.heap.alloc_record_named(named))
            }
        }
    }

    /// A pooled constant tagged value, in C layout for a C struct rep.
    fn construct_pooled(
        &mut self,
        tag: usize,
        mut fields: Vec<FlatVal>,
        dicts: Vec<FlatVal>,
        rep: ValueRep,
        layout: Option<&CellLayout>,
    ) -> Result<FlatVal, Error> {
        if let Some(c_layout) = self.c_layout(rep) {
            return self.heap.construct_c_struct(&c_layout, fields);
        }
        let tag_id = self
            .flat_tables()
            .tag_ids
            .get(tag)
            .copied()
            .unwrap_or_else(|| intern_tag(&self.image.tags[tag]));
        let ordinary = fields.len();
        fields.extend(dicts);
        let built = self
            .heap
            .construct_with_rep_and_layout(tag_id, &fields, ordinary, rep, layout);
        if built.is_err() {
            self.heap.drop_values(fields)?;
        }
        built
    }

    #[expect(
        clippy::too_many_lines,
        reason = "structural view construction over tagged/record/scalar values"
    )]
    pub(super) fn exec_structure(
        &mut self,
        dst: usize,
        object: usize,
        expected: usize,
    ) -> Result<(), Error> {
        let receiver = self.peek_reg(object)?;
        let (ptr_opt, record_shape, count) = if receiver.is_unit() {
            (None, None, 0)
        } else if receiver.is_ptr() {
            let ptr = self.heap.check_ptr(receiver)?;
            let w0 = self.heap.word0(ptr);
            let w1 = self.heap.word1(ptr);
            let cold_payload = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
            match word0_kind(w0) {
                OBJ_RECORD => {
                    let shape = if cold_payload {
                        match self.heap.cold_get(word1_aux_id(w1)) {
                            Some(ColdObject::LargeRecord { shape, .. }) => *shape,
                            Some(ColdObject::CStruct(data)) => {
                                data.shape().ok_or(Error::ExpectedStructure)?
                            }
                            _ => return Err(Error::ExpectedStructure),
                        }
                    } else {
                        ShapeId::from_raw(word1_aux_id(w1))
                    };
                    (Some(ptr), Some(shape), shape.fields().len())
                }
                OBJ_TAGGED => {
                    let (tag, ord, len) = self.heap.tagged_info(receiver)?;
                    if tag == TAG_TUPLE && ord == len {
                        (Some(ptr), None, len)
                    } else {
                        return Err(Error::ExpectedStructure);
                    }
                }
                _ => return Err(Error::ExpectedStructure),
            }
        } else if receiver.as_static_closure().is_some() {
            return Err(Error::ExpectedObject);
        } else {
            return Err(Error::ExpectedStructure);
        };
        if count != expected {
            return Err(Error::StructureArity {
                expected,
                actual: count,
            });
        }
        let mut indices = Vec::with_capacity(count);
        for index in 0..count {
            charge(&mut self.fuel, 1)?;
            indices.push(index);
        }
        if let Some(shape) = record_shape {
            Self::sort_record_shape_indices(shape, &mut indices, &mut self.fuel)?;
        }
        for &index in &indices {
            charge(&mut self.fuel, 1)?;
            let ptr = ptr_opt.expect("nonempty structure");
            let child = if record_shape.is_some() {
                let w0 = self.heap.word0(ptr);
                if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                    match self.heap.cold_get(word1_aux_id(self.heap.word1(ptr))) {
                        Some(ColdObject::LargeRecord { fields, .. }) => fields[index],
                        Some(ColdObject::CStruct(data)) => {
                            data.field(index).ok_or(Error::ExpectedStructure)?
                        }
                        _ => unreachable!("validated record"),
                    }
                } else {
                    self.heap.slot(ptr, index)
                }
            } else {
                let w0 = self.heap.word0(ptr);
                if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                    let Some(ColdObject::LargeTagged { fields, .. }) =
                        self.heap.cold_get(word1_aux_id(self.heap.word1(ptr)))
                    else {
                        unreachable!("validated tuple");
                    };
                    fields[index]
                } else {
                    self.heap.slot(ptr, index)
                }
            };
            let dup = self.heap.dup(child)?;
            self.scratch.push(dup);
        }
        charge(&mut self.fuel, 1)?;
        let vals = mem::take(&mut self.scratch);
        let values = self.heap.construct_tagged(TAG_TUPLE, vals.len(), &vals);
        self.scratch.push(values);
        for &index in &indices {
            let label = if let Some(shape) = record_shape {
                let name = shape.fields()[index].as_str();
                charge(&mut self.fuel, name.len().saturating_add(1))?;
                self.heap.alloc_static_str(name)
            } else {
                charge(&mut self.fuel, 1)?;
                FlatVal::UNIT
            };
            self.scratch.push(label);
        }
        charge(&mut self.fuel, 1)?;
        let label_vals = self.scratch.split_off(1);
        let labels = self
            .heap
            .construct_tagged(TAG_TUPLE, label_vals.len(), &label_vals);
        self.scratch.push(labels);
        charge(&mut self.fuel, 1)?;
        self.scratch
            .insert(0, FlatVal::from_bool(record_shape.is_some()));
        let outer = mem::take(&mut self.scratch);
        let tuple = self.heap.construct_tagged(TAG_TUPLE, outer.len(), &outer);
        self.store_value(dst, tuple)
    }

    fn sort_record_shape_indices(
        shape: ShapeId,
        indices: &mut [usize],
        fuel: &mut u64,
    ) -> Result<(), Error> {
        let fields = shape.fields();
        for at in 1..indices.len() {
            let mut at = at;
            while at > 0 {
                let left = fields[indices[at - 1]].as_str();
                let right = fields[indices[at]].as_str();
                charge(
                    fuel,
                    left.len().saturating_add(right.len()).saturating_add(1),
                )?;
                if left.encode_utf16().cmp(right.encode_utf16()).is_le() {
                    break;
                }
                indices.swap(at - 1, at);
                at -= 1;
            }
        }
        Ok(())
    }
}

const _: fn(TagId) = |_| {};
