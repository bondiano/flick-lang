//! Dictionary construction, method lookup, pooled closed-dictionary loading,
//! and structural view execution for the Engine.

use std::mem;

use flick_core::ir::Lit;

use flick_vm_core::{Data, DictionaryValue, Error, ObjectId, Value};

use super::machine::{End, GlobalState, Machine, RegVal};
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
        self.heap.admit_values(&self.scratch)?;
        let values = mem::take(&mut self.scratch);
        let built = entries
            .iter()
            .zip(values)
            .map(|(&(field_id, _, is_getter), value)| {
                let entry = if is_getter {
                    DictionaryValue::Getter(value)
                } else {
                    DictionaryValue::Value(value)
                };
                (self.image.dictionary_label_ids[field_id], entry)
            })
            .collect();
        let val = self.heap.allocate(Data::Dictionary(built));
        self.store_raw(dst, RegVal::from_value(val));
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
        let Value::Object(token) = &receiver else {
            return Err(Error::ExpectedDictionary);
        };
        let Data::Dictionary(entries) = &self.heap.object(token.id())?.data else {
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
                selected = Some((
                    entry.value().representation(),
                    matches!(entry, DictionaryValue::Getter(_)),
                ));
                break;
            }
        }
        let (val_rep, is_getter) = selected
            .ok_or_else(|| Error::MissingMethod(self.image.dictionary_fields[field_id].clone()))?;
        let val = self.heap.dup(&val_rep)?;
        if !is_getter {
            return self.store_value(dst, val);
        }
        self.scratch.push(val);
        let recv_dup = self.heap.dup(&receiver)?;
        let getter = self.scratch.pop().expect("staged getter");
        self.apply_reg(
            RegVal::from_value(getter),
            RegVal::from_value(recv_dup),
            End::Store(dst),
            false,
        )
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
            || self.pool_cache[pool_id].is_empty()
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
        let cached = self.pool_cache[pool_id].clone_rep();
        if !cached.needs_heap_drop() && !cached.needs_admit() {
            return Some(self.store_reg_at(base, dst, cached).map(|()| hit_pc));
        }
        match self.dup_reg(&cached) {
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
                .resize_with(self.image.dict_pool.len(), || RegVal::Empty);
        }
        if self.pool_cache[pool_id].is_empty() {
            self.ensure_pool_materialized(pool_id)?;
        }
        let cached = self.pool_cache[pool_id].clone_rep();
        let dup = self.dup_reg(&cached)?;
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
            if self.pool_cache[id].is_empty() {
                let reg = self.build_pool_node(id)?;
                self.pool_cache[id] = reg;
            }
        }
        Ok(())
    }

    pub(super) fn eval_pool_val(&mut self, val: &PoolVal) -> Result<Value, Error> {
        match val {
            PoolVal::Immediate(imm) => Ok(imm.to_value()),
            PoolVal::String(s) => self.heap.literal(&Lit::String(s.clone())),
            PoolVal::StaticClosure(code) => Ok(self.heap.allocate(Data::Closure {
                execution: self.execution,
                code: self.image.ir_codes[*code],
                captures: Vec::new(),
            })),
            PoolVal::Node(id) => {
                let rep = self.pool_cache[*id].clone_rep();
                let reg = self.dup_reg(&rep)?;
                Ok(self.materialize_reg(reg))
            }
        }
    }

    fn build_pool_node(&mut self, id: usize) -> Result<RegVal, Error> {
        let kind = self.image.dict_pool[id].kind.clone();
        match kind {
            PoolNodeKind::Closure { code, captures } => {
                if captures.is_empty() {
                    return Ok(RegVal::StaticClosure(code));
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
                Ok(RegVal::from_value(self.heap.allocate(Data::Closure {
                    execution: self.execution,
                    code: self.image.ir_codes[code],
                    captures: built,
                })))
            }
            PoolNodeKind::Dictionary { entries } => {
                let mut built = Vec::with_capacity(entries.len());
                for (field_id, is_getter, val) in &entries {
                    let v = match self.eval_pool_val(val) {
                        Ok(v) => v,
                        Err(e) => {
                            let vals = built
                                .into_iter()
                                .map(|(_, dv): (_, DictionaryValue)| dv.into_value())
                                .collect();
                            let _ = self.heap.drop_values(vals);
                            return Err(e);
                        }
                    };
                    let dv = if *is_getter {
                        DictionaryValue::Getter(v)
                    } else {
                        DictionaryValue::Value(v)
                    };
                    built.push((self.image.dictionary_label_ids[*field_id], dv));
                }
                Ok(RegVal::from_value(
                    self.heap.allocate(Data::Dictionary(built)),
                ))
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
                let tag_name = self.image.tags[tag].clone();
                let val = self
                    .heap
                    .construct_with_rep_and_layout(&tag_name, f_vals, d_vals, rep, layout)?;
                Ok(RegVal::from_value(val))
            }
            PoolNodeKind::Record { fields } => {
                let mut built = Vec::with_capacity(fields.len());
                for (name, val) in &fields {
                    built.push((name.clone(), self.eval_pool_val(val)?));
                }
                Ok(RegVal::from_value(self.heap.record(built)?))
            }
        }
    }

    pub(super) fn exec_structure(
        &mut self,
        dst: usize,
        object: usize,
        expected: usize,
    ) -> Result<(), Error> {
        let receiver = self.peek_reg(object)?;
        let (obj_id, record, count) = match receiver {
            RegVal::Unit => (None, false, 0),
            RegVal::Object(token) => match &self.heap.object(token.id())?.data {
                Data::Record(fields) => (Some(token.id()), true, fields.len()),
                Data::Tagged {
                    tag,
                    ordinary_fields,
                    fields,
                    ..
                } if tag == "$tuple" && *ordinary_fields == fields.len() => {
                    (Some(token.id()), false, fields.len())
                }
                _ => return Err(Error::ExpectedStructure),
            },
            RegVal::StaticClosure(_) => return Err(Error::ExpectedObject),
            _ => return Err(Error::ExpectedStructure),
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
        if record {
            self.sort_record_fields(obj_id.expect("record object"), &mut indices)?;
        }
        for &index in &indices {
            charge(&mut self.fuel, 1)?;
            let id = obj_id.expect("nonempty structure");
            let val_rep = match &self.heap.object(id)?.data {
                Data::Record(fields) => fields.entry(index).1.representation(),
                Data::Tagged { fields, .. } => fields[index].representation(),
                _ => unreachable!("validated structure"),
            };
            let dup = self.heap.dup(&val_rep)?;
            self.scratch.push(dup);
        }
        charge(&mut self.fuel, 1)?;
        let values = self
            .heap
            .construct("$tuple", mem::take(&mut self.scratch))?;
        self.scratch.push(values);
        for &index in &indices {
            let label = if record {
                let name = {
                    let Data::Record(fields) = &self.heap.object(obj_id.expect("record"))?.data
                    else {
                        unreachable!("validated record");
                    };
                    charge(
                        &mut self.fuel,
                        fields.entry(index).0.len().saturating_add(1),
                    )?;
                    fields.entry(index).0.clone()
                };
                self.heap.literal(&Lit::String(name))?
            } else {
                charge(&mut self.fuel, 1)?;
                Value::Unit
            };
            self.scratch.push(label);
        }
        charge(&mut self.fuel, 1)?;
        let labels = self.heap.construct("$tuple", self.scratch.split_off(1))?;
        self.scratch.push(labels);
        charge(&mut self.fuel, 1)?;
        self.scratch.insert(0, Value::Bool(record));
        let tuple = self
            .heap
            .construct("$tuple", mem::take(&mut self.scratch))?;
        self.store_value(dst, tuple)
    }

    fn sort_record_fields(&mut self, object: ObjectId, indices: &mut [usize]) -> Result<(), Error> {
        let Data::Record(fields) = &self.heap.object(object)?.data else {
            unreachable!("record field order");
        };
        for at in 1..indices.len() {
            let mut at = at;
            while at > 0 {
                let left = fields.entry(indices[at - 1]).0;
                let right = fields.entry(indices[at]).0;
                charge(
                    &mut self.fuel,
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
