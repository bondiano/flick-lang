//! Kernel-facing `FlatHeap` runtime operations for `Context.*` maps and lists.

use std::mem;

use flick_core::ir::memory::LayerIntrinsic;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{TAG_LIST, TAG_NONE, TAG_SOME};
use super::layout::{
    OBJ_COLD, OBJ_CONTEXT, OBJ_FLAG_COLD_PAYLOAD, word0_flags, word0_kind, word1_aux_id,
};
use super::ops_kernel_layers::HOST_CTX_KEY;
use super::val::FlatVal;
use crate::causes::DefectSpec;
use crate::heap::{Data, Error};

#[derive(Debug)]
pub enum FlatContextOutcome {
    Value(FlatVal),
    Defect(DefectSpec),
}

impl FlatHeap {
    pub fn expect_context_map(&self, val: FlatVal) -> Result<(), Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedContext)?;
        if word0_kind(self.word0(ptr)) != OBJ_CONTEXT {
            return Err(Error::ExpectedContext);
        }
        Ok(())
    }

    pub fn clone_context_map(&mut self, val: FlatVal) -> Result<crate::StringMap<FlatVal>, Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedContext)?;
        if word0_kind(self.word0(ptr)) != OBJ_CONTEXT {
            return Err(Error::ExpectedContext);
        }
        let cloned = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Context(map)) => map.clone(),
            _ => return Err(Error::ExpectedContext),
        };
        let mut out = crate::StringMap::new();
        for (k, v) in cloned {
            match self.dup(v) {
                Ok(dv) => {
                    out.insert(k, dv);
                }
                Err(e) => {
                    self.drop_values(out.into_values().collect())?;
                    return Err(e);
                }
            }
        }
        Ok(out)
    }

    pub fn merge_context_values(&mut self, contexts: Vec<FlatVal>) -> Result<FlatVal, Error> {
        let mut merged: crate::StringMap<FlatVal> = crate::StringMap::new();
        let mut iter = contexts.into_iter();
        while let Some(ctx) = iter.next() {
            let map = match self.clone_context_map(ctx) {
                Ok(m) => m,
                Err(err) => {
                    self.drop_val(ctx)?;
                    self.drop_values(iter.collect())?;
                    self.drop_values(merged.into_values().collect())?;
                    return Err(err);
                }
            };
            self.drop_val(ctx)?;
            for (k, v) in map {
                if k == HOST_CTX_KEY
                    && let Some(prev) = merged.remove(HOST_CTX_KEY)
                {
                    let combined = self.concat_host_context_lists(prev, v)?;
                    merged.insert(k, combined);
                } else if let Some(old) = merged.insert(k, v) {
                    self.drop_val(old)?;
                }
            }
        }
        Ok(self.alloc_context(merged))
    }

    pub fn clone_list_values(&mut self, list_val: FlatVal) -> Result<Vec<FlatVal>, Error> {
        let (backing_id, offset, len) = self.list_view(list_val)?;
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            match self.project(backing_id.to_ptr_val(), offset + i) {
                Ok(v) => out.push(v),
                Err(e) => {
                    self.drop_values(out)?;
                    return Err(e);
                }
            }
        }
        Ok(out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive LayerIntrinsic context dispatch"
    )]
    pub fn eval_pure_context(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<FlatVal>,
    ) -> Result<FlatContextOutcome, Error> {
        let out = match op {
            LayerIntrinsic::ContextEmpty => {
                self.drop_values(mem::take(scratch))?;
                self.alloc_context(crate::StringMap::new())
            }
            LayerIntrinsic::ContextMake => {
                let imp = scratch.pop().expect("impl");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let mut map = crate::StringMap::new();
                map.insert(key, imp);
                self.alloc_context(map)
            }
            LayerIntrinsic::ContextAdd => {
                let ctx = scratch.pop().expect("ctx");
                let imp = scratch.pop().expect("impl");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let mut map = self.clone_context_map(ctx)?;
                self.drop_val(ctx)?;
                if let Some(old) = map.insert(key, imp) {
                    self.drop_val(old)?;
                }
                self.alloc_context(map)
            }
            LayerIntrinsic::ContextAddOrOmit => {
                let ctx = scratch.pop().expect("ctx");
                let opt = scratch.pop().expect("opt");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let mut map = self.clone_context_map(ctx)?;
                self.drop_val(ctx)?;
                if let Some(imp) = self.extract_opt(opt)? {
                    if let Some(old) = map.insert(key, imp) {
                        self.drop_val(old)?;
                    }
                } else if let Some(old) = map.remove(&key) {
                    self.drop_val(old)?;
                }
                self.alloc_context(map)
            }
            LayerIntrinsic::ContextGet => {
                let ctx = scratch.pop().expect("ctx");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let ptr = self.check_ptr(ctx).map_err(|_| Error::ExpectedContext)?;
                let found = match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Context(map)) => map.get(&key).copied(),
                    _ => return Err(Error::ExpectedContext),
                };
                let Some(val) = found else {
                    self.drop_val(ctx)?;
                    return Ok(FlatContextOutcome::Defect(DefectSpec::custom(format!(
                        "Service not found: {key}"
                    ))));
                };
                let dup = self.dup(val)?;
                self.drop_val(ctx)?;
                dup
            }
            LayerIntrinsic::ContextGetOption => {
                let ctx = scratch.pop().expect("ctx");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let ptr = self.check_ptr(ctx).map_err(|_| Error::ExpectedContext)?;
                let found = match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Context(map)) => map.get(&key).copied(),
                    _ => return Err(Error::ExpectedContext),
                };
                let res = match found {
                    Some(val) => {
                        let d = self.dup(val)?;
                        self.construct_tagged(TAG_SOME, 1, &[d])
                    }
                    None => self.construct_tagged(TAG_NONE, 0, &[]),
                };
                self.drop_val(ctx)?;
                res
            }
            LayerIntrinsic::ContextMerge => {
                let self_ctx = scratch.pop().expect("self ctx");
                let that_ctx = scratch.pop().expect("that ctx");
                self.merge_context_values(vec![self_ctx, that_ctx])?
            }
            LayerIntrinsic::ContextMergeAll => {
                let rest = scratch.pop().expect("rest contexts");
                let first = scratch.pop().expect("first context");
                let mut all = vec![first];
                all.extend(self.clone_list_values(rest)?);
                self.drop_val(rest)?;
                self.merge_context_values(all)?
            }
            LayerIntrinsic::ContextPick => {
                let ctx = scratch.pop().expect("ctx");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let ptr = self.check_ptr(ctx).map_err(|_| Error::ExpectedContext)?;
                let found = match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::Context(map)) => map.get(&key).copied(),
                    _ => return Err(Error::ExpectedContext),
                };
                let mut map = crate::StringMap::new();
                if let Some(val) = found {
                    map.insert(key, self.dup(val)?);
                }
                self.drop_val(ctx)?;
                self.alloc_context(map)
            }
            LayerIntrinsic::ContextOmit => {
                let ctx = scratch.pop().expect("ctx");
                let tag = scratch.pop().expect("tag");
                let key = self.service_tag_key(tag)?;
                self.drop_val(tag)?;
                let mut map = self.clone_context_map(ctx)?;
                self.drop_val(ctx)?;
                if let Some(old) = map.remove(&key) {
                    self.drop_val(old)?;
                }
                self.alloc_context(map)
            }
            LayerIntrinsic::ContextReference => {
                let default_fn = scratch.pop().expect("default fn");
                let key_val = scratch.pop().expect("ref key");
                let key = self.string_slice(key_val)?.to_owned();
                self.drop_val(key_val)?;
                self.alloc_cold(OBJ_COLD, 0, ColdObject::ContextRef { key, default_fn })
            }
            _ => unreachable!("non-pure context intrinsic"),
        };
        Ok(FlatContextOutcome::Value(out))
    }

    pub fn concat_host_context_lists(
        &mut self,
        first: FlatVal,
        second: FlatVal,
    ) -> Result<FlatVal, Error> {
        let mut items = Vec::new();
        for list in [first, second] {
            let count = match self.list_view(list) {
                Ok((_, _, c)) => c,
                Err(e) => {
                    let _ = self.drop_val(list);
                    let _ = self.drop_values(items);
                    return Err(e);
                }
            };
            for i in 0..count {
                match self.project(list, i) {
                    Ok(v) => items.push(v),
                    Err(e) => {
                        let _ = self.drop_val(list);
                        let _ = self.drop_values(items);
                        return Err(e);
                    }
                }
            }
            self.drop_val(list)?;
        }
        Ok(self.construct_tagged(TAG_LIST, items.len(), &items))
    }

    pub fn decode_concurrency(&self, val: FlatVal) -> Result<usize, Error> {
        let Ok((tag, _, len)) = self.tagged_info(val) else {
            return Ok(1);
        };
        let s = tag.as_str();
        if s.ends_with(".Sequential") {
            Ok(1)
        } else if s.ends_with(".Unbounded") {
            Ok(0)
        } else if s.ends_with(".Bounded") && len > 0 {
            let ptr = self.check_ptr(val)?;
            let first = if (word0_flags(self.word0(ptr)) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                self.slot(ptr, 0)
            } else {
                match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::LargeTagged { fields, .. }) => fields[0],
                    _ => return Ok(1),
                }
            };
            #[expect(clippy::cast_sign_loss, reason = "filtered positive i32")]
            let n = first.as_int().filter(|&n| n > 0).map_or(1, |n| n as usize);
            Ok(n)
        } else {
            Ok(1)
        }
    }

    pub fn extract_fiber_list(
        &self,
        execution: usize,
        list_val: FlatVal,
    ) -> Result<Vec<usize>, Error> {
        let (backing_id, offset, len) = self.list_view(list_val)?;
        let ptr = self.check_id(backing_id)?;
        let w0 = self.word0(ptr);
        let mut ids = Vec::with_capacity(len);
        for i in offset..offset + len {
            let elem = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                self.slot(ptr, i)
            } else {
                match self.cold_get(word1_aux_id(self.word1(ptr))) {
                    Some(ColdObject::LargeTagged { fields, .. }) => fields[i],
                    _ => return Err(Error::ExpectedObject),
                }
            };
            let fid = self.leaf_id_of(
                elem,
                || Error::ExpectedFiber,
                |d| match d {
                    Data::FiberHandle { execution: ex, id } if *ex == execution => Some(*id),
                    _ => None,
                },
            )?;
            ids.push(fid);
        }
        Ok(ids)
    }

    pub fn context_ref_parts(&self, val: FlatVal) -> Result<(String, FlatVal), Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedContextRef)?;
        if word0_kind(self.word0(ptr)) != OBJ_COLD {
            return Err(Error::ExpectedContextRef);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::ContextRef { key, default_fn }) => Ok((key.clone(), *default_fn)),
            _ => Err(Error::ExpectedContextRef),
        }
    }
}
