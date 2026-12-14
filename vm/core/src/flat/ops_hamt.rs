//! Low-level `FlatHeap` primitives for persistent 32-way HAMT nodes and collections.

use std::mem;

use crate::heap::Error;
use crate::sandbox::LimitKind;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::TagId;
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_COLD, OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags,
    word0_kind, word0_refcount, word1_aux_id,
};
use super::val::FlatVal;

impl FlatHeap {
    #[inline]
    pub fn check_byte_limit(&mut self) -> Result<(), Error> {
        if self.byte_limit_hit() {
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
    }

    #[inline]
    pub fn is_unique_node(&self, val: FlatVal) -> Result<bool, Error> {
        if !self.reuse_enabled || !val.is_ptr() {
            return Ok(false);
        }
        let ptr = self.check_ptr(val)?;
        Ok(word0_refcount(self.words[ptr as usize]) == 1)
    }

    #[inline]
    pub const fn record_reuse_stat(&mut self) {
        self.stats.reuses += 1;
    }

    #[inline]
    pub fn alloc_hamt_leaf(&mut self, hash: u32, entries: Vec<(FlatVal, FlatVal)>) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::HamtLeaf { hash, entries })
    }

    #[inline]
    pub fn alloc_hamt_branch(&mut self, bitmap: u32, children: Vec<FlatVal>) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::HamtBranch { bitmap, children })
    }

    #[expect(clippy::type_complexity, reason = "returns hash and leaf entry slice")]
    pub fn hamt_leaf_info(&self, val: FlatVal) -> Result<(u32, &[(FlatVal, FlatVal)]), Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_COLD {
            return Err(Error::ExpectedObject);
        }
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        match self.cold_get(aux) {
            Some(ColdObject::HamtLeaf { hash, entries }) => Ok((*hash, entries.as_slice())),
            _ => Err(Error::ExpectedObject),
        }
    }

    pub fn hamt_branch_info(&self, val: FlatVal) -> Result<(u32, &[FlatVal]), Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_COLD {
            return Err(Error::ExpectedObject);
        }
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        match self.cold_get(aux) {
            Some(ColdObject::HamtBranch { bitmap, children }) => Ok((*bitmap, children.as_slice())),
            _ => Err(Error::ExpectedObject),
        }
    }

    pub fn is_hamt_leaf(&self, val: FlatVal) -> Result<bool, Error> {
        if !val.is_ptr() {
            return Ok(false);
        }
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.words[ptr as usize]) != OBJ_COLD {
            return Ok(false);
        }
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        Ok(matches!(
            self.cold_get(aux),
            Some(ColdObject::HamtLeaf { .. })
        ))
    }

    pub fn is_hamt_branch(&self, val: FlatVal) -> Result<bool, Error> {
        if !val.is_ptr() {
            return Ok(false);
        }
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.words[ptr as usize]) != OBJ_COLD {
            return Ok(false);
        }
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        Ok(matches!(
            self.cold_get(aux),
            Some(ColdObject::HamtBranch { .. })
        ))
    }

    pub fn hamt_leaf_push_unique(
        &mut self,
        node: FlatVal,
        k: FlatVal,
        v: FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        if self
            .byte_limit
            .is_some_and(|cap| self.live_bytes + 16 > cap)
        {
            let _ = self.drop_values(vec![k, v]);
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        let Some(ColdObject::HamtLeaf { entries, .. }) = self.cold_get_mut(aux) else {
            let _ = self.drop_values(vec![k, v]);
            return Err(Error::ExpectedObject);
        };
        entries.push((k, v));
        self.add_live_bytes(16);
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_leaf_replace_unique(
        &mut self,
        node: FlatVal,
        idx: usize,
        k: FlatVal,
        v: FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        let Some(ColdObject::HamtLeaf { entries, .. }) = self.cold_get_mut(aux) else {
            let _ = self.drop_values(vec![k, v]);
            return Err(Error::ExpectedObject);
        };
        let (ok, ov) = mem::replace(&mut entries[idx], (k, v));
        self.drop_values(vec![ok, ov])?;
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_leaf_remove_unique(&mut self, node: FlatVal, idx: usize) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        let Some(ColdObject::HamtLeaf { entries, .. }) = self.cold_get_mut(aux) else {
            return Err(Error::ExpectedObject);
        };
        let (ok, ov) = entries.remove(idx);
        self.sub_live_bytes(16);
        self.drop_values(vec![ok, ov])?;
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_branch_insert_unique(
        &mut self,
        node: FlatVal,
        bit: u32,
        idx: usize,
        child: FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        if self.byte_limit.is_some_and(|cap| self.live_bytes + 8 > cap) {
            let _ = self.drop_val(child);
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        let Some(ColdObject::HamtBranch { bitmap, children }) = self.cold_get_mut(aux) else {
            let _ = self.drop_val(child);
            return Err(Error::ExpectedObject);
        };
        *bitmap |= bit;
        children.insert(idx, child);
        self.add_live_bytes(8);
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_branch_replace_unique(
        &mut self,
        node: FlatVal,
        idx: usize,
        child: FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        let Some(ColdObject::HamtBranch { children, .. }) = self.cold_get_mut(aux) else {
            let _ = self.drop_val(child);
            return Err(Error::ExpectedObject);
        };
        let old = mem::replace(&mut children[idx], child);
        self.drop_val(old)?;
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_branch_remove_unique(
        &mut self,
        node: FlatVal,
        bit: u32,
        idx: usize,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(node)?;
        let aux = word1_aux_id(self.words[ptr as usize + 1]);
        let Some(ColdObject::HamtBranch { bitmap, children }) = self.cold_get_mut(aux) else {
            return Err(Error::ExpectedObject);
        };
        *bitmap &= !bit;
        let old = children.remove(idx);
        self.sub_live_bytes(8);
        self.drop_val(old)?;
        self.stats.reuses += 1;
        Ok(())
    }

    pub fn hamt_inplace_update_collection(
        &mut self,
        coll: FlatVal,
        new_root: Option<FlatVal>,
        new_size: i32,
    ) -> Result<FlatVal, Error> {
        let Ok(ptr) = self.check_ptr(coll) else {
            if let Some(r) = new_root {
                let _ = self.drop_val(r);
            }
            return Err(Error::ExpectedObject);
        };
        let w0 = self.words[ptr as usize];
        let kind = word0_kind(w0);
        if kind != OBJ_TAGGED && kind != OBJ_AGGREGATE {
            if let Some(r) = new_root {
                let _ = self.drop_val(r);
            }
            return Err(Error::ExpectedObject);
        }
        let size_val = FlatVal::from_int(new_size);
        let old_root = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            self.words[ptr as usize + HEADER_WORDS + 2] = size_val.raw();
            new_root.map(|r| {
                let prev = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + 1]);
                self.words[ptr as usize + HEADER_WORDS + 1] = r.raw();
                prev
            })
        } else {
            let aux = word1_aux_id(self.words[ptr as usize + 1]);
            let fields = match self.cold_get_mut(aux) {
                Some(
                    ColdObject::LargeTagged { fields, .. }
                    | ColdObject::LargeAggregate { fields, .. },
                ) if fields.len() == 3 => fields,
                _ => {
                    if let Some(r) = new_root {
                        let _ = self.drop_val(r);
                    }
                    return Err(Error::ExpectedObject);
                }
            };
            fields[2] = size_val;
            new_root.map(|r| mem::replace(&mut fields[1], r))
        };
        if let Some(old) = old_root {
            self.drop_val(old)?;
        }
        self.stats.reuses += 1;
        self.dup(coll)
    }

    pub fn tagged_slice_fields(&self, val: FlatVal) -> Result<(TagId, [FlatVal; 3]), Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        let kind = word0_kind(w0);
        if kind != OBJ_TAGGED && kind != OBJ_AGGREGATE {
            return Err(Error::ExpectedObject);
        }
        let w1 = self.words[ptr as usize + 1];
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            if super::layout::word0_slot_count(w0) != 3 || super::layout::word1_meta(w1) != 3 {
                return Err(Error::ExpectedObject);
            }
            Ok((
                TagId::from_raw(word1_aux_id(w1)),
                [
                    FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]),
                    FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + 1]),
                    FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + 2]),
                ],
            ))
        } else {
            match self.cold_get(word1_aux_id(w1)) {
                Some(
                    ColdObject::LargeTagged {
                        tag,
                        ordinary_fields,
                        fields,
                    }
                    | ColdObject::LargeAggregate {
                        tag,
                        ordinary_fields,
                        fields,
                    },
                ) if *ordinary_fields == 3 && fields.len() == 3 => {
                    Ok((*tag, [fields[0], fields[1], fields[2]]))
                }
                _ => Err(Error::ExpectedObject),
            }
        }
    }
}
