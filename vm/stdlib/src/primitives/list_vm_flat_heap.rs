//! Engine [`FlatHeap`]/[`FlatVal`] implementation of [`super::list_vm_heap::ListVmHeap`].

use std::cmp::Ordering;

use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::flat::{
    FlatHeap, FlatId, FlatVal, TAG_LIST, TAG_NONE, TAG_ORDERING_EQ, TAG_ORDERING_GT,
    TAG_ORDERING_LT, TAG_SOME, TAG_TUPLE, TagId,
};
use flick_vm_core::{Error, tagged_boundary};

use super::list_vm_heap::ListVmHeap;
use super::{Fuel, charge};

fn flat_construct_checked(
    heap: &mut FlatHeap,
    tag: TagId,
    elems: &[FlatVal],
) -> Result<FlatVal, Error> {
    let out = heap.construct_tagged(tag, elems.len(), elems);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(out);
        return Err(err);
    }
    Ok(out)
}

fn flat_slot_at(heap: &FlatHeap, ptr: u32, idx: usize) -> Result<FlatVal, Error> {
    let w0 = heap.word0(ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok(heap.slot(ptr, idx))
    } else if let Some(
        ColdObject::LargeTagged { fields, .. } | ColdObject::LargeAggregate { fields, .. },
    ) = heap.cold_get(word1_aux_id(heap.word1(ptr)))
    {
        fields.get(idx).copied().ok_or(Error::PatternKind("list"))
    } else {
        Err(Error::PatternKind("list"))
    }
}

impl ListVmHeap for FlatHeap {
    type Val = FlatVal;
    type Id = FlatId;
    type Rep = FlatVal;

    #[inline]
    fn unit_val() -> FlatVal {
        FlatVal::UNIT
    }

    #[inline]
    fn bool_val(b: bool) -> FlatVal {
        FlatVal::from_bool(b)
    }

    #[inline]
    fn int_val(i: i32) -> FlatVal {
        FlatVal::from_int(i)
    }

    #[inline]
    fn as_bool(val: &FlatVal) -> Option<bool> {
        val.as_bool()
    }

    fn admit_values(&self, vals: &[FlatVal]) -> Result<(), Error> {
        self.admit_ordinary_slice(vals)
    }

    #[inline]
    fn dup(&mut self, val: &FlatVal) -> Result<FlatVal, Error> {
        FlatHeap::dup(self, *val)
    }

    #[inline]
    fn drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        FlatHeap::drop_val(self, val)
    }

    #[inline]
    fn drop_vals(&mut self, vals: Vec<FlatVal>) -> Result<(), Error> {
        FlatHeap::drop_values(self, vals)
    }

    fn construct_list(&mut self, elems: Vec<FlatVal>) -> Result<FlatVal, Error> {
        flat_construct_checked(self, TAG_LIST, &elems)
    }

    fn construct_tuple(&mut self, elems: Vec<FlatVal>) -> Result<FlatVal, Error> {
        flat_construct_checked(self, TAG_TUPLE, &elems)
    }

    fn construct_none(&mut self) -> Result<FlatVal, Error> {
        flat_construct_checked(self, TAG_NONE, &[])
    }

    fn construct_some(&mut self, inner: FlatVal) -> Result<FlatVal, Error> {
        flat_construct_checked(self, TAG_SOME, &[inner])
    }

    #[inline]
    fn read_ordering(&self, value: &FlatVal) -> Result<Ordering, Error> {
        if let Some(tid) = value.as_nominal_tag_id() {
            return if tid == TAG_ORDERING_LT.raw() {
                Ok(Ordering::Less)
            } else if tid == TAG_ORDERING_EQ.raw() {
                Ok(Ordering::Equal)
            } else if tid == TAG_ORDERING_GT.raw() {
                Ok(Ordering::Greater)
            } else {
                Err(Error::PatternKind("Prelude.Ordering"))
            };
        }
        let (tag, ord, len) = self
            .tagged_info(*value)
            .map_err(|_| Error::PatternKind("Prelude.Ordering"))?;
        if ord != 0 || len != 0 {
            return Err(Error::PatternKind("Prelude.Ordering"));
        }
        if tag == TAG_ORDERING_LT {
            Ok(Ordering::Less)
        } else if tag == TAG_ORDERING_EQ {
            Ok(Ordering::Equal)
        } else if tag == TAG_ORDERING_GT {
            Ok(Ordering::Greater)
        } else {
            Err(Error::PatternKind("Prelude.Ordering"))
        }
    }

    fn unpack_option(&mut self, val: FlatVal) -> Result<Option<FlatVal>, Error> {
        if let Some(tid) = val.as_nominal_tag_id() {
            if tid == TAG_NONE.raw() {
                return Ok(None);
            }
            return Err(Error::PatternKind("Prelude.Option"));
        }
        let Ok(ptr) = self.check_ptr(val) else {
            let _ = self.drop_val(val);
            return Err(Error::PatternKind("Prelude.Option"));
        };
        let kind = word0_kind(self.word0(ptr));
        if kind != OBJ_TAGGED && kind != OBJ_AGGREGATE {
            let _ = self.drop_val(val);
            return Err(Error::PatternKind("Prelude.Option"));
        }
        let (tag, ord, len, _) = match self.aggregate_info(val) {
            Ok(info) => info,
            Err(err) => {
                let _ = self.drop_val(val);
                return Err(err);
            }
        };
        if let Err(err) = tagged_boundary(tag.as_str(), ord, len) {
            let _ = self.drop_val(val);
            return Err(err);
        }
        if tag == TAG_SOME && ord == 1 && len == 1 {
            let inner = match self.project(val, 0) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.drop_val(val);
                    return Err(err);
                }
            };
            self.drop_val(val)?;
            Ok(Some(inner))
        } else if tag == TAG_NONE && ord == 0 && len == 0 {
            self.drop_val(val)?;
            Ok(None)
        } else {
            let _ = self.drop_val(val);
            Err(Error::PatternKind("Prelude.Option"))
        }
    }

    fn slice_reps(&self, list: &FlatVal) -> Result<Vec<FlatVal>, Error> {
        let (backing, offset, len) = self.list_view(*list)?;
        let ptr = backing.word_idx;
        let w0 = self.word0(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let mut out = Vec::with_capacity(len);
            for i in offset..offset + len {
                out.push(self.slot(ptr, i));
            }
            Ok(out)
        } else if let Some(ColdObject::LargeTagged { fields, .. }) =
            self.cold_get(word1_aux_id(self.word1(ptr)))
        {
            Ok(fields[offset..offset + len].to_vec())
        } else {
            Err(Error::PatternKind("list"))
        }
    }

    #[inline]
    fn dup_rep(&mut self, rep: &FlatVal) -> Result<FlatVal, Error> {
        FlatHeap::dup(self, *rep)
    }

    fn dup_reps(&mut self, reps: &[FlatVal]) -> Result<Vec<FlatVal>, Error> {
        let mut out = Vec::with_capacity(reps.len());
        for &r in reps {
            match FlatHeap::dup(self, r) {
                Ok(v) => out.push(v),
                Err(err) => {
                    let _ = self.drop_values(out);
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    fn normalize_cb_input(&mut self, val: FlatVal, allow_tuple: bool) -> Result<FlatVal, Error> {
        if !allow_tuple || !val.is_ptr() {
            return Ok(val);
        }
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_AGGREGATE {
            return Ok(val);
        }
        let (tag, ord, len, _) = match self.aggregate_info(val) {
            Ok(info) => info,
            Err(err) => {
                let _ = self.drop_val(val);
                return Err(err);
            }
        };
        if tag != TAG_TUPLE {
            let _ = self.drop_val(val);
            return Err(Error::PatternKind("list"));
        }
        if let Err(err) = tagged_boundary("$tuple", ord, len) {
            let _ = self.drop_val(val);
            return Err(err);
        }
        let mut fields = Vec::with_capacity(len);
        for i in 0..len {
            let slot = match flat_slot_at(self, ptr, i) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.drop_values(fields);
                    let _ = self.drop_val(val);
                    return Err(err);
                }
            };
            match FlatHeap::dup(self, slot) {
                Ok(v) => fields.push(v),
                Err(err) => {
                    let _ = self.drop_values(fields);
                    let _ = self.drop_val(val);
                    return Err(err);
                }
            }
        }
        self.drop_val(val)?;
        flat_construct_checked(self, TAG_LIST, &fields)
    }

    fn list_or_tuple_view(
        &self,
        value: &FlatVal,
        allow_tuple: bool,
    ) -> Result<(FlatId, usize, usize), Error> {
        match self.list_view(*value) {
            Ok(view) => Ok(view),
            Err(Error::PatternKind("list")) if allow_tuple => {
                let ptr = self
                    .check_ptr(*value)
                    .map_err(|_| Error::PatternKind("list"))?;
                if word0_kind(self.word0(ptr)) != OBJ_TAGGED {
                    return Err(Error::PatternKind("list"));
                }
                let (tag, ord, len) = self.tagged_info(*value)?;
                if tag != TAG_TUPLE {
                    return Err(Error::PatternKind("list"));
                }
                tagged_boundary("$tuple", ord, len)?;
                Ok((FlatId::from_ptr_val(*value).expect("ptr"), 0, len))
            }
            Err(err) => Err(err),
        }
    }

    #[inline]
    fn elem_dup(&mut self, backing: FlatId, index: usize) -> Result<FlatVal, Error> {
        let ptr = self.check_id(backing)?;
        let slot = flat_slot_at(self, ptr, index)?;
        FlatHeap::dup(self, slot)
    }

    fn append_flat_map_row(
        &mut self,
        row: FlatVal,
        out: &mut Vec<FlatVal>,
        fuel: Fuel<'_>,
    ) -> Result<(), Error> {
        if row.is_ptr()
            && let Ok(ptr) = self.check_ptr(row)
            && word0_kind(self.word0(ptr)) == OBJ_AGGREGATE
        {
            let (tag, ord, len, _) = match self.aggregate_info(row) {
                Ok(info) => info,
                Err(err) => {
                    let _ = self.drop_val(row);
                    return Err(err);
                }
            };
            if tag != TAG_TUPLE {
                let _ = self.drop_val(row);
                return Err(Error::PatternKind("list"));
            }
            if let Err(err) = tagged_boundary("$tuple", ord, len) {
                let _ = self.drop_val(row);
                return Err(err);
            }
            if let Err(err) = charge(fuel, len) {
                let _ = self.drop_val(row);
                return Err(err);
            }
            out.reserve(len);
            for i in 0..len {
                let slot = match flat_slot_at(self, ptr, i) {
                    Ok(v) => v,
                    Err(err) => {
                        let _ = self.drop_val(row);
                        return Err(err);
                    }
                };
                match FlatHeap::dup(self, slot) {
                    Ok(v) => out.push(v),
                    Err(err) => {
                        let _ = self.drop_val(row);
                        return Err(err);
                    }
                }
            }
            return self.drop_val(row);
        }

        let (backing, offset, len) = match self.list_or_tuple_view(&row, true) {
            Ok(view) => view,
            Err(err) => {
                let _ = self.drop_val(row);
                return Err(err);
            }
        };
        if let Err(err) = charge(fuel, len) {
            let _ = self.drop_val(row);
            return Err(err);
        }
        out.reserve(len);
        for i in 0..len {
            match self.elem_dup(backing, offset + i) {
                Ok(v) => out.push(v),
                Err(err) => {
                    let _ = self.drop_val(row);
                    return Err(err);
                }
            }
        }
        self.drop_val(row)
    }
}
