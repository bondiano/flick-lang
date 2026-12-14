#[derive(Clone, Copy)]
enum AppendTarget {
    Flat(ObjectId),
    PrefixSlice {
        slice_id: ObjectId,
        backing_id: ObjectId,
        len: usize,
    },
}

impl Heap {
    /// Consumes `left` and `right` to evaluate `left ++ right`.
    ///
    /// Mutates `left` in place when reuse is enabled and `left` has an
    /// unaliased `$list` backing (including a unique zero-offset `ListSlice`
    /// whose backing is also unique), giving O(1) amortized appends while
    /// preserving immutable slice/prefix semantics whenever shared.
    pub fn list_concat_owned(&mut self, left: Value, right: Value) -> Result<Value, Error> {
        self.ensure_owned([&left, &right])?;
        let left_view = match self.list_view(&left) {
            Ok(view) => view,
            Err(Error::PatternKind(_)) => {
                self.drop_values(vec![left, right])?;
                return Err(Error::UnsupportedPrimitive("list concat receiver".into()));
            }
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        let right_view = match self.list_view(&right) {
            Ok(view) => view,
            Err(Error::PatternKind(_)) => {
                self.drop_values(vec![left, right])?;
                return Err(Error::UnsupportedPrimitive("list concat receiver".into()));
            }
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        let (_, _, left_len) = left_view;
        let (right_id, right_off, right_len) = right_view;

        if left_len == 0 {
            self.drop_value(left)?;
            return Ok(right);
        }
        if right_len == 0 {
            self.drop_value(right)?;
            return Ok(left);
        }

        if let Some(target) = self.unique_list_append_target(&left)? {
            return self.append_list_in_place(
                left,
                right,
                target,
                right_id,
                right_off,
                right_len,
            );
        }

        self.concat_list_fresh(left, right, left_view, right_view)
    }

    fn unique_list_append_target(&self, left: &Value) -> Result<Option<AppendTarget>, Error> {
        if !self.reuse_enabled {
            return Ok(None);
        }
        let Value::Object(token) = left else {
            return Ok(None);
        };
        let obj = self.object(token.id)?;
        if obj.references != 1 {
            return Ok(None);
        }
        match &obj.data {
            Data::Tagged { tag, .. } if tag == "$list" => Ok(Some(AppendTarget::Flat(token.id))),
            Data::ListSlice {
                backing,
                offset: 0,
                len,
            } => {
                let Value::Object(backing_token) = backing else {
                    return Ok(None);
                };
                let backing_obj = self.object(backing_token.id)?;
                if backing_obj.references != 1 {
                    return Ok(None);
                }
                Ok(Some(AppendTarget::PrefixSlice {
                    slice_id: token.id,
                    backing_id: backing_token.id,
                    len: *len,
                }))
            }
            _ => Ok(None),
        }
    }

    fn list_slice_inline_bytes(
        &self,
        id: ObjectId,
        offset: usize,
        len: usize,
    ) -> Result<usize, Error> {
        let Data::Tagged { fields, .. } = &self.object(id)?.data else {
            return Err(Error::PatternKind("list"));
        };
        Ok(fields[offset..offset + len]
            .iter()
            .map(value_inline_bytes)
            .fold(0usize, usize::saturating_add))
    }

    fn is_unique_flat_list(&self, value: &Value) -> Result<Option<ObjectId>, Error> {
        let Value::Object(token) = value else {
            return Ok(None);
        };
        let obj = self.object(token.id)?;
        if obj.references != 1 {
            return Ok(None);
        }
        match &obj.data {
            Data::Tagged { tag, .. } if tag == "$list" => Ok(Some(token.id)),
            _ => Ok(None),
        }
    }

    fn take_unique_flat_list_fields(
        &mut self,
        id: ObjectId,
        removed_bytes: usize,
    ) -> Result<Vec<Value>, Error> {
        let taken = {
            let obj = self.object_mut(id)?;
            let Data::Tagged {
                ordinary_fields,
                fields,
                layout,
                ..
            } = &mut obj.data
            else {
                return Err(Error::PatternKind("list"));
            };
            *ordinary_fields = 0;
            *layout = None;
            obj.bytes -= removed_bytes;
            mem::take(fields)
        };
        self.live_bytes -= removed_bytes;
        Ok(taken)
    }

    fn copy_slice_values(
        &mut self,
        src_id: ObjectId,
        offset: usize,
        len: usize,
    ) -> Result<Vec<Value>, Error> {
        let mut out = Vec::new();
        if out.try_reserve(len).is_err() {
            self.mark_byte_limit_exceeded();
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        for i in 0..len {
            let rep = {
                let Data::Tagged { fields, .. } = &self.object(src_id)?.data else {
                    self.drop_values(out)?;
                    return Err(Error::PatternKind("list"));
                };
                fields[offset + i].representation()
            };
            match self.dup(&rep) {
                Ok(v) => out.push(v),
                Err(err) => {
                    self.drop_values(out)?;
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    fn append_list_in_place(
        &mut self,
        left: Value,
        right: Value,
        target: AppendTarget,
        right_id: ObjectId,
        right_off: usize,
        right_len: usize,
    ) -> Result<Value, Error> {
        let added_bytes = self.list_slice_inline_bytes(right_id, right_off, right_len)?;
        let (target_id, removed_tail_bytes, slice_prefix_len) = match target {
            AppendTarget::Flat(id) => (id, 0usize, None),
            AppendTarget::PrefixSlice {
                backing_id, len, ..
            } => {
                let total_len = match &self.object(backing_id)?.data {
                    Data::Tagged { fields, .. } => fields.len(),
                    _ => return Err(Error::PatternKind("list")),
                };
                let dead = self.list_slice_inline_bytes(
                    backing_id,
                    len,
                    total_len.saturating_sub(len),
                )?;
                (backing_id, dead, Some(len))
            }
        };

        if let Err(err) = self.reserve_growth_bytes(added_bytes.saturating_sub(removed_tail_bytes)) {
            self.drop_values(vec![left, right])?;
            return Err(err);
        }

        let unique_right = self.is_unique_flat_list(&right)?;
        let tail_vals = if let Some(r_id) = unique_right {
            let vals = self.take_unique_flat_list_fields(r_id, added_bytes)?;
            self.drop_value(right)?;
            vals
        } else {
            let vals = match self.copy_slice_values(right_id, right_off, right_len) {
                Ok(v) => v,
                Err(err) => {
                    self.drop_values(vec![left, right])?;
                    return Err(err);
                }
            };
            self.drop_value(right)?;
            vals
        };

        let result_val = if let Some(prefix_len) = slice_prefix_len {
            let AppendTarget::PrefixSlice { slice_id, .. } = target else {
                unreachable!("prefix slice len set");
            };
            match self.unwrap_prefix_slice(
                left,
                slice_id,
                target_id,
                prefix_len,
                removed_tail_bytes,
            ) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.drop_values(tail_vals);
                    return Err(err);
                }
            }
        } else {
            left
        };

        // Append amortizes storage capacity geometrically via Vec::try_reserve.
        {
            let obj = self.object_mut(target_id)?;
            let Data::Tagged { fields, .. } = &mut obj.data else {
                self.drop_values(tail_vals)?;
                self.drop_value(result_val)?;
                return Err(Error::PatternKind("list"));
            };
            if fields.try_reserve(tail_vals.len()).is_err() {
                self.drop_values(tail_vals)?;
                self.drop_value(result_val)?;
                self.mark_byte_limit_exceeded();
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
        }
        {
            let obj = self.object_mut(target_id)?;
            let Data::Tagged {
                ordinary_fields,
                fields,
                layout,
                ..
            } = &mut obj.data
            else {
                unreachable!("verified flat list target");
            };
            fields.extend(tail_vals);
            *ordinary_fields = fields.len();
            *layout = None;
            obj.bytes = obj.bytes.saturating_add(added_bytes);
        }
        self.live_bytes = self.live_bytes.saturating_add(added_bytes);
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
        self.stats.reuses += 1;
        self.enforce_utf16_cache_limit();
        Ok(result_val)
    }

    fn unwrap_prefix_slice(
        &mut self,
        left: Value,
        slice_id: ObjectId,
        target_id: ObjectId,
        prefix_len: usize,
        removed_tail_bytes: usize,
    ) -> Result<Value, Error> {
        let backing_val = {
            let obj = self.object_mut(slice_id)?;
            let Data::ListSlice {
                backing,
                offset,
                len,
            } = &mut obj.data
            else {
                self.drop_value(left)?;
                return Err(Error::PatternKind("list"));
            };
            *offset = 0;
            *len = 0;
            mem::replace(backing, Value::Unit)
        };
        self.drop_value(left)?;
        let dead_tail = {
            let obj = self.object_mut(target_id)?;
            let Data::Tagged {
                ordinary_fields,
                fields,
                layout,
                ..
            } = &mut obj.data
            else {
                self.drop_value(backing_val)?;
                return Err(Error::PatternKind("list"));
            };
            let dead: Vec<Value> = fields.drain(prefix_len..).collect();
            *ordinary_fields = fields.len();
            *layout = None;
            obj.bytes -= removed_tail_bytes;
            dead
        };
        self.live_bytes -= removed_tail_bytes;
        self.drop_values(dead_tail)?;
        Ok(backing_val)
    }

    fn concat_list_fresh(
        &mut self,
        left: Value,
        right: Value,
        left_view: (ObjectId, usize, usize),
        right_view: (ObjectId, usize, usize),
    ) -> Result<Value, Error> {
        let (left_id, left_off, left_len) = left_view;
        let (right_id, right_off, right_len) = right_view;
        let total_len = left_len
            .checked_add(right_len)
            .ok_or(Error::ConstructorFieldOverflow)?;
        let left_bytes = self.list_slice_inline_bytes(left_id, left_off, left_len)?;
        let right_bytes = self.list_slice_inline_bytes(right_id, right_off, right_len)?;
        let alloc_bytes = OBJECT_HEADER_BYTES
            .saturating_add("$list".len())
            .saturating_add(left_bytes.saturating_add(right_bytes));
        if let Err(err) = self.reserve_growth_bytes(alloc_bytes) {
            self.drop_values(vec![left, right])?;
            return Err(err);
        }

        let mut fields = Vec::new();
        if fields.try_reserve(total_len).is_err() {
            self.drop_values(vec![left, right])?;
            self.mark_byte_limit_exceeded();
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }

        let left_copy = match self.copy_slice_values(left_id, left_off, left_len) {
            Ok(vals) => vals,
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        fields.extend(left_copy);
        self.drop_value(left)?;

        let right_copy = if let Some(r_id) = self.is_unique_flat_list(&right)? {
            let vals = self.take_unique_flat_list_fields(r_id, right_bytes)?;
            self.drop_value(right)?;
            vals
        } else {
            let vals = match self.copy_slice_values(right_id, right_off, right_len) {
                Ok(v) => v,
                Err(err) => {
                    self.drop_values(fields)?;
                    self.drop_value(right)?;
                    return Err(err);
                }
            };
            self.drop_value(right)?;
            vals
        };
        fields.extend(right_copy);
        self.construct("$list", fields)
    }
}

#[cfg(test)]
mod list_append_tests {
    use super::*;

    fn int_list(heap: &mut Heap, values: &[i32]) -> Value {
        heap.construct("$list", values.iter().copied().map(Value::Int).collect())
            .expect("list")
    }

    fn collect_ints(heap: &Heap, value: &Value) -> Vec<i32> {
        let (id, off, len) = heap.list_view(value).expect("list view");
        let Data::Tagged { fields, .. } = &heap.object(id).expect("obj").data else {
            unreachable!()
        };
        fields[off..off + len]
            .iter()
            .map(|v| match v {
                Value::Int(i) => *i,
                other => panic!("expected Int, got {other:?}"),
            })
            .collect()
    }

    #[test]
    fn list_concat_owned_reuses_unique_list_and_tracks_live_bytes() {
        let mut heap = Heap::default();
        let mut acc = int_list(&mut heap, &[]);
        for i in 0..200 {
            let tail = int_list(&mut heap, &[i]);
            let prev_id = acc.object_id();
            acc = heap.list_concat_owned(acc, tail).expect("append");
            if i > 0 {
                assert_eq!(acc.object_id(), prev_id, "unique backing mutated in place");
            }
        }
        assert_eq!(collect_ints(&heap, &acc), (0..200).collect::<Vec<_>>());
        assert_eq!(heap.stats().reuses, 199);
        let expected = heap.construct("$list", (0..200).map(Value::Int).collect()).expect("cmp");
        let single_size = heap.object(acc.object_id().expect("id")).expect("o").bytes;
        let cmp_size = heap.object(expected.object_id().expect("id")).expect("o").bytes;
        assert_eq!(single_size, cmp_size);
        heap.drop_values(vec![acc, expected]).expect("drop");
        heap.finish().expect("no leaks");
    }

    #[test]
    fn list_concat_owned_preserves_shared_list_and_slice_semantics() {
        let mut heap = Heap::default();
        let base = int_list(&mut heap, &[1, 2, 3, 4]);
        let shared = heap.dup(&base).expect("dup");
        let tail = int_list(&mut heap, &[5]);
        let extended = heap.list_concat_owned(shared, tail).expect("concat");
        assert_ne!(extended.object_id(), base.object_id());
        assert_eq!(collect_ints(&heap, &base), vec![1, 2, 3, 4]);
        assert_eq!(collect_ints(&heap, &extended), vec![1, 2, 3, 4, 5]);

        // Zero-offset slice with shared backing also preserves backing.
        let backing_dup = heap.dup(&base).expect("dup");
        let shared_slice = heap.allocate(Data::ListSlice {
            backing: backing_dup,
            offset: 0,
            len: 2,
        });
        let single = int_list(&mut heap, &[9]);
        let res = heap.list_concat_owned(shared_slice, single).expect("concat slice");
        assert_eq!(collect_ints(&heap, &base), vec![1, 2, 3, 4]);
        assert_eq!(collect_ints(&heap, &res), vec![1, 2, 9]);

        // Unique zero-offset slice unwraps and reuses backing in place.
        let base_id = base.object_id();
        let obj1 = heap.allocate(Data::String("a".into()));
        let obj2 = heap.allocate(Data::String("b".into()));
        let unique_backing = heap.construct("$list", vec![obj1, obj2]).expect("objs");
        let backing_id = unique_backing.object_id();
        let unique_prefix = heap.allocate(Data::ListSlice {
            backing: unique_backing,
            offset: 0,
            len: 1,
        });
        let obj3 = heap.allocate(Data::String("c".into()));
        let obj3_list = heap.construct("$list", vec![obj3]).expect("c");
        let reused = heap.list_concat_owned(unique_prefix, obj3_list).expect("reuse prefix");
        assert_eq!(reused.object_id(), backing_id);
        let obj4 = heap.allocate(Data::String("d".into()));
        let obj4_list = heap.construct("$list", vec![obj4]).expect("d");
        let res2 = heap.list_concat_owned(reused, obj4_list).expect("append");
        assert_eq!(base.object_id(), base_id);

        heap.drop_values(vec![base, extended, res, res2]).expect("drop");
        heap.finish().expect("no leaks");
    }

    #[test]
    fn list_concat_owned_respects_byte_limit_without_leaking() {
        let mut heap = Heap::default();
        let base = int_list(&mut heap, &[1, 2, 3]);
        let tail = int_list(&mut heap, &[4, 5, 6]);
        let limit = heap.live_bytes() + VALUE_SLOT_BYTES;
        heap.set_byte_limit(Some(limit));
        let err = heap.list_concat_owned(base, tail).expect_err("limit exceeded");
        assert_eq!(err, Error::LimitExceeded(LimitKind::HeapMemory));
        assert!(heap.is_byte_limit_exceeded());
        heap.finish().expect("operands dropped without leaking");
    }
}
