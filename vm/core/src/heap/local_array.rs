//! Execution-owned, fixed-length arrays. The root owns the backing and each
//! element; every handle (including one in an element) is non-owning.

use std::mem;

use super::{
    CellHandle, Data, Error, Heap, LimitKind, OBJECT_HEADER_BYTES, ObjectId, Value,
    charge_fuel_u64, value_inline_bytes,
};
use flick_core::ir::memory::LocalArrayIntrinsic as Array;

impl Heap {
    /// Move owned contents out before releasing execution roots. The return
    /// value flags a Ref holding a counted object for the teardown metrics.
    pub fn detach_mutable_root(
        &mut self,
        id: ObjectId,
        detached: &mut Vec<Value>,
    ) -> Result<bool, Error> {
        match &mut self.object_mut(id)?.data {
            Data::Cell { contents, .. } => {
                let counted = matches!(contents, Some(Value::Object(_)));
                detached.extend(contents.take());
                Ok(counted)
            }
            Data::LocalArray { fields, .. } => {
                detached.extend(
                    fields
                        .drain(..)
                        .filter(|v| matches!(v, Value::Object(_) | Value::Aggregate { .. })),
                );
                Ok(false)
            }
            Data::Arena {
                contents, block, ..
            } => {
                let block = block.take();
                detached.append(contents);
                self.close_block(id, block);
                Ok(false)
            }
            _ => Err(Error::ExpectedCell),
        }
    }

    /// Uses the same staged operands and return convention on both VM tiers.
    /// A successful store exchanges the owned operand with the old element:
    /// ordinary operand cleanup then releases the old token exactly once.
    pub fn local_array(
        &mut self,
        execution: usize,
        roots: &mut Vec<Value>,
        op: Array,
        args: &mut [Value],
        fuel: &mut u64,
    ) -> Result<Value, Error> {
        if args.len() != op.arity() {
            return Err(Error::ArgumentCount {
                expected: op.arity(),
                actual: args.len(),
            });
        }
        self.admit_values(args.iter())?;
        match (op, args) {
            (Array::Make, [Value::Int(n), item]) => {
                let len = checked_index(*n)?;
                charge_fuel_u64(fuel, len)?;
                self.reserve_growth_bytes(
                    OBJECT_HEADER_BYTES
                        .saturating_add(len.saturating_mul(value_inline_bytes(item))),
                )?;
                let fields = self.dup_elements(len, |heap, _| heap.dup(item))?;
                self.root_array(execution, roots, fields)
            }
            (Array::FromList, [list]) => {
                let (id, offset, len) = self.list_view(list)?;
                charge_fuel_u64(fuel, len)?;
                if self.byte_limit().is_some() {
                    let Data::Tagged { fields, .. } = &self.object(id)?.data else {
                        return Err(Error::PatternKind("list"));
                    };
                    let bytes = fields[offset..offset + len]
                        .iter()
                        .map(value_inline_bytes)
                        .fold(OBJECT_HEADER_BYTES, usize::saturating_add);
                    self.reserve_growth_bytes(bytes)?;
                }
                let fields = self.dup_elements(len, |heap, i| {
                    let Data::Tagged { fields, .. } = &heap.object(id)?.data else {
                        return Err(Error::PatternKind("list"));
                    };
                    let item = fields[offset + i].representation();
                    heap.dup(&item)
                })?;
                self.root_array(execution, roots, fields)
            }
            (Array::Length, [Value::Cell(cell)]) => {
                let len = self.array_fields(execution, cell)?.len();
                Ok(Value::Int(
                    i32::try_from(len).map_err(|_| Error::ConstructorFieldOverflow)?,
                ))
            }
            (Array::Load, [Value::Cell(cell), Value::Int(index)]) => {
                let fields = self.array_fields(execution, cell)?;
                let item = fields
                    .get(checked_index(*index)?)
                    .ok_or_else(invalid_index)?
                    .representation();
                self.dup(&item)
            }
            (Array::Store, [Value::Cell(cell), Value::Int(index), item]) => {
                let fields = self.array_fields(execution, cell)?;
                let i = checked_index(*index)?;
                let old = fields.get(i).ok_or_else(invalid_index)?;
                let old_bytes = value_inline_bytes(old);
                let new_bytes = value_inline_bytes(item);
                self.reserve_growth_bytes(new_bytes.saturating_sub(old_bytes))?;
                self.exchange_array_slot(cell.id, i, item, old_bytes, new_bytes)?;
                Ok(Value::Unit)
            }
            (Array::ToList, [Value::Cell(cell)]) => {
                let len = self.array_fields(execution, cell)?.len();
                charge_fuel_u64(fuel, len)?;
                self.reserve_growth_bytes(
                    self.object(cell.id)?.bytes.saturating_add("$list".len()),
                )?;
                let fields = self.dup_elements(len, |heap, i| {
                    let item = heap.array_fields(execution, cell)?[i].representation();
                    heap.dup(&item)
                })?;
                self.construct("$list", fields)
            }
            (Array::Make, _) | (Array::Load | Array::Store, [Value::Cell(_), ..]) => {
                Err(Error::ExpectedInt)
            }
            _ => Err(Error::ExpectedCell),
        }
    }

    fn dup_elements(
        &mut self,
        len: usize,
        mut retain: impl FnMut(&mut Self, usize) -> Result<Value, Error>,
    ) -> Result<Vec<Value>, Error> {
        let mut out = Vec::new();
        out.try_reserve_exact(len)
            .map_err(|_| Error::LimitExceeded(LimitKind::HeapMemory))?;
        for i in 0..len {
            match retain(self, i) {
                Ok(v) => out.push(v),
                Err(err) => {
                    self.drop_values(out)?;
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    fn root_array(
        &mut self,
        execution: usize,
        roots: &mut Vec<Value>,
        fields: Vec<Value>,
    ) -> Result<Value, Error> {
        let root = self.try_allocate(Data::LocalArray { execution, fields })?;
        let id = root.object_id().expect("local array root");
        roots.push(root);
        Ok(Value::Cell(CellHandle::from_raw(id, execution)))
    }

    fn array_fields(&self, execution: usize, cell: &CellHandle) -> Result<&[Value], Error> {
        if cell.execution != execution {
            return Err(Error::ForeignCell);
        }
        let Data::LocalArray {
            execution: owner,
            fields,
        } = &self.object(cell.id)?.data
        else {
            return Err(Error::ExpectedCell);
        };
        if *owner != execution {
            return Err(Error::ForeignCell);
        }
        Ok(fields)
    }

    // Only the replaced element can change the inline size. A full
    // refresh_object_bytes here would scan the entire array at every store.
    fn exchange_array_slot(
        &mut self,
        id: ObjectId,
        i: usize,
        value: &mut Value,
        old_bytes: usize,
        new_bytes: usize,
    ) -> Result<(), Error> {
        let obj = self.object_mut(id)?;
        let Data::LocalArray { fields, .. } = &mut obj.data else {
            return Err(Error::ExpectedCell);
        };
        mem::swap(&mut fields[i], value);
        obj.bytes = obj.bytes - old_bytes + new_bytes;
        self.live_bytes = self.live_bytes - old_bytes + new_bytes;
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
        self.enforce_utf16_cache_limit();
        Ok(())
    }
}

fn checked_index(i: i32) -> Result<usize, Error> {
    usize::try_from(i).map_err(|_| invalid_index())
}

// The surface API raises IndexError before the primitive. Treat malformed
// memory IR as a VM fault, never as an unchecked Rust index.
fn invalid_index() -> Error {
    Error::RangeError("local array index outside its bounds".into())
}

#[cfg(test)]
mod tests;
