//! Metered immutable record updates with in-place unique-owner reuse.
use std::mem;

use flick_core::ir::memory::Local;

use super::{Data, Error, Heap, Value, charge_fuel_u64 as charge};

enum UpdateSource {
    Existing(usize),
    Replacement(usize),
}

pub fn update(
    heap: &mut Heap,
    operands: &mut Vec<Value>,
    fields: &[(String, Local)],
    fuel: &mut u64,
) -> Result<Value, Error> {
    update_inner(heap, operands, fields, |(name, _)| name.as_str(), fuel)
}

pub fn update_labels(
    heap: &mut Heap,
    operands: &mut Vec<Value>,
    labels: &[String],
    fuel: &mut u64,
) -> Result<Value, Error> {
    update_inner(heap, operands, labels, String::as_str, fuel)
}

fn update_inner<T>(
    heap: &mut Heap,
    operands: &mut Vec<Value>,
    fields: &[T],
    label_of: impl Fn(&T) -> &str,
    fuel: &mut u64,
) -> Result<Value, Error> {
    let Value::Object(token) = &operands[0] else {
        return Err(Error::ExpectedRecord);
    };
    let object = token.id;
    let Data::Record(base) = &heap.object(object)?.data else {
        return Err(Error::ExpectedRecord);
    };
    for field in fields {
        let name = label_of(field);
        let mut found = false;
        for (label, _) in base {
            charge(
                fuel,
                name.len().saturating_add(label.len()).saturating_add(1),
            )?;
            if name == label {
                found = true;
                break;
            }
        }
        if !found {
            return Err(Error::MissingNamedField(name.to_owned()));
        }
    }
    let mut sources = Vec::new();
    for (index, (label, _)) in base.iter().enumerate() {
        let mut source = UpdateSource::Existing(index);
        for (replacement, field) in fields.iter().enumerate().rev() {
            let name = label_of(field);
            charge(
                fuel,
                name.len().saturating_add(label.len()).saturating_add(1),
            )?;
            if name == label {
                source = UpdateSource::Replacement(replacement + 1);
                break;
            }
        }
        charge(fuel, label.len().saturating_add(1))?;
        sources.push(source);
    }
    if heap.reuse_enabled && heap.object(object)?.references == 1 {
        // Charge commit work before any mutation so fuel exhaustion leaves
        // the base record intact and all operands cleanly droppable.
        charge(fuel, sources.len().saturating_add(1))?;
        let base_value = mem::replace(&mut operands[0], Value::Unit);
        let mut overwritten = Vec::new();
        {
            let Data::Record(base_fields) = &mut heap.object_mut(object)?.data else {
                unreachable!("validated record object")
            };
            for (index, source) in sources.iter().enumerate() {
                if let UpdateSource::Replacement(rep_index) = source {
                    let replacement = mem::replace(&mut operands[*rep_index], Value::Unit);
                    let old = mem::replace(base_fields.value_mut(index), replacement);
                    overwritten.push(old);
                }
            }
        }
        operands.extend(overwritten);
        heap.refresh_object_bytes(object)?;
        heap.stats.reuses += 1;
        return Ok(base_value);
    }
    let checkpoint = operands.len();
    for source in &sources {
        charge(fuel, 1)?;
        let value = match source {
            UpdateSource::Existing(index) => {
                let Data::Record(base_fields) = &heap.object(object)?.data else {
                    return Err(Error::ExpectedRecord);
                };
                base_fields
                    .get(*index)
                    .map(|(_, value)| value)
                    .ok_or(Error::MissingField {
                        object,
                        field: *index,
                    })?
            }
            UpdateSource::Replacement(index) => &operands[*index],
        }
        .representation();
        operands.push(heap.dup(&value)?);
    }
    charge(fuel, 1)?;
    let values = operands.split_off(checkpoint);
    heap.stats.reuse_fallbacks += 1;
    let Data::Record(base) = &heap.object(object)?.data else {
        unreachable!("validated record object")
    };
    let fields = base.with_values(values);
    heap.try_allocate(Data::Record(fields))
}
