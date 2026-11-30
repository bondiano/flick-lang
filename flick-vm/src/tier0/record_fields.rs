//! Record storage with a shared canonical slot table and optional source order.

use std::iter::Zip;
use std::mem::{self, size_of_val};
use std::slice::Iter;
use std::sync::Arc;

use super::Value;

#[derive(Debug)]
pub(crate) struct RecordShape {
    pub(super) id: u64,
    pub(super) labels: Box<[String]>,
    pub(super) bytes: usize,
}

impl RecordShape {
    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        self.bytes
    }

    pub(crate) fn labels(&self) -> &[String] {
        &self.labels
    }
}

#[derive(Debug)]
pub(crate) enum RecordFields {
    Named(Vec<(String, Value)>),
    Shared {
        shape: Arc<RecordShape>,
        values: Vec<Value>,
        // Presentation index -> canonical slot. Empty for canonical storage order.
        order: Box<[usize]>,
    },
}

impl RecordFields {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Named(fields) => fields.len(),
            Self::Shared { values, .. } => values.len(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn get(&self, index: usize) -> Option<(&String, &Value)> {
        match self {
            Self::Named(fields) => fields.get(index).map(|(key, value)| (key, value)),
            Self::Shared {
                shape,
                values,
                order,
            } => {
                let slot = if order.is_empty() {
                    index
                } else {
                    *order.get(index)?
                };
                Some((shape.labels.get(slot)?, &values[slot]))
            }
        }
    }

    pub(crate) fn entry(&self, index: usize) -> (&String, &Value) {
        self.get(index).expect("index belongs to this record")
    }

    pub(super) fn value_mut(&mut self, index: usize) -> &mut Value {
        match self {
            Self::Named(fields) => &mut fields[index].1,
            Self::Shared { values, order, .. } => {
                let slot = if order.is_empty() {
                    index
                } else {
                    order[index]
                };
                &mut values[slot]
            }
        }
    }

    pub(crate) fn iter(&self) -> RecordEntries<'_> {
        match self {
            Self::Named(fields) => RecordEntries::Named(fields.iter()),
            Self::Shared {
                shape,
                values,
                order,
            } if order.is_empty() => RecordEntries::Canonical(shape.labels.iter().zip(values)),
            Self::Shared {
                shape,
                values,
                order,
            } => RecordEntries::Reordered {
                labels: &shape.labels,
                values,
                slots: order.iter(),
            },
        }
    }

    pub(crate) fn shape(&self) -> Option<&Arc<RecordShape>> {
        match self {
            Self::Shared { shape, .. } if cfg!(feature = "record-shapes") => Some(shape),
            _ => None,
        }
    }

    pub(crate) fn canonical_values(&self) -> Option<&[Value]> {
        match self {
            Self::Named(_) => None,
            Self::Shared { values, .. } => Some(values),
        }
    }

    pub(crate) fn canonical_value(&self, slot: usize) -> Option<&Value> {
        match self {
            Self::Named(fields) => fields.get(slot).map(|(_, value)| value),
            Self::Shared { values, .. } => values.get(slot),
        }
    }

    pub(crate) fn lookup_slot(&self, field: &str) -> Option<usize> {
        self.lookup_slot_by(|key| key == field)
    }

    pub(crate) fn lookup_slot_by(&self, mut matches: impl FnMut(&str) -> bool) -> Option<usize> {
        match self {
            Self::Named(fields) => fields.iter().position(|(key, _)| matches(key)),
            Self::Shared { shape, .. } => shape.labels.iter().position(|key| matches(key)),
        }
    }

    pub(super) fn storage(&self) -> (usize, usize) {
        match self {
            Self::Named(fields) => {
                let mut bytes = fields.capacity() * size_of::<(String, Value)>();
                let mut buffers = usize::from(fields.capacity() != 0);
                for (key, _) in fields {
                    bytes += key.capacity();
                    buffers += usize::from(key.capacity() != 0);
                }
                (bytes, buffers)
            }
            Self::Shared { values, order, .. } => (
                values.capacity() * size_of::<Value>() + size_of_val(order.as_ref()),
                usize::from(values.capacity() != 0) + usize::from(!order.is_empty()),
            ),
        }
    }

    pub(super) fn with_values(&self, mut values: Vec<Value>) -> Self {
        match self {
            Self::Named(fields) => Self::Named(
                fields
                    .iter()
                    .map(|(name, _)| name.clone())
                    .zip(values)
                    .collect(),
            ),
            Self::Shared { shape, order, .. } => {
                if !order.is_empty() {
                    let mut canonical: Vec<_> = (0..values.len()).map(|_| Value::Unit).collect();
                    for (&slot, value) in order.iter().zip(values) {
                        canonical[slot] = value;
                    }
                    values = canonical;
                }
                Self::Shared {
                    shape: Arc::clone(shape),
                    order: order.clone(),
                    values,
                }
            }
        }
    }

    pub(super) fn into_values(self) -> Vec<Value> {
        match self {
            Self::Named(fields) => fields.into_iter().map(|(_, value)| value).collect(),
            Self::Shared { values, order, .. } if order.is_empty() => values,
            other @ Self::Shared { .. } => {
                let mut values = Vec::with_capacity(other.len());
                other.drain_values(&mut values);
                values
            }
        }
    }

    pub(super) fn drain_values(self, pending: &mut Vec<Value>) {
        match self {
            Self::Named(fields) => pending.extend(fields.into_iter().map(|(_, value)| value)),
            Self::Shared { values, order, .. } if order.is_empty() => pending.extend(values),
            Self::Shared {
                mut values, order, ..
            } => {
                pending.extend(
                    order
                        .iter()
                        .map(|&slot| mem::replace(&mut values[slot], Value::Unit)),
                );
            }
        }
    }
}

pub(crate) enum RecordEntries<'a> {
    Named(Iter<'a, (String, Value)>),
    Canonical(Zip<Iter<'a, String>, Iter<'a, Value>>),
    Reordered {
        labels: &'a [String],
        values: &'a [Value],
        slots: Iter<'a, usize>,
    },
}

impl<'a> Iterator for RecordEntries<'a> {
    type Item = (&'a String, &'a Value);
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Named(items) => items.next().map(|(k, v)| (k, v)),
            Self::Canonical(items) => items.next(),
            Self::Reordered {
                labels,
                values,
                slots,
            } => slots.next().map(|&i| (&labels[i], &values[i])),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Named(items) => items.size_hint(),
            Self::Canonical(items) => items.size_hint(),
            Self::Reordered { slots, .. } => slots.size_hint(),
        }
    }
}
impl DoubleEndedIterator for RecordEntries<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            Self::Named(items) => items.next_back().map(|(k, v)| (k, v)),
            Self::Canonical(items) => items.next_back(),
            Self::Reordered {
                labels,
                values,
                slots,
            } => slots.next_back().map(|&i| (&labels[i], &values[i])),
        }
    }
}

impl ExactSizeIterator for RecordEntries<'_> {}

impl<'a> IntoIterator for &'a RecordFields {
    type Item = (&'a String, &'a Value);
    type IntoIter = RecordEntries<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
