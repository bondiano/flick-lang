//! Owned embedder values, type normalization, and heap-to-embedder extraction.

use std::collections::BTreeMap;

use flick_core::iface::{Interface, Namespace};
use flick_core::types::{Form, Row, Type};

use super::{EmbedError, HostLease};
use crate::reference::{Data, Error, Heap, Value};

pub(crate) const MAX_VALUE_DEPTH: usize = 256;
const MAX_ALIAS_DEPTH: usize = 16;

/// Owned value exchanged across the Rust/C embedding boundary.
#[derive(Debug, Clone, PartialEq)]
pub enum EmbedValue {
    Unit,
    Bool(bool),
    Int(i32),
    Int64(i64),
    Float(f64),
    String(String),
    Bytes(Vec<u8>),
    List(Vec<EmbedValue>),
    Tuple(Vec<EmbedValue>),
    Record(BTreeMap<String, EmbedValue>),
    Variant {
        tag: String,
        fields: Vec<EmbedValue>,
    },
    /// The lease of a pool slot, only as an argument of a host function.
    Lease(HostLease),
}

impl EmbedValue {
    /// Builds a record value from `(field_name, value)` pairs.
    #[must_use]
    pub fn record<K, I>(fields: I) -> Self
    where
        K: Into<String>,
        I: IntoIterator<Item = (K, Self)>,
    {
        Self::Record(fields.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    /// Builds an ADT variant value from a constructor name or full tag and fields.
    #[must_use]
    pub fn variant(tag: impl Into<String>, fields: Vec<Self>) -> Self {
        Self::Variant {
            tag: tag.into(),
            fields,
        }
    }

    /// Returns a human-readable type name for error diagnostics.
    #[must_use]
    pub const fn type_name(&self) -> &'static str {
        match self {
            Self::Unit => "Unit",
            Self::Bool(_) => "Bool",
            Self::Int(_) => "Int",
            Self::Int64(_) => "Int64",
            Self::Float(_) => "Float",
            Self::String(_) => "String",
            Self::Bytes(_) => "Bytes",
            Self::List(_) => "List",
            Self::Tuple(_) => "Tuple",
            Self::Record(_) => "Record",
            Self::Variant { .. } => "Variant",
            Self::Lease(_) => "Lease",
        }
    }

    /// Returns the boolean payload if this value is [`Self::Bool`].
    #[must_use]
    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(v) => Some(*v),
            _ => None,
        }
    }

    /// Returns the 32-bit integer payload if this value is [`Self::Int`].
    #[must_use]
    pub const fn as_int(&self) -> Option<i32> {
        match self {
            Self::Int(v) => Some(*v),
            _ => None,
        }
    }

    /// Returns the 64-bit integer payload if this value is [`Self::Int64`].
    #[must_use]
    pub const fn as_int64(&self) -> Option<i64> {
        match self {
            Self::Int64(v) => Some(*v),
            _ => None,
        }
    }

    /// Returns the `f64` payload if this value is [`Self::Float`].
    #[must_use]
    pub const fn as_float(&self) -> Option<f64> {
        match self {
            Self::Float(v) => Some(*v),
            _ => None,
        }
    }

    /// Returns the string slice if this value is [`Self::String`].
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Returns the byte slice if this value is [`Self::Bytes`].
    #[must_use]
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Bytes(b) => Some(b.as_slice()),
            _ => None,
        }
    }

    /// Returns the list slice if this value is [`Self::List`].
    #[must_use]
    pub fn as_list(&self) -> Option<&[Self]> {
        match self {
            Self::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    /// Returns the tuple slice if this value is [`Self::Tuple`].
    #[must_use]
    pub fn as_tuple(&self) -> Option<&[Self]> {
        match self {
            Self::Tuple(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    /// Returns the record fields map if this value is [`Self::Record`].
    #[must_use]
    pub const fn as_record(&self) -> Option<&BTreeMap<String, Self>> {
        match self {
            Self::Record(fields) => Some(fields),
            _ => None,
        }
    }

    /// Returns `(tag, fields)` if this value is [`Self::Variant`].
    #[must_use]
    pub fn as_variant(&self) -> Option<(&str, &[Self])> {
        match self {
            Self::Variant { tag, fields } => Some((tag.as_str(), fields.as_slice())),
            _ => None,
        }
    }

    /// Returns the lease if this value is [`Self::Lease`].
    #[must_use]
    pub const fn as_lease(&self) -> Option<&HostLease> {
        match self {
            Self::Lease(lease) => Some(lease),
            _ => None,
        }
    }
}

pub(crate) fn map_heap_err(err: Error) -> EmbedError {
    match err {
        Error::LimitExceeded(kind) => EmbedError::LimitExceeded(kind),
        Error::CapabilityDenied {
            capability,
            binding,
        } => EmbedError::CapabilityDenied {
            capability,
            binding,
        },
        Error::UnboundHostFunction { from, name } => EmbedError::UnboundHostFunction { from, name },
        other => EmbedError::Vm(other.to_string()),
    }
}

/// Strips outer `Forall`/`Captured`/`Bounded` wrappers without expanding aliases.
pub(crate) fn strip_wrappers(mut ty: &Type) -> &Type {
    loop {
        match ty {
            Type::Forall { body, .. }
            | Type::Captured { ty: body, .. }
            | Type::Bounded { ty: body, .. } => ty = body,
            _ => return ty,
        }
    }
}

/// Strips outer `Forall`/`Captured`/`Bounded` wrappers and expands transparent
/// type aliases declared in `interfaces`.
pub(crate) fn normalize_type(ty: &Type, interfaces: &BTreeMap<String, Interface>) -> Type {
    normalize_type_depth(ty, interfaces, 0)
}

fn normalize_type_depth(ty: &Type, interfaces: &BTreeMap<String, Interface>, depth: usize) -> Type {
    let stripped = strip_wrappers(ty);
    if depth >= MAX_ALIAS_DEPTH {
        return stripped.clone();
    }
    let (con_head, args) = stripped.spine();
    if let Type::Con { module, name } = con_head
        && let Some(iface) = interfaces.get(module.as_str())
        && let Some(export) = iface.find(Namespace::Type, name)
        && let Some(def) = &export.definition
        && let Form::Alias {
            params,
            body,
            opaque: false,
        } = &def.form
        && params.len() <= args.len()
    {
        let mut subst = BTreeMap::new();
        for (param, arg) in params.iter().zip(args.iter()) {
            subst.insert(param.clone(), (*arg).clone());
        }
        let mut applied = subst_type(body, &subst);
        for extra in &args[params.len()..] {
            applied = Type::app(applied, (*extra).clone());
        }
        return normalize_type_depth(&applied, interfaces, depth + 1);
    }
    stripped.clone()
}

pub(crate) fn subst_type(ty: &Type, subst: &BTreeMap<String, Type>) -> Type {
    match ty {
        Type::Var(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::App { head, arg } => Type::app(subst_type(head, subst), subst_type(arg, subst)),
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } => Type::Fun {
            param_name: param_name.clone(),
            param: Box::new(subst_type(param, subst)),
            effects: effects.clone(),
            stage: *stage,
            result: Box::new(subst_type(result, subst)),
        },
        Type::Tuple(items) => Type::Tuple(items.iter().map(|t| subst_type(t, subst)).collect()),
        Type::Record(row) => Type::Record(subst_row(row, subst)),
        Type::Row(row) => Type::Row(subst_row(row, subst)),
        Type::Captured {
            ty: inner,
            captures,
            value,
            elided,
        } => Type::Captured {
            ty: Box::new(subst_type(inner, subst)),
            captures: Box::new(subst_type(captures, subst)),
            value: *value,
            elided: *elided,
        },
        Type::Bounded {
            ty: inner,
            captures,
        } => Type::Bounded {
            ty: Box::new(subst_type(inner, subst)),
            captures: Box::new(subst_type(captures, subst)),
        },
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            let mut inner = subst.clone();
            for v in vars {
                inner.remove(&v.name);
            }
            Type::Forall {
                vars: vars.clone(),
                constraints: constraints.iter().map(|c| subst_type(c, &inner)).collect(),
                body: Box::new(subst_type(body, &inner)),
            }
        }
        _ => ty.clone(),
    }
}

fn subst_row(row: &Row, subst: &BTreeMap<String, Type>) -> Row {
    Row {
        entries: row
            .entries
            .iter()
            .map(|(k, v)| (k.clone(), subst_type(v, subst)))
            .collect(),
        tail: row.tail.as_deref().map(|t| Box::new(subst_type(t, subst))),
        optional: row.optional.clone(),
        written: row.written.clone(),
    }
}

/// Converts a live [`Value`] from `heap` into an owned [`EmbedValue`].
pub(crate) fn from_heap_value(heap: &Heap, value: &Value) -> Result<EmbedValue, EmbedError> {
    from_heap_inner(heap, value, 0)
}

fn from_heap_inner(heap: &Heap, value: &Value, depth: usize) -> Result<EmbedValue, EmbedError> {
    if depth >= MAX_VALUE_DEPTH {
        return Err(EmbedError::Vm(format!(
            "heap value nesting depth exceeds {MAX_VALUE_DEPTH}"
        )));
    }
    match value {
        Value::Unit => Ok(EmbedValue::Unit),
        Value::Bool(b) => Ok(EmbedValue::Bool(*b)),
        Value::Int(n) => Ok(EmbedValue::Int(*n)),
        Value::Int8(n) => Ok(EmbedValue::Int(i32::from(*n))),
        Value::Int16(n) => Ok(EmbedValue::Int(i32::from(*n))),
        Value::Int64(n) => Ok(EmbedValue::Int64(*n)),
        Value::UInt8(n) => Ok(EmbedValue::Int(i32::from(*n))),
        Value::UInt16(n) => Ok(EmbedValue::Int(i32::from(*n))),
        Value::UInt32(n) => Ok(EmbedValue::Int64(i64::from(*n))),
        Value::UInt64(n) => i64::try_from(*n)
            .map(EmbedValue::Int64)
            .map_err(|_| EmbedError::Vm(format!("UInt64 value {n} exceeds Int64 range"))),
        Value::Float(f) => Ok(EmbedValue::Float(*f)),
        Value::Float32(f) => Ok(EmbedValue::Float(f64::from(*f))),
        Value::Aggregate {
            tag,
            ordinary_fields,
            fields,
        } => extract_tagged_embed(
            heap,
            tag,
            &fields[..(*ordinary_fields).min(fields.len())],
            depth,
        ),
        Value::Object(tok) => match &heap.object(tok.id()).map_err(map_heap_err)?.data {
            Data::String(s) => Ok(EmbedValue::String(s.clone())),
            Data::Utf16(units) => Ok(EmbedValue::String(String::from_utf16_lossy(units))),
            Data::Bytes(bytes) => Ok(EmbedValue::Bytes(bytes.to_vec())),
            Data::BoxedAggregate { value, .. } => from_heap_inner(heap, value, depth),
            Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } => extract_tagged_embed(
                heap,
                tag,
                &fields[..(*ordinary_fields).min(fields.len())],
                depth,
            ),
            Data::ListSlice {
                backing,
                offset,
                len,
            } => {
                let Value::Object(btok) = backing else {
                    return Err(EmbedError::Vm("invalid ListSlice backing".to_owned()));
                };
                let Data::Tagged { fields, .. } =
                    &heap.object(btok.id()).map_err(map_heap_err)?.data
                else {
                    return Err(EmbedError::Vm("invalid ListSlice backing data".to_owned()));
                };
                let mut out = Vec::with_capacity(*len);
                for item in &fields[*offset..*offset + *len] {
                    out.push(from_heap_inner(heap, item, depth + 1)?);
                }
                Ok(EmbedValue::List(out))
            }
            Data::Record(fields) => {
                let mut out = BTreeMap::new();
                for (label, val) in fields {
                    out.insert(label.clone(), from_heap_inner(heap, val, depth + 1)?);
                }
                Ok(EmbedValue::Record(out))
            }
            other => Err(EmbedError::TypeMismatch {
                context: "VM value conversion".to_owned(),
                expected: "plain data value".to_owned(),
                actual: format!("{other:?}"),
            }),
        },
        other => Err(EmbedError::TypeMismatch {
            context: "VM value conversion".to_owned(),
            expected: "plain data value".to_owned(),
            actual: format!("{other:?}"),
        }),
    }
}

fn extract_tagged_embed(
    heap: &Heap,
    tag: &str,
    fields: &[Value],
    depth: usize,
) -> Result<EmbedValue, EmbedError> {
    let mut out = Vec::with_capacity(fields.len());
    for field in fields {
        out.push(from_heap_inner(heap, field, depth + 1)?);
    }
    if tag == "$list" {
        Ok(EmbedValue::List(out))
    } else if tag == "$tuple" {
        Ok(EmbedValue::Tuple(out))
    } else {
        Ok(EmbedValue::Variant {
            tag: tag.to_owned(),
            fields: out,
        })
    }
}
