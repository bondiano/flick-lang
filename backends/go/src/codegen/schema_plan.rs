//! Static representation of closed JSON `Schema` plans (`SchemaPlan`) and
//! their requested Go codegen helpers (`SchemaJsonOps`).

use serde::{Deserialize, Serialize};

use super::adt::AdtShape;
use super::arith::Native;
use super::go_type::{GoType, OptRepr};
use super::record::RecordShape;
use super::tuple::TupleShape;

/// On-demand compiled JSON codec helpers requested for a [`SchemaPlan`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct SchemaJsonOps(u8);

impl SchemaJsonOps {
    pub(super) const ENCODE: Self = Self(1 << 0);
    pub(super) const WRITE_ANY: Self = Self(1 << 1);
    pub(super) const PARSE_DECODE: Self = Self(1 << 2);
    pub(super) const DECODE_VAL: Self = Self(1 << 3);

    pub(super) const fn has(self, flag: Self) -> bool {
        (self.0 & flag.0) != 0
    }

    pub(super) fn merge(&mut self, other: Self) -> bool {
        let before = self.0;
        self.0 |= other.0;
        self.0 != before
    }
}

/// One variant of a compiled closed by-value ADT JSON schema plan.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) struct AdtPlanVariant {
    pub(super) name: String,
    pub(super) fields: Vec<SchemaPlan>,
}

/// Static structure of a closed JSON `Schema` paired with its Go representation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub(super) enum SchemaPlan {
    Number,
    Float32,
    Int,
    Int8,
    Int16,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    String,
    Bool,
    BigInt,
    Decimal,
    Unit,
    Option {
        inner: Box<SchemaPlan>,
        repr: Option<OptRepr>,
    },
    List(Box<SchemaPlan>),
    Tuple {
        shape: Option<TupleShape>,
        items: Vec<SchemaPlan>,
    },
    Result {
        shape: Option<AdtShape>,
        err: Box<SchemaPlan>,
        ok: Box<SchemaPlan>,
    },
    Record {
        shape: RecordShape,
        fields: Vec<(String, SchemaPlan)>,
    },
    Adt {
        shape: AdtShape,
        variants: Vec<AdtPlanVariant>,
    },
}

impl SchemaPlan {
    /// Exact typed Go representation (`None` means erased `flickrt.Value`).
    pub(super) fn go_type(&self) -> Option<GoType> {
        match self {
            Self::Number => Some(GoType::Scalar(Native::Float)),
            Self::Float32 => Some(GoType::Scalar(Native::Float32)),
            Self::Int => Some(GoType::Scalar(Native::Int)),
            Self::Int8 => Some(GoType::Scalar(Native::Int8)),
            Self::Int16 => Some(GoType::Scalar(Native::Int16)),
            Self::Int64 => Some(GoType::Scalar(Native::Int64)),
            Self::UInt8 => Some(GoType::Scalar(Native::UInt8)),
            Self::UInt16 => Some(GoType::Scalar(Native::UInt16)),
            Self::UInt32 => Some(GoType::Scalar(Native::UInt32)),
            Self::UInt64 => Some(GoType::Scalar(Native::UInt64)),
            Self::String => Some(GoType::Scalar(Native::String)),
            Self::Bool => Some(GoType::Scalar(Native::Bool)),
            Self::BigInt => Some(GoType::Scalar(Native::BigInt)),
            Self::Decimal | Self::Unit => None,
            Self::Option { repr, .. } => repr.clone().map(GoType::Opt),
            Self::List(inner) => inner.go_type().map(|gt| GoType::List(Box::new(gt))),
            Self::Tuple { shape, .. } => shape.clone().map(GoType::Tuple),
            Self::Result { shape, .. } => shape.clone().map(GoType::Adt),
            Self::Record { shape, .. } => Some(GoType::Record(shape.clone())),
            Self::Adt { shape, .. } => Some(GoType::Adt(shape.clone())),
        }
    }

    pub(super) fn go_type_str(&self) -> String {
        match self.go_type() {
            Some(gt) => gt.go_type(),
            None => "flickrt.Value".to_owned(),
        }
    }

    /// Whether compiling specialized JSON helpers for this plan pays off
    /// (structured closed types: records, ADTs, lists, tuples, results, options).
    pub(super) fn is_structured(&self) -> bool {
        matches!(
            self,
            Self::Record { .. }
                | Self::Adt { .. }
                | Self::List(_)
                | Self::Tuple { .. }
                | Self::Result { .. }
                | Self::Option { .. }
        )
    }

    /// Whether a value of this plan's Go type is directly usable inside an
    /// erased `flickrt.Value` without an explicit boxing wrapper (allowing
    /// `WriteJSONAny_*` type assertion `v.(T)`).
    pub(super) fn is_direct_value(&self) -> bool {
        matches!(self.go_type(), Some(GoType::Record(_) | GoType::Scalar(_)))
    }

    /// Visits every `GoType` referenced by this plan so `TypeShapes` closes them.
    pub(super) fn visit_go_types(&self, f: &mut impl FnMut(&GoType)) {
        if let Some(gt) = self.go_type() {
            f(&gt);
        }
        match self {
            Self::Option { inner, .. } | Self::List(inner) => inner.visit_go_types(f),
            Self::Tuple { items, .. } => {
                for item in items {
                    item.visit_go_types(f);
                }
            }
            Self::Result { err, ok, .. } => {
                err.visit_go_types(f);
                ok.visit_go_types(f);
            }
            Self::Record { fields, .. } => {
                for (_, field) in fields {
                    field.visit_go_types(f);
                }
            }
            Self::Adt { variants, .. } => {
                for v in variants {
                    for field in &v.fields {
                        field.visit_go_types(f);
                    }
                }
            }
            _ => {}
        }
    }

    /// Deterministic FNV-1a 64-bit hash used to name emitted Go helpers.
    pub(super) fn plan_hash(&self) -> u64 {
        const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
        const PRIME: u64 = 0x0100_0000_01b3;
        let mut h = OFFSET;
        self.feed_hash(&mut |bytes| {
            for &b in bytes {
                h ^= u64::from(b);
                h = h.wrapping_mul(PRIME);
            }
        });
        h
    }

    fn feed_hash(&self, feed: &mut impl FnMut(&[u8])) {
        match self {
            Self::Number => feed(&[1]),
            Self::Float32 => feed(&[2]),
            Self::Int => feed(&[3]),
            Self::Int8 => feed(&[4]),
            Self::Int16 => feed(&[5]),
            Self::Int64 => feed(&[6]),
            Self::UInt8 => feed(&[7]),
            Self::UInt16 => feed(&[8]),
            Self::UInt32 => feed(&[9]),
            Self::UInt64 => feed(&[10]),
            Self::String => feed(&[11]),
            Self::Bool => feed(&[12]),
            Self::BigInt => feed(&[13]),
            Self::Decimal => feed(&[14]),
            Self::Unit => feed(&[15]),
            Self::Option { inner, repr } => {
                feed(&[16]);
                if let Some(r) = repr {
                    feed(&[1]);
                    feed_str(feed, &r.go_type());
                } else {
                    feed(&[0]);
                }
                inner.feed_hash(feed);
            }
            Self::List(inner) => {
                feed(&[17]);
                inner.feed_hash(feed);
            }
            Self::Tuple { shape, items } => {
                feed(&[18]);
                if let Some(s) = shape {
                    feed(&[1]);
                    feed(&s.shape_hash().to_le_bytes());
                } else {
                    feed(&[0]);
                }
                feed(&(items.len() as u64).to_le_bytes());
                for item in items {
                    item.feed_hash(feed);
                }
            }
            Self::Result { shape, err, ok } => {
                feed(&[19]);
                if let Some(s) = shape {
                    feed(&[1]);
                    feed(&s.shape_hash().to_le_bytes());
                } else {
                    feed(&[0]);
                }
                err.feed_hash(feed);
                ok.feed_hash(feed);
            }
            Self::Record { shape, fields } => {
                feed(&[20]);
                feed(&shape.shape_hash().to_le_bytes());
                feed(&(fields.len() as u64).to_le_bytes());
                for (label, plan) in fields {
                    feed_str(feed, label);
                    plan.feed_hash(feed);
                }
            }
            Self::Adt { shape, variants } => {
                feed(&[21]);
                feed(&shape.shape_hash().to_le_bytes());
                feed(&(variants.len() as u64).to_le_bytes());
                for v in variants {
                    feed_str(feed, &v.name);
                    feed(&(v.fields.len() as u64).to_le_bytes());
                    for f in &v.fields {
                        f.feed_hash(feed);
                    }
                }
            }
        }
    }

    pub(super) fn encode_fn(&self) -> String {
        format!("EncodeJSON_{:016x}", self.plan_hash())
    }

    pub(super) fn write_fn(&self) -> String {
        format!("WriteJSON_{:016x}", self.plan_hash())
    }

    pub(super) fn write_any_fn(&self) -> String {
        format!("WriteJSONAny_{:016x}", self.plan_hash())
    }

    pub(super) fn parse_decode_fn(&self) -> String {
        format!("ParseDecodeJSON_{:016x}", self.plan_hash())
    }

    pub(super) fn parse_helper_fn(&self) -> String {
        format!("parseJSON_{:016x}", self.plan_hash())
    }

    pub(super) fn decode_val_fn(&self) -> String {
        format!("DecodeValueJSON_{:016x}", self.plan_hash())
    }

    /// Rough byte-size estimate for `strings.Builder.Grow` in `EncodeJSON_*`.
    pub(super) fn approx_bytes(&self) -> usize {
        match self {
            Self::Bool | Self::Unit => 5,
            Self::Int | Self::Int8 | Self::Int16 | Self::UInt8 | Self::UInt16 | Self::UInt32 => 6,
            Self::Number | Self::Float32 => 10,
            Self::Int64 | Self::UInt64 | Self::BigInt | Self::Decimal | Self::String => 16,
            Self::Option { inner, .. } => inner.approx_bytes().max(4),
            Self::List(inner) => 2 + inner.approx_bytes().saturating_mul(4),
            Self::Tuple { items, .. } => {
                2 + items.iter().map(|i| i.approx_bytes() + 1).sum::<usize>()
            }
            Self::Result { err, ok, .. } => 8 + err.approx_bytes().max(ok.approx_bytes()),
            Self::Record { fields, .. } => {
                2 + fields
                    .iter()
                    .map(|(k, v)| k.len() + 4 + v.approx_bytes())
                    .sum::<usize>()
            }
            Self::Adt { variants, .. } => {
                12 + variants
                    .iter()
                    .map(|v| {
                        v.name.len() + v.fields.iter().map(|f| 6 + f.approx_bytes()).sum::<usize>()
                    })
                    .max()
                    .unwrap_or(0)
            }
        }
    }
}

fn feed_str(feed: &mut impl FnMut(&[u8]), s: &str) {
    feed(&(s.len() as u64).to_le_bytes());
    feed(s.as_bytes());
}
