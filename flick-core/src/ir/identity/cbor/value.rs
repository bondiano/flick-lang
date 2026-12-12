//! Canonical CBOR value AST and byte-ordered map keys.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

use super::encode::encode_canonical;
use super::error::CborError;

/// A canonical CBOR map key ordered by its RFC 8949 §4.2.1 encoded bytes.
///
/// Equality, ordering, and hashing all operate strictly on the canonical byte
/// sequence, which is in bijection with the underlying [`CborValue`].
#[derive(Clone, Debug)]
pub struct CanonicalKey {
    encoded: Vec<u8>,
    value: CborValue,
}

impl CanonicalKey {
    /// Wraps a [`CborValue`] as a canonical map key by computing its deterministic bytes.
    pub fn new(value: CborValue) -> Self {
        let encoded = encode_canonical(&value);
        Self { encoded, value }
    }

    pub(super) fn from_verified(encoded: Vec<u8>, value: CborValue) -> Self {
        Self { encoded, value }
    }

    /// The canonical RFC 8949 §4.2.1 encoded bytes of this key.
    pub fn encoded_bytes(&self) -> &[u8] {
        &self.encoded
    }

    /// Borrows the underlying key value.
    pub fn value(&self) -> &CborValue {
        &self.value
    }

    /// Extracts the underlying key value.
    pub fn into_value(self) -> CborValue {
        self.value
    }
}

impl PartialEq for CanonicalKey {
    fn eq(&self, other: &Self) -> bool {
        self.encoded == other.encoded
    }
}

impl Eq for CanonicalKey {}

impl PartialOrd for CanonicalKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CanonicalKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.encoded.cmp(&other.encoded)
    }
}

impl Hash for CanonicalKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.encoded.hash(state);
    }
}

impl From<CborValue> for CanonicalKey {
    fn from(value: CborValue) -> Self {
        Self::new(value)
    }
}

/// Canonical CBOR value AST for the D04 deterministic semantic-object profile.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CborValue {
    /// CBOR major type 0: unsigned integer `0..=u64::MAX`.
    Unsigned(u64),
    /// CBOR major type 1: negative integer `-1 - n`, covering `-1` down to `-2^64`.
    Negative(u64),
    /// CBOR major type 2: definite-length byte string.
    Bytes(Vec<u8>),
    /// CBOR major type 3: definite-length UTF-8 text string.
    Text(String),
    /// CBOR major type 4: definite-length array.
    Array(Vec<CborValue>),
    /// CBOR major type 5: definite-length map ordered by canonical key bytes.
    Map(BTreeMap<CanonicalKey, CborValue>),
    /// CBOR major type 7 simple values `20` (`false`) and `21` (`true`).
    Bool(bool),
    /// CBOR major type 7 simple value `22` (`null`).
    Null,
}

impl CborValue {
    /// Constructs a canonical unsigned integer value.
    pub const fn from_u64(value: u64) -> Self {
        Self::Unsigned(value)
    }

    /// Constructs a canonical integer value from any signed `i64`, including `i64::MIN`.
    pub const fn from_i64(value: i64) -> Self {
        if value < 0 {
            Self::Negative(value.unsigned_abs() - 1)
        } else {
            Self::Unsigned(value.unsigned_abs())
        }
    }

    /// Constructs a canonical integer value from any signed `i32`.
    pub fn from_i32(value: i32) -> Self {
        Self::from_i64(i64::from(value))
    }

    /// Builds a canonical map from key-value pairs in any insertion order,
    /// rejecting duplicate keys.
    pub fn try_map<I>(entries: I) -> Result<Self, CborError>
    where
        I: IntoIterator<Item = (Self, Self)>,
    {
        let mut map = BTreeMap::new();
        for (key, value) in entries {
            let canonical_key = CanonicalKey::new(key);
            if map.insert(canonical_key, value).is_some() {
                return Err(CborError::DuplicateKey);
            }
        }
        Ok(Self::Map(map))
    }

    /// Returns this value as a `u64` if it is [`CborValue::Unsigned`].
    pub const fn as_u64(&self) -> Option<u64> {
        match *self {
            Self::Unsigned(n) => Some(n),
            _ => None,
        }
    }

    /// Returns this value as an `i64` if it fits in the signed 64-bit integer range.
    pub fn as_i64(&self) -> Option<i64> {
        match *self {
            Self::Unsigned(n) => i64::try_from(n).ok(),
            Self::Negative(n) => {
                let mag = i64::try_from(n).ok()?;
                Some(-1 - mag)
            }
            _ => None,
        }
    }

    /// Returns this value as a byte slice if it is [`CborValue::Bytes`].
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Bytes(bytes) => Some(bytes),
            _ => None,
        }
    }

    /// Returns this value as a string slice if it is [`CborValue::Text`].
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Text(text) => Some(text),
            _ => None,
        }
    }

    /// Returns this value as a slice of elements if it is [`CborValue::Array`].
    pub fn as_array(&self) -> Option<&[Self]> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    /// Returns this value as a canonical map if it is [`CborValue::Map`].
    pub fn as_map(&self) -> Option<&BTreeMap<CanonicalKey, Self>> {
        match self {
            Self::Map(entries) => Some(entries),
            _ => None,
        }
    }

    /// Returns this value as a `bool` if it is [`CborValue::Bool`].
    pub const fn as_bool(&self) -> Option<bool> {
        match *self {
            Self::Bool(b) => Some(b),
            _ => None,
        }
    }

    /// Returns `true` if this value is [`CborValue::Null`].
    pub const fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }
}

impl From<u8> for CborValue {
    fn from(value: u8) -> Self {
        Self::Unsigned(u64::from(value))
    }
}

impl From<u16> for CborValue {
    fn from(value: u16) -> Self {
        Self::Unsigned(u64::from(value))
    }
}

impl From<u32> for CborValue {
    fn from(value: u32) -> Self {
        Self::Unsigned(u64::from(value))
    }
}

impl From<u64> for CborValue {
    fn from(value: u64) -> Self {
        Self::Unsigned(value)
    }
}

impl From<i8> for CborValue {
    fn from(value: i8) -> Self {
        Self::from_i64(i64::from(value))
    }
}

impl From<i16> for CborValue {
    fn from(value: i16) -> Self {
        Self::from_i64(i64::from(value))
    }
}

impl From<i32> for CborValue {
    fn from(value: i32) -> Self {
        Self::from_i64(i64::from(value))
    }
}

impl From<i64> for CborValue {
    fn from(value: i64) -> Self {
        Self::from_i64(value)
    }
}

impl From<bool> for CborValue {
    fn from(value: bool) -> Self {
        Self::Bool(value)
    }
}

impl From<&str> for CborValue {
    fn from(value: &str) -> Self {
        Self::Text(value.to_owned())
    }
}

impl From<String> for CborValue {
    fn from(value: String) -> Self {
        Self::Text(value)
    }
}
