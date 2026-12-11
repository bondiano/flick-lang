//! Flick-semantic float, `BigInt`, and typed reference helpers on [`CborValue`].

use super::error::CborError;
use super::value::CborValue;
use crate::ir::identity::address::SemanticRef;

/// Canonical IEEE 754 binary64 quiet `NaN` bit pattern (positive, zero payload).
pub const CANONICAL_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Canonical IEEE 754 binary32 quiet `NaN` bit pattern (positive, zero payload).
pub const CANONICAL_F32_NAN_BITS: u32 = 0x7fc0_0000;

/// Literal tag for canonical binary64 (`Float`) values: `[8, bstr(8)]`.
pub const TAG_FLOAT64: u8 = 8;

/// Literal tag for canonical binary32 (`Float32`) values: `[9, bstr(4)]`.
pub const TAG_FLOAT32: u8 = 9;

/// Literal tag for canonical `BigInt` values: `[13, neg, minimal_be_magnitude]`.
pub const TAG_BIGINT: u8 = 13;

/// Sign of a canonical `BigInt` value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Sign {
    NonNegative,
    Negative,
}

/// A validated canonical representation of a Flick arbitrary-precision `BigInt`.
///
/// Zero is always represented with [`Sign::NonNegative`] and an empty magnitude.
/// Non-zero values have no leading zero bytes in `magnitude_be`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CanonicalBigInt {
    sign: Sign,
    magnitude_be: Vec<u8>,
}

impl CanonicalBigInt {
    /// Normalizes a sign and big-endian unsigned magnitude into canonical form.
    pub fn new(sign: Sign, magnitude_be: &[u8]) -> Self {
        let first_nonzero = magnitude_be
            .iter()
            .position(|&b| b != 0)
            .unwrap_or(magnitude_be.len());
        let stripped = &magnitude_be[first_nonzero..];
        let canonical_sign = if stripped.is_empty() {
            Sign::NonNegative
        } else {
            sign
        };
        Self {
            sign: canonical_sign,
            magnitude_be: stripped.to_vec(),
        }
    }

    /// Sign of this `BigInt` (`Sign::NonNegative` for zero).
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Whether this `BigInt` is strictly negative.
    pub fn is_negative(&self) -> bool {
        self.sign == Sign::Negative
    }

    /// Whether this `BigInt` equals zero.
    pub fn is_zero(&self) -> bool {
        self.magnitude_be.is_empty()
    }

    /// Minimal big-endian unsigned magnitude bytes (empty for zero, no leading zero bytes).
    pub fn magnitude_be(&self) -> &[u8] {
        &self.magnitude_be
    }

    /// Encodes this `BigInt` as the canonical D04 CBOR node `[13, neg, minimal_be_magnitude]`.
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Unsigned(u64::from(TAG_BIGINT)),
            CborValue::Bool(self.is_negative()),
            CborValue::Bytes(self.magnitude_be.clone()),
        ])
    }
}

impl CborValue {
    /// Encodes a Flick binary64 (`Float`) as `[8, bstr(8)]`, canonicalizing all
    /// `NaN` bit patterns to [`CANONICAL_F64_NAN_BITS`] while distinguishing `+0.0` and `-0.0`.
    pub fn float64(value: f64) -> Self {
        let bits = if value.is_nan() {
            CANONICAL_F64_NAN_BITS
        } else {
            value.to_bits()
        };
        Self::Array(vec![
            Self::Unsigned(u64::from(TAG_FLOAT64)),
            Self::Bytes(bits.to_be_bytes().to_vec()),
        ])
    }

    /// Decodes and validates a canonical `[8, bstr(8)]` `f64`, rejecting
    /// non-canonical `NaN` bit patterns.
    pub fn decode_float64(&self) -> Result<f64, CborError> {
        let Self::Array(items) = self else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical f64 array [8, bstr(8)]",
            ));
        };
        let [Self::Unsigned(tag), Self::Bytes(raw)] = items.as_slice() else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical f64 array [8, bstr(8)]",
            ));
        };
        if *tag != u64::from(TAG_FLOAT64) {
            return Err(CborError::InvalidSemanticValue("unexpected f64 tag"));
        }
        let bytes: [u8; 8] = raw.as_slice().try_into().map_err(|_| {
            CborError::InvalidSemanticValue("canonical f64 payload must be 8 bytes")
        })?;
        let bits = u64::from_be_bytes(bytes);
        let value = f64::from_bits(bits);
        if value.is_nan() && bits != CANONICAL_F64_NAN_BITS {
            return Err(CborError::InvalidSemanticValue(
                "non-canonical f64 NaN bit pattern",
            ));
        }
        Ok(value)
    }

    /// Encodes a Flick binary32 (`Float32`) as `[9, bstr(4)]`, canonicalizing all
    /// `NaN` bit patterns to [`CANONICAL_F32_NAN_BITS`] while distinguishing `+0.0` and `-0.0`.
    pub fn float32(value: f32) -> Self {
        let bits = if value.is_nan() {
            CANONICAL_F32_NAN_BITS
        } else {
            value.to_bits()
        };
        Self::Array(vec![
            Self::Unsigned(u64::from(TAG_FLOAT32)),
            Self::Bytes(bits.to_be_bytes().to_vec()),
        ])
    }

    /// Decodes and validates a canonical `[9, bstr(4)]` `f32`, rejecting
    /// non-canonical `NaN` bit patterns.
    pub fn decode_float32(&self) -> Result<f32, CborError> {
        let Self::Array(items) = self else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical f32 array [9, bstr(4)]",
            ));
        };
        let [Self::Unsigned(tag), Self::Bytes(raw)] = items.as_slice() else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical f32 array [9, bstr(4)]",
            ));
        };
        if *tag != u64::from(TAG_FLOAT32) {
            return Err(CborError::InvalidSemanticValue("unexpected f32 tag"));
        }
        let bytes: [u8; 4] = raw.as_slice().try_into().map_err(|_| {
            CborError::InvalidSemanticValue("canonical f32 payload must be 4 bytes")
        })?;
        let bits = u32::from_be_bytes(bytes);
        let value = f32::from_bits(bits);
        if value.is_nan() && bits != CANONICAL_F32_NAN_BITS {
            return Err(CborError::InvalidSemanticValue(
                "non-canonical f32 NaN bit pattern",
            ));
        }
        Ok(value)
    }

    /// Encodes a Flick `BigInt` as canonical `[13, neg, minimal_be_magnitude]`.
    pub fn bigint(sign: Sign, magnitude_be: &[u8]) -> Self {
        CanonicalBigInt::new(sign, magnitude_be).to_cbor()
    }

    /// Encodes an `i128` as a canonical Flick `BigInt`.
    pub fn bigint_from_i128(value: i128) -> Self {
        let sign = if value < 0 {
            Sign::Negative
        } else {
            Sign::NonNegative
        };
        Self::bigint(sign, &value.unsigned_abs().to_be_bytes())
    }

    /// Parses a signed base-10 integer string (`[+-]?[0-9]+`) into canonical
    /// `[13, neg, minimal_be_magnitude]`.
    pub fn bigint_from_decimal(text: &str) -> Result<Self, CborError> {
        let (sign, digits) = if let Some(rest) = text.strip_prefix('-') {
            (Sign::Negative, rest)
        } else if let Some(rest) = text.strip_prefix('+') {
            (Sign::NonNegative, rest)
        } else {
            (Sign::NonNegative, text)
        };
        if digits.is_empty() {
            return Err(CborError::InvalidSemanticValue(
                "BigInt decimal text must contain at least one digit",
            ));
        }
        let mut mag_le: Vec<u8> = Vec::new();
        for byte in digits.bytes() {
            if !byte.is_ascii_digit() {
                return Err(CborError::InvalidSemanticValue(
                    "BigInt decimal text must contain ASCII digits only",
                ));
            }
            let mut carry = u16::from(byte - b'0');
            for slot in &mut mag_le {
                let acc = u16::from(*slot) * 10 + carry;
                let [low, high] = acc.to_le_bytes();
                *slot = low;
                carry = u16::from(high);
            }
            if carry > 0 {
                let [low, _] = carry.to_le_bytes();
                mag_le.push(low);
            }
        }
        mag_le.reverse();
        Ok(Self::bigint(sign, &mag_le))
    }

    /// Decodes and validates a canonical `[13, neg, minimal_be_magnitude]` `BigInt`.
    pub fn decode_bigint(&self) -> Result<CanonicalBigInt, CborError> {
        let Self::Array(items) = self else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical BigInt array [13, neg, magnitude]",
            ));
        };
        let [Self::Unsigned(tag), Self::Bool(neg), Self::Bytes(mag)] = items.as_slice() else {
            return Err(CborError::InvalidSemanticValue(
                "expected canonical BigInt array [13, neg, magnitude]",
            ));
        };
        if *tag != u64::from(TAG_BIGINT) {
            return Err(CborError::InvalidSemanticValue("unexpected BigInt tag"));
        }
        if mag.first() == Some(&0) {
            return Err(CborError::InvalidSemanticValue(
                "BigInt magnitude must not have leading zero bytes",
            ));
        }
        if *neg && mag.is_empty() {
            return Err(CborError::InvalidSemanticValue(
                "BigInt zero must not be negative",
            ));
        }
        let sign = if *neg {
            Sign::Negative
        } else {
            Sign::NonNegative
        };
        Ok(CanonicalBigInt {
            sign,
            magnitude_be: mag.clone(),
        })
    }

    /// Encodes a validated typed semantic reference as a 36-byte CBOR byte string.
    pub fn semantic_ref(reference: impl Into<SemanticRef>) -> Self {
        Self::Bytes(reference.into().to_wire().to_vec())
    }

    /// Decodes and validates a 36-byte semantic reference byte string.
    pub fn decode_semantic_ref(&self) -> Result<SemanticRef, CborError> {
        let Self::Bytes(raw) = self else {
            return Err(CborError::InvalidSemanticValue(
                "expected 36-byte semantic address byte string",
            ));
        };
        Ok(SemanticRef::from_wire(raw)?)
    }

    /// Encodes a validated typed semantic reference as `[domain_tag, schema, digest_32b]`.
    pub fn semantic_ref_tuple(reference: impl Into<SemanticRef>) -> Self {
        let reference = reference.into();
        Self::Array(vec![
            Self::Unsigned(u64::from(reference.domain())),
            Self::Unsigned(u64::from(reference.schema())),
            Self::Bytes(reference.digest().to_vec()),
        ])
    }

    /// Decodes and validates a `[domain_tag, schema, digest_32b]` semantic reference.
    pub fn decode_semantic_ref_tuple(&self) -> Result<SemanticRef, CborError> {
        let Self::Array(items) = self else {
            return Err(CborError::InvalidSemanticValue(
                "expected semantic reference tuple [domain_tag, schema, digest_32b]",
            ));
        };
        let [
            Self::Unsigned(domain),
            Self::Unsigned(schema),
            Self::Bytes(digest),
        ] = items.as_slice()
        else {
            return Err(CborError::InvalidSemanticValue(
                "expected semantic reference tuple [domain_tag, schema, digest_32b]",
            ));
        };
        let domain = u8::try_from(*domain).map_err(|_| {
            CborError::InvalidSemanticValue("semantic reference domain tag out of range")
        })?;
        let schema = u8::try_from(*schema).map_err(|_| {
            CborError::InvalidSemanticValue("semantic reference schema out of range")
        })?;
        let digest: [u8; 32] = digest.as_slice().try_into().map_err(|_| {
            CborError::InvalidSemanticValue("semantic reference digest must be 32 bytes")
        })?;
        Ok(SemanticRef::from_parts(domain, schema, digest)?)
    }
}
