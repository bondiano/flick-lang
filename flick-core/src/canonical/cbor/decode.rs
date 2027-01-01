//! Strict bounded RFC 8949 §4.2.1 iterative canonical CBOR decoder and frame validator.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::str;

use super::error::{CborError, DecodeLimits, DecodedFrame, FrameError, LimitKind};
use super::value::{CanonicalKey, CborValue};
use super::{
    AI_INDEFINITE, AI_UINT8, AI_UINT16, AI_UINT32, AI_UINT64, MAJOR_ARRAY, MAJOR_BYTES, MAJOR_MAP,
    MAJOR_NEGATIVE, MAJOR_SIMPLE, MAJOR_TAG, MAJOR_TEXT, MAJOR_UNSIGNED, MAX_INLINE_ARG,
    SIMPLE_FALSE, SIMPLE_NULL, SIMPLE_TRUE, len_as_u64,
};

/// Cap pre-allocation for container vectors so crafted headers cannot reserve
/// excessive memory even when within `remaining_bytes` and `max_items`.
const MAX_PREALLOC_ITEMS: usize = 1024;

/// Decodes a canonical RFC 8949 §4.2.1 CBOR byte slice under `limits`.
///
/// For every byte slice accepted by this function, `encode_canonical(&val) == bytes`
/// holds byte-for-byte.
pub fn decode_canonical(bytes: &[u8], limits: DecodeLimits) -> Result<CborValue, CborError> {
    if bytes.len() > limits.max_bytes {
        return Err(CborError::LimitExceeded(LimitKind::Bytes {
            limit: limits.max_bytes,
            actual: len_as_u64(bytes.len()),
        }));
    }
    Decoder::new(bytes, limits).decode_root()
}

/// Decodes and validates a framed semantic object `[domain, schema, payload]`.
///
/// Rejects non-canonical CBOR, trailing bytes, malformed envelopes, domain
/// mismatches, and schema versions `0` or greater than `max_supported_schema`
/// before admission.
pub fn decode_frame(
    bytes: &[u8],
    expected_domain: &str,
    max_supported_schema: u8,
    limits: DecodeLimits,
) -> Result<DecodedFrame, FrameError> {
    let value = decode_canonical(bytes, limits)?;
    let CborValue::Array(items) = value else {
        return Err(FrameError::InvalidStructure);
    };
    let Ok([domain_val, schema_val, payload]) = <[CborValue; 3]>::try_from(items) else {
        return Err(FrameError::InvalidStructure);
    };
    let CborValue::Text(domain) = domain_val else {
        return Err(FrameError::InvalidStructure);
    };
    if domain.is_empty() {
        return Err(FrameError::InvalidStructure);
    }
    let CborValue::Unsigned(schema_raw) = schema_val else {
        return Err(FrameError::InvalidStructure);
    };
    if domain != expected_domain {
        return Err(FrameError::UnknownDomain {
            expected: expected_domain.to_owned(),
            found: domain,
        });
    }
    if schema_raw == 0 || schema_raw > u64::from(max_supported_schema) {
        return Err(FrameError::UnknownSchema {
            domain,
            found: schema_raw,
            max_supported: max_supported_schema,
        });
    }
    let schema = u8::try_from(schema_raw).expect("validated against max_supported_schema: u8");
    Ok(DecodedFrame {
        domain,
        schema,
        payload,
    })
}

enum DecodeFrame<'a> {
    Array {
        items: Vec<CborValue>,
        remaining: usize,
    },
    MapKey {
        entries: BTreeMap<CanonicalKey, CborValue>,
        prev_key: Option<&'a [u8]>,
        key_start: usize,
        remaining_pairs: usize,
    },
    MapValue {
        entries: BTreeMap<CanonicalKey, CborValue>,
        prev_key: Option<&'a [u8]>,
        current_key: CanonicalKey,
        remaining_pairs: usize,
    },
}

enum Step {
    Complete(CborValue),
    PushedContainer,
}

pub(super) struct Decoder<'a> {
    pub(super) input: &'a [u8],
    pub(super) pos: usize,
    pub(super) limits: DecodeLimits,
    remaining_items: usize,
}

impl<'a> Decoder<'a> {
    pub(super) fn new(input: &'a [u8], limits: DecodeLimits) -> Self {
        Self {
            input,
            pos: 0,
            limits,
            remaining_items: limits.max_items,
        }
    }

    fn remaining_bytes(&self) -> usize {
        self.input.len() - self.pos
    }

    pub(super) fn consume_item(&mut self) -> Result<(), CborError> {
        if self.remaining_items == 0 {
            return Err(CborError::LimitExceeded(LimitKind::Items {
                limit: self.limits.max_items,
            }));
        }
        self.remaining_items -= 1;
        Ok(())
    }

    pub(super) fn read_byte(&mut self) -> Result<u8, CborError> {
        let Some(&byte) = self.input.get(self.pos) else {
            return Err(CborError::UnexpectedEof);
        };
        self.pos += 1;
        Ok(byte)
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], CborError> {
        let slice = self.read_slice(N)?;
        Ok(slice.try_into().expect("slice length matches N"))
    }

    pub(super) fn read_slice(&mut self, len: usize) -> Result<&'a [u8], CborError> {
        let Some(end) = self.pos.checked_add(len) else {
            return Err(CborError::UnexpectedEof);
        };
        let Some(slice) = self.input.get(self.pos..end) else {
            return Err(CborError::UnexpectedEof);
        };
        self.pos = end;
        Ok(slice)
    }

    pub(super) fn read_argument(
        &mut self,
        offset: usize,
        major: u8,
        ai: u8,
    ) -> Result<u64, CborError> {
        match ai {
            0..=MAX_INLINE_ARG => Ok(u64::from(ai)),
            AI_UINT8 => {
                let v = u64::from(self.read_byte()?);
                if v <= u64::from(MAX_INLINE_ARG) {
                    return Err(CborError::NonCanonicalHead {
                        offset,
                        additional_info: ai,
                        value: v,
                    });
                }
                Ok(v)
            }
            AI_UINT16 => {
                let v = u64::from(u16::from_be_bytes(self.read_array::<2>()?));
                if u8::try_from(v).is_ok() {
                    return Err(CborError::NonCanonicalHead {
                        offset,
                        additional_info: ai,
                        value: v,
                    });
                }
                Ok(v)
            }
            AI_UINT32 => {
                let v = u64::from(u32::from_be_bytes(self.read_array::<4>()?));
                if u16::try_from(v).is_ok() {
                    return Err(CborError::NonCanonicalHead {
                        offset,
                        additional_info: ai,
                        value: v,
                    });
                }
                Ok(v)
            }
            AI_UINT64 => {
                let v = u64::from_be_bytes(self.read_array::<8>()?);
                if u32::try_from(v).is_ok() {
                    return Err(CborError::NonCanonicalHead {
                        offset,
                        additional_info: ai,
                        value: v,
                    });
                }
                Ok(v)
            }
            28..=30 => Err(CborError::InvalidAdditionalInfo {
                offset,
                additional_info: ai,
            }),
            AI_INDEFINITE => {
                if matches!(major, MAJOR_BYTES | MAJOR_TEXT | MAJOR_ARRAY | MAJOR_MAP) {
                    Err(CborError::IndefiniteLength { offset })
                } else {
                    Err(CborError::InvalidAdditionalInfo {
                        offset,
                        additional_info: ai,
                    })
                }
            }
            _ => unreachable!("additional info is masked to 5 bits"),
        }
    }

    pub(super) fn check_byte_len(&self, len: u64) -> Result<usize, CborError> {
        let max_bytes = len_as_u64(self.limits.max_bytes);
        if len > max_bytes {
            return Err(CborError::LimitExceeded(LimitKind::Bytes {
                limit: self.limits.max_bytes,
                actual: len,
            }));
        }
        usize::try_from(len).map_err(|_| {
            CborError::LimitExceeded(LimitKind::Bytes {
                limit: self.limits.max_bytes,
                actual: len,
            })
        })
    }

    pub(super) fn check_item_count(&self, needed: u64) -> Result<usize, CborError> {
        let remaining = len_as_u64(self.remaining_items);
        if needed > remaining {
            return Err(CborError::LimitExceeded(LimitKind::Items {
                limit: self.limits.max_items,
            }));
        }
        usize::try_from(needed).map_err(|_| {
            CborError::LimitExceeded(LimitKind::Items {
                limit: self.limits.max_items,
            })
        })
    }

    fn decode_root(&mut self) -> Result<CborValue, CborError> {
        let mut frames: Vec<DecodeFrame<'a>> = Vec::new();
        loop {
            let mut value = match self.decode_step(&mut frames)? {
                Step::Complete(v) => v,
                Step::PushedContainer => continue,
            };

            loop {
                let Some(frame) = frames.pop() else {
                    if self.pos != self.input.len() {
                        return Err(CborError::TrailingBytes {
                            offset: self.pos,
                            trailing: self.input.len() - self.pos,
                        });
                    }
                    return Ok(value);
                };
                match frame {
                    DecodeFrame::Array {
                        mut items,
                        remaining,
                    } => {
                        items.push(value);
                        if remaining > 1 {
                            frames.push(DecodeFrame::Array {
                                items,
                                remaining: remaining - 1,
                            });
                            break;
                        }
                        value = CborValue::Array(items);
                    }
                    DecodeFrame::MapKey {
                        entries,
                        prev_key,
                        key_start,
                        remaining_pairs,
                    } => {
                        let key_bytes = &self.input[key_start..self.pos];
                        if let Some(prev) = prev_key {
                            match prev.cmp(key_bytes) {
                                Ordering::Equal => return Err(CborError::DuplicateKey),
                                Ordering::Greater => {
                                    return Err(CborError::UnsortedMapKey { offset: key_start });
                                }
                                Ordering::Less => {}
                            }
                        }
                        let current_key = CanonicalKey::from_verified(key_bytes.to_vec(), value);
                        frames.push(DecodeFrame::MapValue {
                            entries,
                            prev_key: Some(key_bytes),
                            current_key,
                            remaining_pairs,
                        });
                        break;
                    }
                    DecodeFrame::MapValue {
                        mut entries,
                        prev_key,
                        current_key,
                        remaining_pairs,
                    } => {
                        entries.insert(current_key, value);
                        if remaining_pairs > 1 {
                            frames.push(DecodeFrame::MapKey {
                                entries,
                                prev_key,
                                key_start: self.pos,
                                remaining_pairs: remaining_pairs - 1,
                            });
                            break;
                        }
                        value = CborValue::Map(entries);
                    }
                }
            }
        }
    }

    fn enter_array(&self, len: u64, frames: &mut Vec<DecodeFrame<'a>>) -> Result<Step, CborError> {
        if frames.len() >= self.limits.max_depth {
            return Err(CborError::LimitExceeded(LimitKind::Depth {
                limit: self.limits.max_depth,
            }));
        }
        let len = self.check_item_count(len)?;
        if len == 0 {
            return Ok(Step::Complete(CborValue::Array(Vec::new())));
        }
        let cap = len.min(self.remaining_bytes()).min(MAX_PREALLOC_ITEMS);
        frames.push(DecodeFrame::Array {
            items: Vec::with_capacity(cap),
            remaining: len,
        });
        Ok(Step::PushedContainer)
    }

    fn enter_map(&self, pairs: u64, frames: &mut Vec<DecodeFrame<'a>>) -> Result<Step, CborError> {
        if frames.len() >= self.limits.max_depth {
            return Err(CborError::LimitExceeded(LimitKind::Depth {
                limit: self.limits.max_depth,
            }));
        }
        let needed_items =
            pairs
                .checked_mul(2)
                .ok_or(CborError::LimitExceeded(LimitKind::Items {
                    limit: self.limits.max_items,
                }))?;
        let _ = self.check_item_count(needed_items)?;
        let pairs = usize::try_from(pairs).expect("2 * pairs already checked against usize");
        if pairs == 0 {
            return Ok(Step::Complete(CborValue::Map(BTreeMap::new())));
        }
        frames.push(DecodeFrame::MapKey {
            entries: BTreeMap::new(),
            prev_key: None,
            key_start: self.pos,
            remaining_pairs: pairs,
        });
        Ok(Step::PushedContainer)
    }

    fn decode_step(&mut self, frames: &mut Vec<DecodeFrame<'a>>) -> Result<Step, CborError> {
        self.consume_item()?;
        let offset = self.pos;
        let initial = self.read_byte()?;
        let major = initial >> 5;
        let ai = initial & 0x1f;

        match major {
            MAJOR_UNSIGNED => Ok(Step::Complete(CborValue::Unsigned(
                self.read_argument(offset, major, ai)?,
            ))),
            MAJOR_NEGATIVE => Ok(Step::Complete(CborValue::Negative(
                self.read_argument(offset, major, ai)?,
            ))),
            MAJOR_BYTES => {
                let len = self.read_argument(offset, major, ai)?;
                let len = self.check_byte_len(len)?;
                let slice = self.read_slice(len)?;
                Ok(Step::Complete(CborValue::Bytes(slice.to_vec())))
            }
            MAJOR_TEXT => {
                let len = self.read_argument(offset, major, ai)?;
                let len = self.check_byte_len(len)?;
                let text_offset = self.pos;
                let slice = self.read_slice(len)?;
                let text = str::from_utf8(slice).map_err(|_| CborError::InvalidUtf8 {
                    offset: text_offset,
                })?;
                Ok(Step::Complete(CborValue::Text(text.to_owned())))
            }
            MAJOR_ARRAY => {
                let len = self.read_argument(offset, major, ai)?;
                self.enter_array(len, frames)
            }
            MAJOR_MAP => {
                let pairs = self.read_argument(offset, major, ai)?;
                self.enter_map(pairs, frames)
            }
            MAJOR_TAG => match ai {
                28..=AI_INDEFINITE => Err(CborError::InvalidAdditionalInfo {
                    offset,
                    additional_info: ai,
                }),
                _ => Err(CborError::UnsupportedItem {
                    offset,
                    major,
                    additional_info: ai,
                }),
            },
            MAJOR_SIMPLE => match ai {
                SIMPLE_FALSE => Ok(Step::Complete(CborValue::Bool(false))),
                SIMPLE_TRUE => Ok(Step::Complete(CborValue::Bool(true))),
                SIMPLE_NULL => Ok(Step::Complete(CborValue::Null)),
                28..=30 => Err(CborError::InvalidAdditionalInfo {
                    offset,
                    additional_info: ai,
                }),
                AI_INDEFINITE => Err(CborError::IndefiniteLength { offset }),
                _ => Err(CborError::UnsupportedItem {
                    offset,
                    major,
                    additional_info: ai,
                }),
            },
            _ => unreachable!("major type is 3 bits"),
        }
    }
}
