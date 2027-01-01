//! Verification of canonical CBOR and frames without building their values.
//!
//! The walk makes every check [`decode_canonical`](super::decode_canonical)
//! makes, in the same order, so it fails with the same error; it keeps one
//! small entry per open container instead of a tree of values.

use std::cmp::Ordering;
use std::str;

use super::decode::Decoder;
use super::error::{CborError, DecodeLimits, FrameError, LimitKind};
use super::{
    AI_INDEFINITE, MAJOR_ARRAY, MAJOR_BYTES, MAJOR_MAP, MAJOR_NEGATIVE, MAJOR_SIMPLE, MAJOR_TAG,
    MAJOR_TEXT, MAJOR_UNSIGNED, SIMPLE_FALSE, SIMPLE_NULL, SIMPLE_TRUE, len_as_u64,
};

/// A container whose items are still being walked.
enum Open<'a> {
    Array {
        remaining: usize,
    },
    Map {
        prev_key: Option<&'a [u8]>,
        key_start: usize,
        in_value: bool,
        remaining_pairs: usize,
    },
}

/// Whether `bytes` is one canonical CBOR item under `limits`: `Ok` exactly
/// when [`decode_canonical`](super::decode_canonical) accepts it, and
/// otherwise its error.
pub(in crate::ir::identity) fn verify_canonical(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<(), CborError> {
    if bytes.len() > limits.max_bytes {
        return Err(CborError::LimitExceeded(LimitKind::Bytes {
            limit: limits.max_bytes,
            actual: len_as_u64(bytes.len()),
        }));
    }
    Decoder::new(bytes, limits).walk_root()
}

/// Whether `bytes` is a canonical frame of `expected_domain` with a schema up
/// to `max_supported_schema`: `Ok` exactly when
/// [`decode_frame`](super::decode_frame) accepts it, and otherwise its error.
pub(in crate::ir::identity) fn verify_frame(
    bytes: &[u8],
    expected_domain: &str,
    max_supported_schema: u8,
    limits: DecodeLimits,
) -> Result<(), FrameError> {
    verify_canonical(bytes, limits)?;
    // canonical bytes: their heads read without failing
    let mut frame = Decoder::new(bytes, limits);
    let (major, len) = frame.head()?;
    if major != MAJOR_ARRAY || len != 3 {
        return Err(FrameError::InvalidStructure);
    }
    let (major, len) = frame.head()?;
    if major != MAJOR_TEXT {
        return Err(FrameError::InvalidStructure);
    }
    let len = usize::try_from(len).map_err(|_| FrameError::InvalidStructure)?;
    let domain =
        str::from_utf8(frame.read_slice(len)?).map_err(|_| FrameError::InvalidStructure)?;
    if domain.is_empty() {
        return Err(FrameError::InvalidStructure);
    }
    let (major, schema) = frame.head()?;
    if major != MAJOR_UNSIGNED {
        return Err(FrameError::InvalidStructure);
    }
    if domain != expected_domain {
        return Err(FrameError::UnknownDomain {
            expected: expected_domain.to_owned(),
            found: domain.to_owned(),
        });
    }
    if schema == 0 || schema > u64::from(max_supported_schema) {
        return Err(FrameError::UnknownSchema {
            domain: domain.to_owned(),
            found: schema,
            max_supported: max_supported_schema,
        });
    }
    Ok(())
}

/// The payload of a verified frame `[domain, schema, payload]` when it is a
/// byte string.
pub(in crate::ir::identity) fn byte_payload(frame: &[u8]) -> Option<&[u8]> {
    let mut frame = Decoder::new(frame, DecodeLimits::DEFAULT);
    frame.head().ok()?;
    let (_, domain) = frame.head().ok()?;
    frame.read_slice(usize::try_from(domain).ok()?).ok()?;
    frame.head().ok()?;
    let (major, length) = frame.head().ok()?;
    let payload = frame.read_slice(usize::try_from(length).ok()?).ok()?;
    (major == MAJOR_BYTES).then_some(payload)
}

impl<'a> Decoder<'a> {
    /// The major type and argument of the next head.
    fn head(&mut self) -> Result<(u8, u64), CborError> {
        let offset = self.pos;
        let initial = self.read_byte()?;
        let (major, ai) = (initial >> 5, initial & 0x1f);
        Ok((major, self.read_argument(offset, major, ai)?))
    }

    fn walk_root(&mut self) -> Result<(), CborError> {
        let mut open: Vec<Open<'a>> = Vec::new();
        loop {
            if self.walk_step(&mut open)? {
                continue;
            }
            // an item ended: account for it in the containers around it
            loop {
                let Some(top) = open.last_mut() else {
                    if self.pos != self.input.len() {
                        return Err(CborError::TrailingBytes {
                            offset: self.pos,
                            trailing: self.input.len() - self.pos,
                        });
                    }
                    return Ok(());
                };
                match top {
                    Open::Array { remaining } => {
                        if *remaining > 1 {
                            *remaining -= 1;
                            break;
                        }
                    }
                    Open::Map {
                        prev_key,
                        key_start,
                        in_value: in_value @ false,
                        ..
                    } => {
                        let key = &self.input[*key_start..self.pos];
                        if let Some(prev) = *prev_key {
                            match prev.cmp(key) {
                                Ordering::Equal => return Err(CborError::DuplicateKey),
                                Ordering::Greater => {
                                    return Err(CborError::UnsortedMapKey { offset: *key_start });
                                }
                                Ordering::Less => {}
                            }
                        }
                        *prev_key = Some(key);
                        *in_value = true;
                        break;
                    }
                    Open::Map {
                        key_start,
                        in_value,
                        remaining_pairs,
                        ..
                    } => {
                        if *remaining_pairs > 1 {
                            *remaining_pairs -= 1;
                            *in_value = false;
                            *key_start = self.pos;
                            break;
                        }
                    }
                }
                open.pop();
            }
        }
    }

    /// Walks one head: `true` when it opened a container, `false` when it
    /// ended an item.
    fn walk_step(&mut self, open: &mut Vec<Open<'a>>) -> Result<bool, CborError> {
        self.consume_item()?;
        let offset = self.pos;
        let initial = self.read_byte()?;
        let major = initial >> 5;
        let ai = initial & 0x1f;
        match major {
            MAJOR_UNSIGNED | MAJOR_NEGATIVE => {
                self.read_argument(offset, major, ai)?;
            }
            MAJOR_BYTES => {
                let len = self.read_argument(offset, major, ai)?;
                let len = self.check_byte_len(len)?;
                self.read_slice(len)?;
            }
            MAJOR_TEXT => {
                let len = self.read_argument(offset, major, ai)?;
                let len = self.check_byte_len(len)?;
                let text_offset = self.pos;
                str::from_utf8(self.read_slice(len)?).map_err(|_| CborError::InvalidUtf8 {
                    offset: text_offset,
                })?;
            }
            MAJOR_ARRAY | MAJOR_MAP => {
                let len = self.read_argument(offset, major, ai)?;
                if open.len() >= self.limits.max_depth {
                    return Err(CborError::LimitExceeded(LimitKind::Depth {
                        limit: self.limits.max_depth,
                    }));
                }
                if major == MAJOR_ARRAY {
                    let remaining = self.check_item_count(len)?;
                    if remaining > 0 {
                        open.push(Open::Array { remaining });
                        return Ok(true);
                    }
                } else {
                    let items =
                        len.checked_mul(2)
                            .ok_or(CborError::LimitExceeded(LimitKind::Items {
                                limit: self.limits.max_items,
                            }))?;
                    self.check_item_count(items)?;
                    let pairs = usize::try_from(len).expect("2 * pairs already checked");
                    if pairs > 0 {
                        open.push(Open::Map {
                            prev_key: None,
                            key_start: self.pos,
                            in_value: false,
                            remaining_pairs: pairs,
                        });
                        return Ok(true);
                    }
                }
            }
            MAJOR_TAG => {
                return Err(match ai {
                    28..=AI_INDEFINITE => CborError::InvalidAdditionalInfo {
                        offset,
                        additional_info: ai,
                    },
                    _ => CborError::UnsupportedItem {
                        offset,
                        major,
                        additional_info: ai,
                    },
                });
            }
            MAJOR_SIMPLE => match ai {
                SIMPLE_FALSE | SIMPLE_TRUE | SIMPLE_NULL => {}
                28..=30 => {
                    return Err(CborError::InvalidAdditionalInfo {
                        offset,
                        additional_info: ai,
                    });
                }
                AI_INDEFINITE => return Err(CborError::IndefiniteLength { offset }),
                _ => {
                    return Err(CborError::UnsupportedItem {
                        offset,
                        major,
                        additional_info: ai,
                    });
                }
            },
            _ => unreachable!("major type is 3 bits"),
        }
        Ok(false)
    }
}
