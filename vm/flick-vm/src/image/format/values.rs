//! A section that holds values one after another, without the names of their
//! types and fields.

use std::fmt;

use flick_core::parallel::parallel;
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::image::ImageError;
use crate::image::prepared::{MAX_VALUES, codec};

const LENGTH_BYTES: usize = size_of::<u32>();

/// A value of a section that holds them one after another: the length of its
/// bytes, then the value as [`codec`] writes it.
pub(in crate::image) fn framed<T: Serialize>(
    value: &T,
    label: &str,
) -> Result<Vec<u8>, ImageError> {
    let mut out = vec![0; LENGTH_BYTES];
    let failed = |err: &dyn fmt::Display| {
        ImageError::Corrupt(format!("failed to encode {label} section: {err}"))
    };
    codec::write(value, &mut out).map_err(|err| failed(&err))?;
    let len = u32::try_from(out.len() - LENGTH_BYTES).map_err(|err| failed(&err))?;
    out[..LENGTH_BYTES].copy_from_slice(&len.to_le_bytes());
    Ok(out)
}

/// The values of a section that [`framed`] wrote, each within a budget of its own.
pub(super) fn unframed<T: DeserializeOwned + Send>(
    mut slice: &[u8],
    label: &str,
) -> Result<Vec<T>, ImageError> {
    let corrupt = |why: &dyn fmt::Display| {
        ImageError::Corrupt(format!("failed to decode {label} section: {why}"))
    };
    let mut values = Vec::new();
    while let Some((len, rest)) = slice.split_first_chunk() {
        let (value, rest) = usize::try_from(u32::from_le_bytes(*len))
            .ok()
            .and_then(|len| rest.split_at_checked(len))
            .ok_or_else(|| corrupt(&"it ends inside a value"))?;
        values.push(value);
        slice = rest;
    }
    if !slice.is_empty() {
        return Err(corrupt(&"it ends inside a length"));
    }
    let all: Vec<usize> = (0..values.len()).collect();
    let read = |i: usize| codec::read(values[i], &mut { MAX_VALUES }).map_err(|err| corrupt(&err));
    parallel(&all, read).into_iter().collect()
}
