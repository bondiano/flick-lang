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

/// The values of a section that [`framed`] wrote, all within one budget.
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
    let (mut read, mut budget) = (Vec::with_capacity(values.len()), MAX_VALUES);
    while read.len() < values.len() {
        // as many at once as the budget has a byte of theirs for, so that
        // together they take at most twice what it allows
        let mut bytes = 0;
        let fits = values[read.len()..].iter().take_while(|value| {
            bytes += value.len();
            bytes <= MAX_VALUES
        });
        let next = fits.count().max(1);
        let all: Vec<usize> = (read.len()..read.len() + next).collect();
        for value in parallel(&all, |i| {
            let mut left = budget;
            codec::read(values[i], &mut left).map(|value| (value, budget - left))
        }) {
            let (value, used) = value.map_err(|err| corrupt(&err))?;
            budget =
                (budget.checked_sub(used)).ok_or_else(|| corrupt(&"it has too many values"))?;
            read.push(value);
        }
    }
    Ok(read)
}

#[cfg(test)]
mod tests {
    use super::{MAX_VALUES, framed, unframed};

    #[test]
    fn the_values_of_a_section_share_its_budget() {
        let of = |lengths: &[usize]| {
            let values = lengths.iter().map(|&length| vec![1_u8; length]);
            let framed = values.map(|value| framed(&value, "test").expect("bytes"));
            let section: Vec<u8> = framed.flatten().collect();
            let read = unframed::<Vec<u8>>(&section, "test").map_err(|err| err.to_string());
            read.map(|values| values.iter().map(Vec::len).collect::<Vec<_>>())
        };
        // as many small ones as there are, in their order
        let lengths: Vec<usize> = (0..100).collect();
        assert_eq!(of(&lengths), Ok(lengths));
        assert_eq!(of(&[]), Ok(Vec::new()));
        let most = [MAX_VALUES / 2; 2].map(|length| length - 10);
        assert_eq!(of(&most), Ok(most.to_vec()));
        for too_many in [
            &[MAX_VALUES + 1][..],
            &[MAX_VALUES / 2 + 10; 2],
            &[MAX_VALUES / 10; 11],
        ] {
            let refused = of(too_many).expect_err("too many values");
            assert!(refused.contains("values"), "{refused}");
        }
    }
}
