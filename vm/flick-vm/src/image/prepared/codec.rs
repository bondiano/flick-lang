//! Values in few bytes, without the names of their types and fields: only a
//! reader of the same version knows what the bytes say.
//!
//! - an unsigned integer: 7 bits a byte, the lowest first, the top bit on all but
//!   the last; a signed one first becomes `x << 1 ^ x >> 63`
//! - a float: 8 bytes of its binary64 form; a boolean: one byte
//! - text and bytes: the length, then the bytes
//! - a list or a map: the count, then the items; a tuple: the items
//! - an optional value: a byte for whether it is there, then the value
//! - a record: a set of the fields left out, as an integer, then the others
//! - a variant: its number, doubled, plus one when a set of the fields left out
//!   follows; then what it has

use std::error;
use std::fmt::{self, Display};

use serde::de::{self, DeserializeOwned};
use serde::ser::{self, Serialize};

mod read;
mod write;

use read::Reader;
use write::Writer;

/// Why the bytes are not the value that was asked for, or cannot say it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::image) struct CodecError(String);

impl Display for CodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl error::Error for CodecError {}

impl de::Error for CodecError {
    fn custom<T: Display>(message: T) -> Self {
        Self(message.to_string())
    }
}

impl ser::Error for CodecError {
    fn custom<T: Display>(message: T) -> Self {
        Self(message.to_string())
    }
}

fn fail<T>(message: &str) -> Result<T, CodecError> {
    Err(CodecError(message.to_owned()))
}

/// Appends `value` to `out`.
pub(in crate::image) fn write<T: Serialize>(
    value: &T,
    out: &mut Vec<u8>,
) -> Result<(), CodecError> {
    value.serialize(Writer { out })
}

/// Reads the one value that `bytes` are. A byte can stand for a value that takes
/// a hundred in memory, so this lowers `budget` by the values it reads and fails
/// when none is left.
pub(in crate::image) fn read<T: DeserializeOwned>(
    bytes: &[u8],
    budget: &mut usize,
) -> Result<T, CodecError> {
    let mut reader = Reader::new(bytes, *budget);
    let value = T::deserialize(&mut reader)?;
    *budget = reader.budget;
    match reader.left() {
        0 => Ok(value),
        left => fail(&format!("{left} bytes follow the value")),
    }
}
