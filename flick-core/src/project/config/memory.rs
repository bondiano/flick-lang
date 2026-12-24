//! `[target.<name>.memory]` and `[target.<name>.limits]` of `flick.toml`,
//! and the board file they may name, as written.

use std::collections::BTreeMap;
use std::{fmt, ops};

use serde::de::{Error, Unexpected, Visitor};
use serde::{Deserialize, Deserializer};
use toml::Spanned;

use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};

/// A number of bytes: an integer, or a string with `KiB`, `MiB` or `GiB`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bytes(pub u64);

impl<'de> Deserialize<'de> for Bytes {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Size;
        impl Visitor<'_> for Size {
            type Value = Bytes;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a number of bytes: an integer, or a string such as \"320KiB\"")
            }
            fn visit_i64<E: Error>(self, value: i64) -> Result<Bytes, E> {
                u64::try_from(value)
                    .map(Bytes)
                    .map_err(|_| E::custom("a number of bytes is not negative"))
            }
            fn visit_str<E: Error>(self, value: &str) -> Result<Bytes, E> {
                let digits = value.bytes().take_while(u8::is_ascii_digit).count();
                let (number, unit) = value.split_at(digits);
                let scale = match unit.trim_start() {
                    "" | "B" => 1,
                    "KiB" => 1 << 10,
                    "MiB" => 1 << 20,
                    "GiB" => 1 << 30,
                    _ => return Err(E::invalid_value(Unexpected::Str(value), &self)),
                };
                (number.parse::<u64>().ok())
                    .and_then(|n| n.checked_mul(scale))
                    .map(Bytes)
                    .ok_or_else(|| E::invalid_value(Unexpected::Str(value), &self))
            }
        }
        deserializer.deserialize_any(Size)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Access {
    #[default]
    ReadWrite,
    ReadOnly,
}

/// A region of physical memory.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct RawRegion {
    pub size: Spanned<Bytes>,
    /// Its first address. Regions that have one must not overlap.
    pub origin: Option<Spanned<Bytes>>,
    #[serde(default)]
    pub access: Access,
    /// The alignment every reservation in it is rounded up to.
    pub align: Option<Spanned<Bytes>>,
    /// What devices can do with it, such as `dma`.
    #[serde(default)]
    pub features: Vec<String>,
    /// What the host keeps for itself.
    pub reserve: Option<Spanned<Bytes>>,
    /// The region this one is another view of: the same bytes.
    pub alias_of: Option<Spanned<String>>,
}

type Table<T> = BTreeMap<Spanned<String>, Spanned<T>>;

/// The table `memory`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case", default)]
pub struct RawMemory {
    pub version: Option<Spanned<u32>>,
    /// A file with the `memory` and `limits` of a board.
    pub board: Option<Spanned<String>>,
    /// The manifest of the firmware the program runs beside.
    pub firmware: Option<Spanned<String>>,
    /// The peaks of a run, for the report of the program that ran.
    pub measured: Option<Spanned<String>>,
    pub regions: Table<RawRegion>,
    /// The region of each storage use.
    pub uses: Table<String>,
}

pub type RawLimits = Table<Bytes>;

/// The two tables of one target, with the file their spans are in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetMemory {
    pub file: FileId,
    pub memory: RawMemory,
    pub limits: RawLimits,
}

impl TargetMemory {
    #[must_use]
    pub fn span<T>(&self, at: &Spanned<T>) -> Span {
        place(self.file, at.span())
    }

    /// The memory settings a board file holds.
    pub fn board(file: FileId, text: &str) -> Result<Self, Diagnostic> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields, rename_all = "kebab-case")]
        struct Board {
            #[serde(default)]
            memory: RawMemory,
            #[serde(default)]
            limits: RawLimits,
        }
        let Board { memory, limits } = toml::from_str(text).map_err(|error| {
            let at = error.span().unwrap_or(0..0);
            Diagnostic::error(codes::P072, error.message().to_owned(), place(file, at))
        })?;
        Ok(Self {
            file,
            memory,
            limits,
        })
    }
}

fn place(file: FileId, at: ops::Range<usize>) -> Span {
    let offset = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    Span::new(file, offset(at.start), offset(at.end))
}
