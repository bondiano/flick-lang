//! The sections of a prepared image, which a reader may use where they lie.
//!
//! All integers are unsigned and little-endian. The file is:
//! - `[0..4]` the bytes `FLKB`
//! - `[4..8]` [`LAYOUT_VERSION`], for what this comment says
//! - `[8..12]` [`BYTECODE_VERSION`], for what the sections hold
//! - `[12..16]` the length of the file
//! - `[16..20]` the number of sections, [`Section::ALL`]
//! - `[20..32]` zeros
//! - `[32..64]` the hash of the compiler
//! - `[64..96]` the SHA-256 of all that follows
//! - an entry of 16 bytes for each section: its tag, its offset in the file, its
//!   length and its alignment
//! - the sections in the order of their tags, each at the first place after the
//!   last that is aligned, with zeros between them
//!
//! So a file has one form only: a section cannot overlap another, repeat or hide
//! bytes. The section `functions` has an entry of 20 bytes for each function:
//! the offset and the length of its code in the section `code`, the same for its
//! places in the source in `positions`, and the number of its instructions.
//! These too follow each other without a gap.

use std::borrow::Cow;
use std::ops::Range;

use sha2::{Digest as _, Sha256};

use super::source::ImageSource;
use crate::image::format::sha256_bytes;
use crate::image::{ImageError, ImageHash, compiler_hash};
use crate::sandbox::MAX_IMAGE_BYTES;

/// The first bytes of a prepared image.
pub const PREPARED_MAGIC: &[u8; 4] = b"FLKB";

const LAYOUT_VERSION: u32 = 1;

/// The version of the instructions and tables in the sections. A change of
/// their types changes it.
pub(super) const BYTECODE_VERSION: u32 = 2;

pub(super) const HEADER_BYTES: usize = 96;
const ENTRY_BYTES: usize = 16;
const FUNCTION_BYTES: usize = 20;
const ALIGN: usize = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub(super) enum Section {
    Manifest = 1,
    Tables = 2,
    Functions = 3,
    Code = 4,
    Positions = 5,
}

const COUNT: usize = Section::ALL.len();

impl Section {
    const ALL: [Self; 5] = [
        Self::Manifest,
        Self::Tables,
        Self::Functions,
        Self::Code,
        Self::Positions,
    ];

    const fn index(self) -> usize {
        self as usize - 1
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Manifest => "manifest",
            Self::Tables => "tables",
            Self::Functions => "functions",
            Self::Code => "code",
            Self::Positions => "positions",
        }
    }
}

/// The payloads of the sections.
pub(super) type Payloads = [Vec<u8>; COUNT];

/// Where a function lies in the sections `code` and `positions`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FunctionPlace {
    pub(super) code: Range<usize>,
    pub(super) positions: Range<usize>,
    pub(super) instructions: usize,
}

/// The checked sections of a file.
#[derive(Debug, Clone, Copy)]
pub(super) struct Sections<S> {
    file: S,
    starts: Starts,
}

/// The offset and the length of each section.
type Starts = [(usize, usize); COUNT];

fn corrupt<T>(detail: impl Into<String>) -> Result<T, ImageError> {
    Err(ImageError::Corrupt(detail.into()))
}

fn word(x: usize) -> Result<[u8; 4], ImageError> {
    match u32::try_from(x) {
        Ok(x) => Ok(x.to_le_bytes()),
        Err(_) => corrupt("the image is larger than 4 GiB"),
    }
}

/// The integer at `at`, which the caller knows to be there.
fn read_word(bytes: &[u8], at: usize) -> usize {
    let mut word = [0; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    // no target with a smaller address space runs the VM
    u32::from_le_bytes(word) as usize
}

/// Appends a place to the section `functions`.
pub(super) fn write_place(place: &FunctionPlace, out: &mut Vec<u8>) -> Result<(), ImageError> {
    for x in [
        place.code.start,
        place.code.len(),
        place.positions.start,
        place.positions.len(),
        place.instructions,
    ] {
        out.extend_from_slice(&word(x)?);
    }
    Ok(())
}

/// Writes the digest of the directory and the sections into the header.
pub(super) fn seal(file: &mut [u8]) {
    let (header, rest) = file.split_at_mut(HEADER_BYTES);
    header[64..].copy_from_slice(&sha256_bytes(rest));
}

/// Puts the sections together to a file.
pub(super) fn write(payloads: &Payloads) -> Result<Vec<u8>, ImageError> {
    let mut directory = Vec::with_capacity(COUNT * ENTRY_BYTES);
    let mut end = HEADER_BYTES + COUNT * ENTRY_BYTES;
    for (section, payload) in Section::ALL.into_iter().zip(payloads) {
        let start = end.next_multiple_of(ALIGN);
        end = start + payload.len();
        for x in [section as usize, start, payload.len(), ALIGN] {
            directory.extend_from_slice(&word(x)?);
        }
    }
    if end > MAX_IMAGE_BYTES {
        return corrupt(format!("{end} bytes are more than {MAX_IMAGE_BYTES}"));
    }
    let mut out = Vec::with_capacity(end);
    out.extend_from_slice(PREPARED_MAGIC);
    out.extend_from_slice(&LAYOUT_VERSION.to_le_bytes());
    out.extend_from_slice(&BYTECODE_VERSION.to_le_bytes());
    out.extend_from_slice(&word(end)?);
    out.extend_from_slice(&word(COUNT)?);
    out.extend_from_slice(&[0; 12]);
    out.extend_from_slice(&compiler_hash());
    out.resize(HEADER_BYTES, 0);
    out.extend_from_slice(&directory);
    for payload in payloads {
        out.resize(out.len().next_multiple_of(ALIGN), 0);
        out.extend_from_slice(payload);
    }
    seal(&mut out);
    Ok(out)
}

/// The SHA-256 of all behind the header, read in parts so that a file never
/// has to be in memory as a whole.
fn digest(file: &impl ImageSource) -> Result<ImageHash, ImageError> {
    const PART: usize = 64 * 1024;
    let mut digest = Sha256::new();
    for start in (HEADER_BYTES..file.len()).step_by(PART) {
        digest.update(file.read(start..file.len().min(start + PART))?);
    }
    Ok(digest.finalize().into())
}

impl<S: ImageSource> Sections<S> {
    /// Checks everything of the file but what the sections hold.
    pub(super) fn parse(file: S) -> Result<Self, ImageError> {
        let starts = Self::starts(&file)?;
        Ok(Self { file, starts })
    }

    fn starts(file: &S) -> Result<Starts, ImageError> {
        let truncated = |detail: String| Err(ImageError::Truncated(detail));
        let file_len = file.len();
        if file_len > MAX_IMAGE_BYTES {
            return corrupt(format!("{file_len} bytes are more than {MAX_IMAGE_BYTES}"));
        }
        let first = HEADER_BYTES + COUNT * ENTRY_BYTES;
        if file_len < first {
            return truncated(format!("{file_len} bytes have no room for a header"));
        }
        let header = file.read(0..first)?;
        let bytes = &*header;
        if !bytes.starts_with(PREPARED_MAGIC) {
            return corrupt("it does not start as a prepared image does");
        }
        for (at, expected, of) in [
            (4, LAYOUT_VERSION, "layout"),
            (8, BYTECODE_VERSION, "bytecode"),
        ] {
            let found = read_word(bytes, at);
            if found != expected as usize {
                return corrupt(format!(
                    "unsupported {of} version {found} (expected {expected}). Build the image \
                     again with this version of Flick"
                ));
            }
        }
        let mut found = ImageHash::default();
        found.copy_from_slice(&bytes[32..64]);
        if found != compiler_hash() {
            return Err(ImageError::CompilerHashMismatch {
                expected: compiler_hash(),
                found,
            });
        }
        let len = read_word(bytes, 12);
        if len != file_len {
            return truncated(format!("{file_len} of {len} bytes are there"));
        }
        if read_word(bytes, 16) != COUNT || bytes[20..32] != [0; 12] {
            return corrupt("the header has no known form");
        }
        let mut starts = [(0, 0); COUNT];
        let mut end = first;
        for (section, place) in Section::ALL.into_iter().zip(&mut starts) {
            let entry = HEADER_BYTES + section.index() * ENTRY_BYTES;
            let start = end.next_multiple_of(ALIGN);
            let len = read_word(bytes, entry + 8);
            let is_next = read_word(bytes, entry) == section as usize
                && read_word(bytes, entry + 4) == start
                && read_word(bytes, entry + 12) == ALIGN;
            let room = file_len.checked_sub(start);
            if !is_next || room.is_none_or(|room| len > room) {
                return corrupt(format!("section `{}` is out of place", section.name()));
            }
            if file.read(end..start)?.iter().any(|&byte| byte != 0) {
                return corrupt(format!("bytes before section `{}`", section.name()));
            }
            end = start + len;
            *place = (start, len);
        }
        if end != file_len {
            return corrupt("bytes after the last section");
        }
        let (_, functions) = starts[Section::Functions.index()];
        if !functions.is_multiple_of(FUNCTION_BYTES) {
            return corrupt("section `functions` ends inside an entry");
        }
        if header[64..HEADER_BYTES] != digest(file)? {
            return corrupt("the digest does not match the sections");
        }
        Ok(starts)
    }

    fn len(&self, section: Section) -> usize {
        self.starts[section.index()].1
    }

    pub(super) fn get(&self, section: Section) -> Result<Cow<'_, [u8]>, ImageError> {
        self.part(section, &(0..self.len(section)))
    }

    /// The bytes `at` of `section`, which are inside it.
    pub(super) fn part(
        &self,
        section: Section,
        at: &Range<usize>,
    ) -> Result<Cow<'_, [u8]>, ImageError> {
        let (start, _) = self.starts[section.index()];
        self.file.read(start + at.start..start + at.end)
    }

    /// The places of the functions in order, once all of them are checked.
    pub(super) fn places(&self) -> Result<Vec<FunctionPlace>, ImageError> {
        let (mut code_end, mut positions_end) = (0, 0);
        let mut places = Vec::new();
        let entries = self.get(Section::Functions)?;
        for entry in entries.as_chunks::<FUNCTION_BYTES>().0 {
            let next = |at: usize, end: &mut usize, of: Section| {
                let (start, len) = (read_word(entry, at), read_word(entry, at + 4));
                let limit = self.len(of);
                if start != *end || len > limit - start {
                    return corrupt(format!("a function is out of place in `{}`", of.name()));
                }
                *end = start + len;
                Ok(start..start + len)
            };
            let code = next(0, &mut code_end, Section::Code)?;
            let positions = next(8, &mut positions_end, Section::Positions)?;
            let instructions = read_word(entry, 16);
            if instructions > code.len() {
                return corrupt("a function has more instructions than bytes");
            }
            places.push(FunctionPlace {
                code,
                positions,
                instructions,
            });
        }
        let is_whole =
            code_end == self.len(Section::Code) && positions_end == self.len(Section::Positions);
        if is_whole {
            Ok(places)
        } else {
            corrupt("code that no function has")
        }
    }

    /// The parts of the file by name, with their sizes in bytes.
    pub(super) fn parts(&self) -> Vec<(&'static str, u64)> {
        let sizes = Section::ALL.map(|section| (section.name(), self.len(section) as u64));
        let sections: u64 = sizes.iter().map(|(_, bytes)| bytes).sum();
        let mut parts = vec![("header", self.file.len() as u64 - sections)];
        parts.extend(sizes);
        parts
    }
}
