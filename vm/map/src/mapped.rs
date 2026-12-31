//! The audited `unsafe` boundary of `flick-vm-map`.
//!
//! # Invariant
//!
//! [`MappedFile::map`] is a mapping of the first `map.len()` bytes of `file`, for
//! as long as the value lives. Its bytes can change at any time, so no reference
//! to them is made: [`MappedFile::copy`] is the only access and reads through a
//! raw pointer, inside the bounds of the mapping.

#![allow(unsafe_code)]

use std::fs::{File, OpenOptions};
use std::io::{Error, ErrorKind, Result};
use std::ops::Range;
use std::path::Path;
use std::ptr;

use memmap2::{Mmap, MmapOptions};

/// A file in the address space of the process, for reading.
#[derive(Debug)]
pub struct MappedFile {
    file: File,
    map: Mmap,
}

impl MappedFile {
    /// Maps the file at `path`, which has to be read-only. On Windows no other
    /// program can write or remove it as long as it is mapped.
    ///
    /// # Errors
    /// When the file cannot be read or mapped, or when somebody may write it.
    pub fn open(path: &Path) -> Result<Self> {
        let mut options = OpenOptions::new();
        options.read(true);
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt as _;
            const FILE_SHARE_READ: u32 = 1;
            options.share_mode(FILE_SHARE_READ);
        }
        let file = options.open(path)?;
        let about = file.metadata()?;
        if !about.is_file() || !about.permissions().readonly() {
            let why = "a mapped file has to be read-only, so that nobody changes it while it is \
                       in use";
            return Err(Error::new(ErrorKind::PermissionDenied, why));
        }
        // SAFETY: the mapping is read-only, and the invariant above says that
        // nothing takes its bytes for constant.
        let map = unsafe { MmapOptions::new().map(&file)? };
        Ok(Self { file, map })
    }

    /// How many bytes are mapped.
    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// A copy of the bytes `at`.
    ///
    /// # Errors
    /// When the file has become shorter than it was, or `at` is outside it.
    pub fn copy(&self, at: Range<usize>) -> Result<Vec<u8>> {
        let is_shorter = self.file.metadata()?.len() < self.len() as u64;
        if is_shorter || at.start > at.end || at.end > self.len() {
            let why = "the mapped file does not have these bytes";
            return Err(Error::new(ErrorKind::UnexpectedEof, why));
        }
        let mut copy = Vec::with_capacity(at.len());
        // SAFETY: `at` is inside the mapping, `copy` has room for as many bytes
        // and is a block of its own, and any byte is a `u8`.
        unsafe {
            let from = self.map.as_ptr().add(at.start);
            ptr::copy_nonoverlapping(from, copy.as_mut_ptr(), at.len());
            copy.set_len(at.len());
        }
        Ok(copy)
    }
}
