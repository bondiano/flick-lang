//! Where the bytes of a prepared image are.

use std::borrow::Cow;
use std::fmt;
#[cfg(any(unix, windows))]
use std::fs::File;
#[cfg(windows)]
use std::io::ErrorKind;
#[cfg(any(unix, windows))]
use std::io::Result as IoResult;
use std::ops::Range;
#[cfg(unix)]
use std::os::unix::fs::FileExt as _;
#[cfg(windows)]
use std::os::windows::fs::FileExt as _;
use std::panic::{RefUnwindSafe, UnwindSafe};
#[cfg(any(unix, windows))]
use std::path::Path;
use std::sync::Arc;

use crate::image::ImageError;

/// The bytes of an image that a program may read again while it runs. They must
/// stay what they are for as long: a source that cannot promise that gives a
/// copy of the bytes, and the reader compares it with what it read first.
pub trait ImageSource: fmt::Debug + Send + Sync + UnwindSafe + RefUnwindSafe {
    /// How many bytes the image has.
    fn len(&self) -> usize;

    /// The bytes `at`, which lie inside the image.
    ///
    /// # Errors
    /// When they are not there any more.
    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError>;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl ImageSource for [u8] {
    fn len(&self) -> usize {
        <[u8]>::len(self)
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        Ok(Cow::Borrowed(&self[at]))
    }
}

impl<S: ImageSource + ?Sized> ImageSource for &S {
    fn len(&self) -> usize {
        (**self).len()
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        (**self).read(at)
    }
}

impl<S: ImageSource + ?Sized> ImageSource for Arc<S> {
    fn len(&self) -> usize {
        (**self).len()
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        (**self).read(at)
    }
}

/// An image in an open file. A file renamed over it changes nothing; one that
/// is written in place does, and the reader finds that.
#[cfg(any(unix, windows))]
#[derive(Debug)]
pub struct ImageFile {
    file: File,
    len: usize,
}

#[cfg(any(unix, windows))]
impl ImageFile {
    /// # Errors
    /// When there is no file at `path` or it cannot be read.
    pub fn open(path: &Path) -> IoResult<Self> {
        let file = File::open(path)?;
        let len = usize::try_from(file.metadata()?.len()).unwrap_or(usize::MAX);
        Ok(Self { file, len })
    }

    #[cfg(unix)]
    fn read_exact(&self, bytes: &mut [u8], at: u64) -> IoResult<()> {
        self.file.read_exact_at(bytes, at)
    }

    #[cfg(windows)]
    fn read_exact(&self, mut bytes: &mut [u8], mut at: u64) -> IoResult<()> {
        while !bytes.is_empty() {
            let n = self.file.seek_read(bytes, at)?;
            if n == 0 {
                return Err(ErrorKind::UnexpectedEof.into());
            }
            bytes = &mut bytes[n..];
            at += n as u64;
        }
        Ok(())
    }
}

#[cfg(any(unix, windows))]
impl ImageSource for ImageFile {
    fn len(&self) -> usize {
        self.len
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        let mut bytes = vec![0; at.len()];
        self.read_exact(&mut bytes, at.start as u64)
            .map_err(|err| ImageError::Truncated(err.to_string()))?;
        Ok(Cow::Owned(bytes))
    }
}
