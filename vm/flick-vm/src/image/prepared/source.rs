//! Where the bytes of a prepared image are.

use std::borrow::Cow;
use std::fmt;
use std::ops::Range;
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::sync::Arc;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_map::MappedFile;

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

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl ImageSource for MappedFile {
    fn len(&self) -> usize {
        self.len()
    }

    fn read(&self, at: Range<usize>) -> Result<Cow<'_, [u8]>, ImageError> {
        self.copy(at)
            .map(Cow::Owned)
            .map_err(|err| ImageError::Truncated(err.to_string()))
    }
}
