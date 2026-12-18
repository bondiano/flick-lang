//! `Bytes` in a plugin's memory: the VM holds a view of a buffer the plugin
//! keeps and passes the buffer to calls without copying it. A view is
//! read-only to the program: only bytes nothing else holds move to a
//! plugin, which may then change them, so the program never sees bytes
//! change after it passed them.

use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};

use serde::{Deserialize, Serialize};

use crate::heap::Error;
use crate::plugins_abi::HostBound;

/// A buffer of a plugin, the WIT record `buffer`: `handle` names it to the
/// plugin, `len` counts its bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Buffer {
    pub handle: u32,
    pub len: u32,
}

impl Buffer {
    #[must_use]
    pub const fn len(self) -> usize {
        self.len as usize
    }

    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// The buffers of one loaded plugin.
pub trait BufferHost: HostBound {
    /// A new buffer of the plugin holding a copy of `bytes`, which the VM
    /// owns.
    ///
    /// # Errors
    /// When the plugin fails or traps.
    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, Error>;

    /// The bytes of a buffer the VM owns, which ends it.
    ///
    /// # Errors
    /// When the plugin fails or traps.
    fn take(&self, buffer: Buffer) -> Result<Vec<u8>, Error>;

    /// Ends a buffer the VM no longer holds, at the plugin's next call.
    fn discard(&self, handle: u32);
}

/// A buffer the VM owns, as one of its `Bytes`: ended when the view drops,
/// unless it moved back to the plugin or the VM took its bytes.
pub struct BufferView {
    host: Arc<dyn BufferHost>,
    buffer: Buffer,
    held: AtomicBool,
    /// The bytes, once the VM has them: those it adopted, or took.
    bytes: OnceLock<Vec<u8>>,
}

impl fmt::Debug for BufferView {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BufferView")
            .field("buffer", &self.buffer)
            .field("held", &self.held.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

impl BufferView {
    /// A view of `buffer`, a result of a call into `host`.
    #[must_use]
    pub fn new(host: Arc<dyn BufferHost>, buffer: Buffer) -> Self {
        Self {
            host,
            buffer,
            held: AtomicBool::new(true),
            bytes: OnceLock::new(),
        }
    }

    /// A view of `buffer`, which `host` adopted from `bytes`, the VM's
    /// copy, which it keeps to read.
    #[must_use]
    pub fn adopted(host: Arc<dyn BufferHost>, buffer: Buffer, bytes: Vec<u8>) -> Self {
        let view = Self::new(host, buffer);
        let _ = view.bytes.set(bytes);
        view
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.buffer.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.buffer.is_empty()
    }

    /// Whether this view is of a buffer of `host`.
    #[must_use]
    pub fn is_of(&self, host: &Arc<dyn BufferHost>) -> bool {
        Arc::as_ptr(&self.host).cast::<()>() == Arc::as_ptr(host).cast::<()>()
    }

    /// The buffer, while its plugin holds it.
    #[must_use]
    pub fn buffer(&self) -> Option<Buffer> {
        self.held.load(Ordering::Relaxed).then_some(self.buffer)
    }

    /// Gives the buffer back to its plugin, which now owns it.
    pub fn move_to_plugin(&self) {
        self.held.store(false, Ordering::Relaxed);
    }

    /// The bytes, taken out of the plugin the first time.
    ///
    /// # Errors
    /// When the plugin fails to give them.
    pub fn bytes(&self) -> Result<&[u8], Error> {
        if let Some(bytes) = self.bytes.get() {
            return Ok(bytes);
        }
        if !self.held.swap(false, Ordering::Relaxed) {
            return Err(Error::Plugin(
                "the bytes of a buffer moved back to its plugin".to_owned(),
            ));
        }
        let taken = self.host.take(self.buffer)?;
        Ok(self.bytes.get_or_init(|| taken))
    }

    /// The bytes, moved out of the view without a copy, so a buffer lent
    /// out of it stays where it is.
    ///
    /// # Errors
    /// When the plugin fails to give them.
    pub fn take_bytes(&mut self) -> Result<Vec<u8>, Error> {
        self.bytes()?;
        Ok(self.bytes.take().unwrap_or_default())
    }
}

impl Drop for BufferView {
    fn drop(&mut self) {
        if *self.held.get_mut() {
            self.host.discard(self.buffer.handle);
        }
    }
}

/// The bytes of a `Bytes` value of the Engine: its own, or a view of a
/// plugin's buffer.
#[derive(Debug)]
pub enum ByteBuf {
    Owned(Vec<u8>),
    View(Box<BufferView>),
}

impl ByteBuf {
    #[must_use]
    pub fn len(&self) -> usize {
        match self {
            Self::Owned(bytes) => bytes.len(),
            Self::View(view) => view.len(),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The bytes; a view's are taken out of its plugin the first time.
    ///
    /// # Errors
    /// When the plugin fails to give them.
    pub fn bytes(&self) -> Result<&[u8], Error> {
        match self {
            Self::Owned(bytes) => Ok(bytes),
            Self::View(view) => view.bytes(),
        }
    }
}

impl From<Vec<u8>> for ByteBuf {
    fn from(bytes: Vec<u8>) -> Self {
        Self::Owned(bytes)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use super::*;

    /// A plugin's buffers in a table, as the guest glue keeps them.
    #[derive(Default)]
    struct Table {
        buffers: Mutex<Vec<Option<Vec<u8>>>>,
        discarded: Mutex<Vec<u32>>,
    }

    impl BufferHost for Table {
        fn adopt(&self, bytes: &[u8]) -> Result<Buffer, Error> {
            let mut buffers = self.buffers.lock().expect("table");
            buffers.push(Some(bytes.to_vec()));
            Ok(Buffer {
                handle: u32::try_from(buffers.len() - 1).expect("few"),
                len: u32::try_from(bytes.len()).expect("small"),
            })
        }

        fn take(&self, buffer: Buffer) -> Result<Vec<u8>, Error> {
            let mut buffers = self.buffers.lock().expect("table");
            buffers[buffer.handle as usize]
                .take()
                .ok_or_else(|| Error::Plugin("taken twice".to_owned()))
        }

        fn discard(&self, handle: u32) {
            self.discarded.lock().expect("table").push(handle);
        }
    }

    #[test]
    fn a_view_takes_its_bytes_once_and_ends_its_buffer_when_dropped() {
        let table = Arc::new(Table::default());
        let host: Arc<dyn BufferHost> = table.clone();
        let made = host.adopt(b"abc").expect("adopts");
        let view = BufferView::new(Arc::clone(&host), made);
        assert!(view.is_of(&host));
        assert_eq!(view.bytes().expect("taken"), b"abc");
        // taken: the plugin holds nothing, and a second read is the VM's
        assert_eq!(view.buffer(), None);
        assert_eq!(view.bytes().expect("kept"), b"abc");
        drop(view);
        assert!(table.discarded.lock().expect("table").is_empty());

        let kept = host.adopt(b"de").expect("adopts");
        let view = BufferView::adopted(Arc::clone(&host), kept, b"de".to_vec());
        assert_eq!(view.bytes().expect("the VM's copy"), b"de");
        assert_eq!(view.buffer(), Some(kept));
        drop(view);
        assert_eq!(*table.discarded.lock().expect("table"), [kept.handle]);

        let moved = BufferView::new(Arc::clone(&host), host.adopt(b"f").expect("adopts"));
        moved.move_to_plugin();
        assert!(moved.bytes().is_err());
        drop(moved);
        assert_eq!(table.discarded.lock().expect("table").len(), 1);
        let other: Arc<dyn BufferHost> = Arc::new(Table::default());
        let view = BufferView::new(host, kept);
        assert!(!view.is_of(&other));
        view.move_to_plugin();
    }
}
