//! A local store in front of an explicitly configured remote one (RFC
//! §21.1, D24). A read tries the local host first. A local miss asks the
//! remote, checks its answer against the requested address and only then
//! keeps it locally, so damaged, partial or misdirected bytes never land
//! there. A put stays local, and reaches the remote only for the kinds the
//! sharing policy lists: no other address leaves the machine.
//!
//! A remote reports a refusal of one object as
//! [`PermissionDenied`](io::ErrorKind::PermissionDenied) or
//! [`InvalidData`](io::ErrorKind::InvalidData): that object misses. Any other
//! failure means the remote cannot be reached; the host asks it nothing more,
//! and compilation goes on from local inputs.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};

use tracing::debug;

use super::action::ActionHost;
use super::address::{ActionKey, SemanticRef};
use super::store::{ContentId, StoreHost, verify};

/// A local host in front of an optional remote one.
#[derive(Debug)]
pub struct LayeredHost<L, R> {
    local: L,
    remote: Option<R>,
    upload: Vec<String>,
    off: AtomicBool,
}

impl<L: StoreHost, R: StoreHost> LayeredHost<L, R> {
    /// `local` in front of `remote`, which receives the puts of the kinds
    /// `upload` names, as [`ContentId::kind`] does.
    pub const fn new(local: L, remote: Option<R>, upload: Vec<String>) -> Self {
        Self {
            local,
            remote,
            upload,
            off: AtomicBool::new(false),
        }
    }

    /// The local host.
    pub const fn local(&self) -> &L {
        &self.local
    }

    /// The remote, until it fails to answer.
    fn remote(&self) -> Option<&R> {
        self.remote
            .as_ref()
            .filter(|_| !self.off.load(Ordering::Relaxed))
    }

    /// The remote's answer for `id`, or `None` after a refusal or a failure,
    /// which also turns the remote off.
    fn answer<T>(&self, id: ContentId, answer: io::Result<T>) -> Option<T> {
        let error = match answer {
            Ok(value) => return Some(value),
            Err(error) => error,
        };
        match error.kind() {
            io::ErrorKind::PermissionDenied | io::ErrorKind::InvalidData => {
                debug!(remote = %format_args!("{}: refused: {error}", SemanticRef::from(id)));
            }
            _ => {
                self.off.store(true, Ordering::Relaxed);
                debug!(remote = %format_args!("unreachable: {error}; asked nothing more"));
            }
        }
        None
    }
}

impl<L: StoreHost, R: StoreHost> StoreHost for LayeredHost<L, R> {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        if self.local.contains(id)? {
            return Ok(true);
        }
        let remote = self.remote().map(|remote| remote.contains(id));
        Ok(remote.and_then(|answer| self.answer(id, answer)) == Some(true))
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        if let Some(bytes) = self.local.read(id)? {
            return Ok(Some(bytes));
        }
        let remote = self.remote().map(|remote| remote.read(id));
        let Some(bytes) = remote.and_then(|answer| self.answer(id, answer)).flatten() else {
            return Ok(None);
        };
        if let Err(mismatch) = verify(id, &bytes) {
            debug!(rejected = %format_args!("remote object {}: {mismatch}", SemanticRef::from(id)));
            return Ok(None);
        }
        // a local store that cannot keep the object still serves it
        let _ = self.local.write(id, &bytes);
        Ok(Some(bytes))
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        self.local.write(id, bytes)?;
        if self.upload.iter().any(|kind| kind == id.kind())
            && verify(id, bytes).is_ok()
            && let Some(remote) = self.remote()
            && self.answer(id, remote.contains(id)) == Some(false)
        {
            self.answer(id, remote.write(id, bytes));
        }
        Ok(())
    }

    fn quarantine(&self, id: ContentId, bad: &[u8]) -> io::Result<()> {
        // only local bytes reach a reader unverified
        self.local.quarantine(id, bad)
    }
}

/// Records stay local: a remote action mapping needs trust evidence first.
impl<L: ActionHost, R> ActionHost for LayeredHost<L, R> {
    fn read_action(&self, action: ActionKey) -> io::Result<Option<Vec<u8>>> {
        self.local.read_action(action)
    }

    fn write_action(&self, action: ActionKey, record: &[u8]) -> io::Result<()> {
        self.local.write_action(action, record)
    }
}
