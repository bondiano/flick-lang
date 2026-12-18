//! The buffers of one loaded plugin, as the VM's `Bytes` reach them: each
//! adopted or taken one is a copy, counted here; ended ones wait for the
//! plugin's next call, as a view may drop at any time.

use std::mem;
use std::sync::{Arc, Mutex, PoisonError};

use flick_vm_core::plugins_buffers::{Buffer, BufferHost};

use super::{CopyCounter, PluginHost};
use crate::reference::Error;

pub(crate) struct PluginBuffers {
    plugin: String,
    host: Arc<dyn PluginHost>,
    pub(crate) copies: CopyCounter,
    discarded: Mutex<Vec<u32>>,
}

impl PluginBuffers {
    pub(crate) fn new(plugin: String, host: Arc<dyn PluginHost>) -> Self {
        Self {
            plugin,
            host,
            copies: CopyCounter::default(),
            discarded: Mutex::default(),
        }
    }

    /// Ends the buffers the VM dropped since the plugin's last call.
    pub(crate) fn release_discarded(&self) -> Result<(), Error> {
        let handles = mem::take(
            &mut *self
                .discarded
                .lock()
                .unwrap_or_else(PoisonError::into_inner),
        );
        if handles.is_empty() {
            return Ok(());
        }
        self.host
            .release(&handles)
            .map_err(|reason| self.failed("release", &reason))
    }

    fn failed(&self, call: &str, reason: &str) -> Error {
        Error::Plugin(format!("`{}`: `{call}` failed: {reason}", self.plugin))
    }
}

impl BufferHost for PluginBuffers {
    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, Error> {
        self.release_discarded()?;
        let buffer = self
            .host
            .adopt(bytes)
            .map_err(|reason| self.failed("adopt", &reason))?;
        // the canonical ABI's copy into the plugin's memory
        self.copies.add(1, bytes.len());
        if buffer.len() == bytes.len() {
            Ok(buffer)
        } else {
            Err(self.failed("adopt", "it kept another length"))
        }
    }

    fn take(&self, buffer: Buffer) -> Result<Vec<u8>, Error> {
        let bytes = self
            .host
            .take(buffer.handle)
            .map_err(|reason| self.failed("take", &reason))?;
        // the canonical ABI's copy out of the plugin's memory
        self.copies.add(1, bytes.len());
        if bytes.len() == buffer.len() {
            Ok(bytes)
        } else {
            Err(self.failed("take", "it gave another length"))
        }
    }

    fn discard(&self, handle: u32) {
        self.discarded
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(handle);
    }
}
