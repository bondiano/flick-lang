//! `.fvm` image save and atomic config-preserving load on [`ReplHost`].

use std::collections::BTreeMap;

use flick_core::iface::Interface;
use flick_core::ir::memory::Name;

use crate::image::{ImageError, LoadReport};
use crate::sandbox::verify_image_bytes;

use super::ReplHost;

/// Summary recorded by [`ReplHost::save_repl_image`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SaveSummary {
    /// Number of modules saved into the `.fvm` image.
    pub module_count: usize,
    /// Formatted descriptions (`Module.name (kind)`) of unserializable host
    /// handles skipped during lossy REPL save.
    pub skipped_host_resources: Vec<String>,
}

/// Output returned by [`ReplHost::save_repl_image`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavedReplImage {
    /// Self-framing encoded `.fvm` image bytes.
    pub bytes: Vec<u8>,
    /// Module count and skipped host-resource descriptions.
    pub summary: SaveSummary,
}

/// Report returned by [`ReplHost::load_image_into_current`] when linking an
/// image directly into the live session.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadedImageInfo {
    pub report: LoadReport,
    pub entry: Option<Name>,
    pub root_layer: Option<Name>,
}

/// Report returned by [`ReplHost::load_repl_image`] and
/// [`ReplHost::load_repl_image_with`] after atomically swapping in a fresh
/// configured session.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadedReplImage {
    pub report: LoadReport,
    pub repl_meta: Option<Vec<u8>>,
    pub dropped_breakpoints: usize,
}

impl ReplHost {
    /// Snapshots the live session directly into encoded `.fvm` image bytes.
    pub fn save_image_bytes(&self, entry: Option<Name>) -> Result<Vec<u8>, ImageError> {
        self.session.save_image_bytes(entry)
    }

    /// Verifies, decodes, and links `.fvm` image bytes into the current live
    /// session without replacing it.
    pub fn load_image_into_current(&mut self, bytes: &[u8]) -> Result<LoadedImageInfo, ImageError> {
        let image = verify_image_bytes(bytes)?;
        let entry = image.entry().cloned();
        let root_layer = image.root_layer().cloned();
        let report = self.session.load_image(&image)?;
        Ok(LoadedImageInfo {
            report,
            entry,
            root_layer,
        })
    }

    /// Registers `interfaces`, snapshots the live REPL heap lossily (skipping
    /// unserializable host handles), invokes `build_meta` with the map of
    /// skipped globals to obtain optional opaque `repl_meta` bytes, and
    /// encodes the resulting `.fvm` image.
    pub fn save_repl_image(
        &mut self,
        interfaces: impl IntoIterator<Item = Interface>,
        build_meta: impl FnOnce(&BTreeMap<Name, String>) -> Result<Option<Vec<u8>>, String>,
    ) -> Result<SavedReplImage, String> {
        for iface in interfaces {
            self.session.register_module_interface(iface);
        }
        let (mut image, skipped_globals) = self
            .session
            .save_image_lossy(None)
            .map_err(|err| err.to_string())?;
        let module_count = image.modules().len();
        let skipped_host_resources: Vec<String> = skipped_globals
            .iter()
            .map(|(g, kind)| format!("{}.{} ({kind})", g.module, g.name))
            .collect();

        if let Some(meta_bytes) = build_meta(&skipped_globals)?
            && !meta_bytes.is_empty()
        {
            image = image.with_repl_meta(meta_bytes);
        }
        let bytes = image.encode().map_err(|err| err.to_string())?;
        let summary = SaveSummary {
            module_count,
            skipped_host_resources,
        };
        self.last_save = summary.clone();
        Ok(SavedReplImage { bytes, summary })
    }

    /// Returns the summary from the most recent [`Self::save_repl_image`] call.
    #[must_use]
    pub const fn last_save_summary(&self) -> &SaveSummary {
        &self.last_save
    }

    /// Verifies and atomically loads `.fvm` snapshot bytes into a fresh
    /// [`crate::session::VmSession`] configured from [`Self::config`].
    ///
    /// If verification or linking fails, the existing live session, active
    /// phrase, and breakpoints remain completely untouched. On success, any
    /// previous breakpoints are dropped because the image starts a new session.
    pub fn load_repl_image(&mut self, bytes: &[u8]) -> Result<LoadedReplImage, String> {
        let (loaded, ()) = self.load_repl_image_with(bytes, |_| Ok(()))?;
        Ok(loaded)
    }

    /// Like [`Self::load_repl_image`], running `validate_meta` on the decoded
    /// `repl_meta` slice BEFORE committing the session swap so callers (such
    /// as the CLI rebuilding its type-checker session) fail atomically without
    /// modifying the live VM.
    pub fn load_repl_image_with<T>(
        &mut self,
        bytes: &[u8],
        validate_meta: impl FnOnce(Option<&[u8]>) -> Result<T, String>,
    ) -> Result<(LoadedReplImage, T), String> {
        let image = verify_image_bytes(bytes).map_err(|err| err.to_string())?;
        let mut fresh = self.fresh_session();
        let report = fresh.load_image(&image).map_err(|err| err.to_string())?;
        let extra = validate_meta(image.repl_meta())?;
        let repl_meta = image.repl_meta().map(<[u8]>::to_vec);

        self.active = None;
        let _ = self.session.shutdown();
        self.session = fresh;
        let dropped_breakpoints = self.debugger.clear_all();

        Ok((
            LoadedReplImage {
                report,
                repl_meta,
                dropped_breakpoints,
            },
            extra,
        ))
    }
}
