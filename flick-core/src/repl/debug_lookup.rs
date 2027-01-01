//! What a REPL debugger asks of the session: the module of a function in
//! scope and the file a loaded module was read from.

use super::Session;
use super::render::Space;
use crate::iface::{Interface, Namespace};
use crate::source::FileId;

/// A run of a phrase module's text copied from its phrase: (module
/// offset, input offset, length).
pub type CopiedRun = (u32, u32, u32);

/// A source file as a debugger sees it.
pub struct DebugSource<'a> {
    pub file: u32,
    pub path: &'a str,
    /// Byte offsets where its lines start, which a debugger steps by.
    pub starts: &'a [u32],
    /// For a phrase's module, the file of the phrase it was generated from
    /// and the runs of its text copied from there: a debugger shows places
    /// in the phrase.
    pub input: Option<(u32, &'a [CopiedRun])>,
}

impl Session {
    /// The module that defines the value `name` refers to in the session: a
    /// phrase or an import, or else the focused module.
    #[must_use]
    pub fn value_module(&self, name: &str) -> Option<String> {
        let named = |interface: &Interface| {
            let export = interface.find(Namespace::Value, name)?;
            Some(export.entity.module.clone())
        };
        let written = (self.scope.names).get(&(Space::Value, name.to_owned()));
        written
            .and_then(|(_, source)| named(self.find_module_interface(source)?))
            .or_else(|| {
                let focused = self.active_module.as_ref()?;
                named(&self.loaded_modules.get(focused)?.private_view)
            })
    }

    /// The loaded module read from a file whose path ends with `path`: its
    /// name, file id and line starts.
    #[must_use]
    pub fn loaded_source(&self, path: &str) -> Option<(String, u32, Vec<u32>)> {
        let module = self
            .loaded_modules
            .values()
            .find(|module| module.path.ends_with(path))?;
        let file = self.sources.get(module.file);
        Some((
            module.name.clone(),
            module.file.index(),
            file.line_starts().to_vec(),
        ))
    }

    /// Every source file as a debugger sees it.
    pub fn debug_sources(&self) -> impl Iterator<Item = DebugSource<'_>> {
        (self.sources.files().enumerate()).map(|(index, file)| {
            let id = FileId::new(u32::try_from(index).unwrap_or(u32::MAX));
            let input = (self.module_layouts.get(&id))
                .map(|(input, layout)| (input.index(), layout.runs()));
            DebugSource {
                file: id.index(),
                path: &file.path,
                starts: file.line_starts(),
                input,
            }
        })
    }
}
