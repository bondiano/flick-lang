//! The program of a build as the checker of IR rewrites reads it.

use std::collections::BTreeMap;

use flick_ir::{Module, Program};

use super::{Compilation, SidecarMetadataMode, SidecarOptions};
use crate::ir::builtins::builtin_bundle_of;
use crate::ir::identity::{
    PackageOrigins, SidecarError, builtin_provenance, close_modules, interfaces_hash,
};
use crate::ir::lang_types;
use crate::ir::region::Source;
use crate::ir::region::certified::{Accepted, Certified, Denied, Terms};
use crate::source::SourceMap;

impl Compilation {
    /// Whether the modules `written` may stand for `given`, the program of this
    /// compilation as a plugin got it in the bytes `input`: the modules of the
    /// project, without the library.
    ///
    /// # Errors
    ///
    /// As [`Source::accept`]. Then the program stays as it is.
    pub fn accept(
        &self,
        (given, input): (&Program, &[u8]),
        (result, written): (&Certified, &[Module]),
        terms: &Terms,
    ) -> Result<Accepted, Denied> {
        self.with_source(given, |source| {
            source.accept((&given.modules, input), (result, written), terms)
        })?
    }

    /// What `ask` finds in `given`, the modules of the project, with the library
    /// and the addresses of the code of both.
    ///
    /// shortcut: this closes the code of the whole library, close what the
    /// changes reach when a build with such a plugin has to be fast
    ///
    /// # Errors
    ///
    /// When the program has no addresses.
    pub fn with_source<T>(
        &self,
        given: &Program,
        ask: impl FnOnce(&Source<'_>) -> T,
    ) -> Result<T, Denied> {
        let unnamed = |why: SidecarError| Denied::Addresses(why.to_string());
        // the names are for this build alone, and the code says which one it is
        let mut origins = PackageOrigins::new("build").unwrap_or_default();
        for (library, _) in &self.libraries {
            origins.try_add_dependency(library, library);
        }
        let options = SidecarOptions::new().with_metadata_mode(SidecarMetadataMode::Omit);
        let sidecar = self
            .materialize_sidecar(given, &SourceMap::default(), &origins, &options)
            .map_err(unnamed)?;
        let interfaces = interfaces_hash(&sidecar.contracts.modules)
            .map_err(|why| Denied::Addresses(why.to_string()))?;
        let library = builtin_bundle_of(false);
        let modules: Vec<Module> = (0..library.modules.len())
            .map(|at| library.module_for(at, self.native_overrides.as_ref()))
            .chain(given.modules.iter().cloned())
            .collect();
        let provenance: BTreeMap<_, _> = (builtin_provenance().into_iter())
            .chain(sidecar.provenance)
            .collect();
        let closed = close_modules(&modules, &provenance);
        let lang = lang_types();
        Ok(ask(&Source {
            modules: &modules,
            provenance: &provenance,
            closed: &closed,
            interfaces,
            lang: &lang,
        }))
    }
}
