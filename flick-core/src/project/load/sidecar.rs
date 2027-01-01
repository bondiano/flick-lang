//! Layer-4 materializer bridging checked [`Compilation`] / [`Compiled`] outputs to an
//! untouched portable [`flick_ir::Program`] paired with a versioned [`SemanticSidecar`].
//!
//! Keeps [`crate::ir::identity`] in layer 3 free of `crate::project` imports while preserving
//! legacy `Program` wire bytes unchanged.

use std::collections::BTreeMap;
use std::path::Path;

use flick_ir::Program;

use super::{Compilation, Compiled};
use crate::ir;
use crate::ir::identity::{
    ClosedCode, ModuleIdentity, ModuleMetadataInput, PackageOrigins, SemanticSidecar, SidecarError,
    SidecarModuleInput, SourceHash, SourceMetadata, SourceMetadataKey, TextObservation,
    build_sidecar, builtin_provenance, close_program_with_sidecar,
};
use crate::project::module_path;
use crate::source::SourceMap;

/// Controls whether separately keyed [`SourceMetadata`] is materialized in a [`SemanticSidecar`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SidecarMetadataMode {
    /// Extract checkout-independent `SourceMetadata` (spans, docs, expansions) per module.
    #[default]
    Include,
    /// Omit `SourceMetadata`, retaining only the semantic projections (`contracts`, `evidence`, `bodies`).
    Omit,
}

/// Options governing [`Compilation::materialize_sidecar`] and
/// [`Compilation::materialize_program_with_sidecar`].
#[derive(Clone, Debug, Default)]
pub struct SidecarOptions<'a> {
    /// Checkout root stripped from project source paths when deriving `SourceMetadataKey`.
    /// When `None`, logical module paths (`App/Main.fl`) are used so checkout roots never leak.
    pub checkout_root: Option<&'a Path>,
    /// Whether to extract separately keyed `SourceMetadata` alongside semantic projections.
    pub metadata: SidecarMetadataMode,
    /// Optional explicit textual observations keyed by qualified module name.
    pub text_observations: BTreeMap<String, Vec<TextObservation>>,
}

impl<'a> SidecarOptions<'a> {
    /// Default options: include `SourceMetadata` with no checkout root set.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the checkout root used to strip absolute source paths into logical relative paths.
    #[must_use]
    pub const fn with_checkout_root(mut self, root: &'a Path) -> Self {
        self.checkout_root = Some(root);
        self
    }

    /// Selects whether `SourceMetadata` is included or omitted.
    #[must_use]
    pub const fn with_metadata_mode(mut self, mode: SidecarMetadataMode) -> Self {
        self.metadata = mode;
        self
    }

    /// Attaches declared plugin/extension [`TextObservation`] records for `module_name`.
    #[must_use]
    pub fn with_text_observations(
        mut self,
        module_name: impl Into<String>,
        observations: Vec<TextObservation>,
    ) -> Self {
        self.text_observations
            .insert(module_name.into(), observations);
        self
    }
}

impl Compilation {
    /// Materializes an untouched legacy [`Program`] paired with its versioned [`SemanticSidecar`].
    ///
    /// The returned `Program` is built through the exact same `Program::new` path as legacy
    /// callers so its JSON and CBOR bytes remain byte-for-byte identical.
    ///
    /// # Errors
    ///
    /// Returns [`SidecarError`] if module provenance is incomplete or any semantic fact or
    /// source-metadata entry fails canonicalization.
    pub fn materialize_program_with_sidecar(
        &self,
        compiler: &str,
        sources: &SourceMap,
        origins: &PackageOrigins,
        options: &SidecarOptions<'_>,
    ) -> Result<(Program, SemanticSidecar), SidecarError> {
        let modules: Vec<ir::Module> = self.modules.iter().map(|m| (*m.ir).clone()).collect();
        let own: Vec<&str> = self.modules.iter().map(|m| m.name.as_str()).collect();
        let program = Program::new(compiler, modules, ir::lang_items_of(&own), &|f| {
            sources.get(f).path.clone()
        });
        let sidecar = self.materialize_sidecar(&program, sources, origins, options)?;
        Ok((program, sidecar))
    }

    /// Materializes a versioned [`SemanticSidecar`] linked to an already-built [`Program`].
    ///
    /// `program.modules` must correspond to `self.modules` (matching each compiled module by name).
    /// Built-in and standard-library module provenance is merged automatically as fallback when
    /// referenced by checked types, bodies, or dictionary evidence.
    ///
    /// # Errors
    ///
    /// Returns [`SidecarError`] if any compiled module is missing from `program`, provenance is
    /// missing, or canonicalization fails.
    pub fn materialize_sidecar(
        &self,
        program: &Program,
        sources: &SourceMap,
        origins: &PackageOrigins,
        options: &SidecarOptions<'_>,
    ) -> Result<SemanticSidecar, SidecarError> {
        let mut provenance = self.module_provenance(origins);
        if !origins.includes_builtins() {
            for (name, identity) in builtin_provenance() {
                provenance.entry(name).or_insert(identity);
            }
        }

        let program_indices: BTreeMap<&str, u32> = program
            .modules
            .iter()
            .enumerate()
            .map(|(idx, module)| {
                let index = u32::try_from(idx)
                    .map_err(|_| SidecarError::InvalidStructure("module index overflow"))?;
                Ok((module.name.as_str(), index))
            })
            .collect::<Result<_, SidecarError>>()?;

        let mut inputs = Vec::with_capacity(self.modules.len());
        for compiled in &self.modules {
            let Some(&module_index) = program_indices.get(compiled.name.as_str()) else {
                // a program may leave its tests out
                if compiled.test {
                    continue;
                }
                return Err(SidecarError::DanglingModuleRef {
                    module_index: 0,
                    module_name: compiled.name.clone(),
                });
            };
            // Skip anonymous compiler-generated intermediates omitted from provenance.
            if !provenance.contains_key(&compiled.name) {
                continue;
            }
            let metadata = match options.metadata {
                SidecarMetadataMode::Include => {
                    extract_compiled_metadata(self, compiled, sources, &provenance, options)?
                }
                SidecarMetadataMode::Omit => None,
            };
            inputs.push(SidecarModuleInput {
                module_index,
                interface: &compiled.interface,
                declarations: &compiled.declarations,
                metadata,
            });
        }

        build_sidecar(program, &inputs, &provenance)
    }

    /// Condenses the runtime code-reference graph of all compiled modules into deterministic
    /// closed SCC groups using their validated [`SemanticSidecar`] contracts, dictionary
    /// evidence, and logical provenance.
    ///
    /// # Errors
    ///
    /// Returns [`SidecarError`] if provenance is incomplete or semantic canonicalization fails.
    pub fn close_code_groups(&self, origins: &PackageOrigins) -> Result<ClosedCode, SidecarError> {
        let modules: Vec<ir::Module> = self.modules.iter().map(|m| (*m.ir).clone()).collect();
        let own: Vec<&str> = self.modules.iter().map(|m| m.name.as_str()).collect();
        let program = Program::new("flick", modules, ir::lang_items_of(&own), &|_| {
            String::new()
        });
        let sources = SourceMap::default();
        let options = SidecarOptions::new().with_metadata_mode(SidecarMetadataMode::Omit);
        let sidecar = self.materialize_sidecar(&program, &sources, origins, &options)?;
        close_program_with_sidecar(&program, &sidecar)
    }
}

fn extract_compiled_metadata(
    compilation: &Compilation,
    compiled: &Compiled,
    sources: &SourceMap,
    provenance: &BTreeMap<String, ModuleIdentity>,
    options: &SidecarOptions<'_>,
) -> Result<Option<SourceMetadata>, SidecarError> {
    let source_file = sources.get(compiled.file);
    let source_bytes = source_file.text.as_bytes();
    let key = derive_metadata_key(compilation, compiled, source_bytes, options.checkout_root)?;
    let observations = options
        .text_observations
        .get(&compiled.name)
        .cloned()
        .unwrap_or_default();
    let metadata = SourceMetadata::extract(ModuleMetadataInput {
        key,
        file: compiled.file,
        source_file,
        module: &compiled.ir,
        interface: &compiled.interface,
        provenance,
        expansion: compiled.expansion.as_deref(),
        text_observations: observations,
    })?;
    Ok(Some(metadata))
}

fn derive_metadata_key(
    compilation: &Compilation,
    compiled: &Compiled,
    source_bytes: &[u8],
    checkout_root: Option<&Path>,
) -> Result<SourceMetadataKey, SidecarError> {
    if let Some((pkg, lib_dir)) = compilation.library_of(&compiled.name)
        && let Ok(rel) = compiled.path.strip_prefix(lib_dir)
        && let Some(rel_str) = rel.to_str()
    {
        let logical = format!("{pkg}/{}", rel_str.replace('\\', "/"));
        if let Ok(key) = SourceMetadataKey::new(logical, SourceHash::from_payload(source_bytes)) {
            return Ok(key);
        }
    }
    if let Some(root) = checkout_root
        && let Ok(key) = SourceMetadataKey::from_checkout_path(root, &compiled.path, source_bytes)
    {
        return Ok(key);
    }
    let fallback = module_path(&compiled.name)
        .to_string_lossy()
        .replace('\\', "/");
    Ok(SourceMetadataKey::new(
        fallback,
        SourceHash::from_payload(source_bytes),
    )?)
}
