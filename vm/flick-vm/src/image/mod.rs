//! Self-framing binary VM images (`.fvm`), per-module save/load, and live
//! module unloading.
//!
//! A [`VmImage`] captures a selected set of modules (or an entire live
//! [`crate::session::VmSession`]): closed type interfaces, memory-IR slices,
//! optional Engine prepared bytecode metadata, global table entries, and a
//! sharing- and cycle-preserving snapshot of heap values reachable from those
//! globals.

pub(crate) mod format;
pub(crate) use flick_vm_core::heap_snap;
pub(crate) use flick_vm_core::heap_snap as heap_types;
mod load;
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
mod plugins;
mod prepared;
mod save;
mod services;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_hamt;
#[cfg(test)]
mod tests_modules;
#[cfg(test)]
mod tests_requirements;
mod tier_run;
mod unload;

use std::collections::BTreeMap;
use std::{error, fmt};

use flick_core::iface::{IFACE_VERSION, Interface};
use flick_core::ir::memory::{CodeId, Name, Program};
#[cfg(not(target_arch = "wasm32"))]
use flick_core::types::Type;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

pub use flick_vm_core::arena_block::static_area_bytes;
pub use format::{IMAGE_FORMAT_VERSION, IMAGE_MAGIC, Parts, image_parts};
#[cfg(not(target_arch = "wasm32"))]
pub use load::execute_sandboxed_image_main_with_sink_measured;
pub use load::{
    LoadReport, execute_image_main_with_args, execute_image_main_with_sink, execute_image_program,
    execute_sandboxed_image_main_with_sink, load_image_into_session,
};
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
pub use plugins::{
    execute_sandboxed_image_main_engine_with_plugins,
    execute_sandboxed_image_main_native_with_plugins, execute_sandboxed_image_main_with_plugins,
    link_image_plugins, load_image_plugins,
};
#[cfg(any(unix, windows))]
pub use prepared::ImageFile;
pub use prepared::{ImageSource, PREPARED_MAGIC, PreparedImage};
pub(crate) use save::prepare_counted;
pub use save::{
    SaveSelection, build_static_image, save_session_image, save_session_image_lossy,
    save_session_modules,
};
pub use tier_run::{
    execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    execute_prepared_image, execute_prepared_image_measured,
    execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_engine_with_sink_measured,
    execute_sandboxed_image_main_native_with_sink,
    execute_sandboxed_image_main_native_with_sink_measured,
};
pub use unload::{
    HeapInventory, UnloadReport, reclaim_unloaded, session_heap_inventory, unload_module,
};

use heap_types::HeapSnapshot;

use crate::sandbox::SandboxError;

/// Exact 32-byte SHA-256 digest used for compiler and memory-IR compatibility checks.
pub type ImageHash = [u8; 32];

/// Computes the exact compiler compatibility hash for this build.
///
/// Images built by a different compiler version, interface schema, or image
/// format version fail to load without attempting migration.
///
/// **Note**: This hash check is a *compatibility* check only, NOT a security
/// boundary. Untrusted images are validated by [`crate::sandbox::verify_image`]
/// and [`crate::sandbox::verify_bytecode`] before loading or execution.
#[must_use]
pub fn compiler_hash() -> ImageHash {
    let mut hasher = Sha256::new();
    hasher.update(b"flick-vm-compiler-v1\0");
    hasher.update(flick_core::VERSION.as_bytes());
    hasher.update(b"\0");
    hasher.update(IFACE_VERSION.to_le_bytes());
    hasher.update(IMAGE_FORMAT_VERSION.to_le_bytes());
    if let Some(rev) = option_env!("FLICK_COMPILER_REV") {
        hasher.update(rev.as_bytes());
    }
    hasher.finalize().into()
}

/// Computes the exact memory-IR and heap-snapshot schema hash for this build.
#[must_use]
pub fn memory_ir_hash() -> ImageHash {
    let mut hasher = Sha256::new();
    hasher.update(b"flick-vm-memory-ir-v1\0");
    // Schema tags for memory-IR operations, intrinsics, value reps, and heap snapshot v1.
    hasher.update(
        b"memory-ir:Program(functions,globals,op_spans,op_evidence,c_structs,sole_tags,no_alloc:v1)\0",
    );
    hasher.update(b"ops:Literal,Construct,ConstructWithDicts,Project,Record,Field,Match,Update,Closure,Task,Await,Apply,Call,Within,ReadOwnerEvidence,WithOwnerEvidence,Global,Binary,Not,Neg,Intrinsic,DropReuse,Reuse,ReuseWithDicts,ReuseRecord,BoxAggregate,UnboxBorrow,UnboxConsume,Handle,Perform,ServiceTag,Dictionary,Method,Structure,RecoveryResult,VarMake,VarGet,VarSet,Loop,LoopExit,FunctionBoundary,UnwrapOption,GenerateStrict,GenerateLazy,Yield,SeqOpen,SeqNext,Label,ForeignCall,FieldSlot\0");
    hasher.update(b"heap-snap:v1\0");
    hasher.update(b"host-http:v1\0");
    hasher.update(b"native-c-ffi:v1\0");
    hasher.update(b"hamt:v1\0");
    hasher.update(b"local-array:v1\0");
    hasher.update(b"list-sort-by:v1\0");
    hasher.update(b"list-callback:v1\0");
    hasher.update(b"host-graphics:v4\0");
    hasher.update(IFACE_VERSION.to_le_bytes());
    hasher.finalize().into()
}

/// Formats an [`ImageHash`] as 64 lowercase hexadecimal characters.
#[must_use]
pub fn format_hash(hash: &ImageHash) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(64);
    for byte in hash {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

/// Per-module metadata stored in a [`VmImage`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleRecord {
    pub name: String,
    pub interface: Interface,
    /// Fingerprints of imported external modules checked at load time.
    #[serde(default)]
    pub import_fingerprints: BTreeMap<String, String>,
    /// Closed type schemes of non-exported `foreign` bindings declared in this
    /// module, allowing embedders to validate `from "host"` bindings even when
    /// they stay module-private.
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub foreign_schemes: BTreeMap<String, Type>,
}

/// Optional Engine preparation metadata bundled when the entry is Engine-preparable.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreparedMetadata {
    pub entry: Name,
    /// Stored under the key images were written with before the tiers were
    /// renamed, so the image encoding is unchanged.
    #[serde(rename = "tier1_version")]
    pub engine_version: u32,
    pub functions: usize,
    pub instructions: usize,
    pub fused_compute: usize,
    pub fused_compare_branch: usize,
    pub fused_update_cell: usize,
    pub fused_match_flag: usize,
    pub fused_tail_calls: usize,
    pub memory_ir_digest: ImageHash,
}

/// Global binding entry stored in a [`VmImage`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GlobalEntry {
    pub name: Name,
    pub initializer: CodeId,
    /// Present when the global was already initialized in the saved VM state.
    pub value: Option<heap_types::SnapValue>,
}

/// Manifest section describing the image's entry point, modules, and code ownership.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ImageManifest {
    pub(crate) entry: Option<Name>,
    pub(crate) root_layer: Option<Name>,
    pub(crate) modules: Vec<String>,
    /// Closed interfaces of external modules imported by modules in this image.
    pub(crate) external_imports: BTreeMap<String, Interface>,
    /// Owning module name for each `CodeId` in `program`.
    pub(crate) code_owners: BTreeMap<CodeId, String>,
    /// The bytes each `Static.area` of the program takes for as long as it
    /// runs, `None` for one whose size the compiler could not tell. A plan for
    /// the host: the reservation itself is checked when it is made.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) static_areas: Vec<(Name, Option<u64>)>,
}

/// Compact CBOR byte-string serialization for raw WebAssembly components so a
/// bundled plugin counts as a single CBOR item instead of one integer per byte.
mod raw_bytes {
    use std::fmt;

    use serde::{Deserializer, Serializer, de};

    pub(super) fn serialize<S: Serializer>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(bytes)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Vec<u8>, D::Error> {
        struct Visitor;
        impl de::Visitor<'_> for Visitor {
            type Value = Vec<u8>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a CBOR byte string")
            }
            fn visit_bytes<E: de::Error>(self, v: &[u8]) -> Result<Vec<u8>, E> {
                Ok(v.to_vec())
            }
            fn visit_byte_buf<E: de::Error>(self, v: Vec<u8>) -> Result<Vec<u8>, E> {
                Ok(v)
            }
        }
        deserializer.deserialize_byte_buf(Visitor)
    }
}

/// A `[package] vm-plugin` component bundled into a [`VmImage`] alongside its
/// `vm-plugin.json` pin so standalone `.fvm` and Quickbin runs verify the pin
/// and link the component without reading project files from disk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BundledVmPlugin {
    pub package: String,
    pub pin_json: String,
    #[serde(with = "raw_bytes")]
    pub component_wasm: Vec<u8>,
}

/// Decoded or freshly built VM module image.
#[derive(Debug, Clone)]
pub struct VmImage {
    pub(crate) compiler_hash: ImageHash,
    pub(crate) memory_ir_hash: ImageHash,
    pub(crate) manifest: ImageManifest,
    pub(crate) interfaces: Vec<ModuleRecord>,
    pub(crate) program: Program,
    pub(crate) prepared: Option<PreparedMetadata>,
    pub(crate) globals: Vec<GlobalEntry>,
    pub(crate) heap: HeapSnapshot,
    pub(crate) repl_meta: Option<Vec<u8>>,
    pub(crate) vm_plugins: Vec<BundledVmPlugin>,
}

impl VmImage {
    /// Returns the compiler hash recorded in this image.
    #[must_use]
    pub const fn compiler_hash(&self) -> &ImageHash {
        &self.compiler_hash
    }

    /// Returns the memory-IR hash recorded in this image.
    #[must_use]
    pub const fn memory_ir_hash(&self) -> &ImageHash {
        &self.memory_ir_hash
    }

    /// Returns the optional runnable entry global (e.g. `App.Main.main`).
    #[must_use]
    pub fn entry(&self) -> Option<&Name> {
        self.manifest.entry.as_ref()
    }

    /// Returns the optional root layer global (e.g. `Host.live`).
    #[must_use]
    pub fn root_layer(&self) -> Option<&Name> {
        self.manifest.root_layer.as_ref()
    }

    /// Returns the ordered list of module names contained in this image.
    #[must_use]
    pub fn modules(&self) -> &[String] {
        &self.manifest.modules
    }

    /// Returns the closed module interfaces stored in this image.
    #[must_use]
    pub fn interfaces(&self) -> &[ModuleRecord] {
        &self.interfaces
    }

    /// Returns the memory-IR program slice stored in this image.
    #[must_use]
    pub const fn program(&self) -> &Program {
        &self.program
    }

    /// Returns optional Engine prepared bytecode metadata if present.
    #[must_use]
    pub fn prepared(&self) -> Option<&PreparedMetadata> {
        self.prepared.as_ref()
    }

    /// Returns the `[package] vm-plugin` components bundled into this image.
    #[must_use]
    pub fn vm_plugins(&self) -> &[BundledVmPlugin] {
        &self.vm_plugins
    }

    /// Attaches bundled `[package] vm-plugin` components to this image.
    #[must_use]
    pub fn with_vm_plugins(mut self, plugins: Vec<BundledVmPlugin>) -> Self {
        self.vm_plugins = plugins;
        self
    }

    /// Records what each `Static.area` of the program takes, `None` when unknown.
    #[must_use]
    pub fn with_static_areas(mut self, areas: Vec<(Name, Option<u64>)>) -> Self {
        self.manifest.static_areas = areas;
        self
    }

    /// What each `Static.area` of the program takes, `None` when unknown.
    #[must_use]
    pub fn static_areas(&self) -> &[(Name, Option<u64>)] {
        &self.manifest.static_areas
    }

    /// Returns whether any global in this image carries a snapshotted initial value.
    #[must_use]
    pub fn has_initialized_globals(&self) -> bool {
        self.globals.iter().any(|g| g.value.is_some())
    }

    /// Returns the number of globals in this image carrying a snapshotted initial value.
    #[must_use]
    pub fn initialized_global_count(&self) -> usize {
        self.globals.iter().filter(|g| g.value.is_some()).count()
    }

    /// Serializes this image into its self-framing `FLKM` binary container.
    pub fn encode(&self) -> Result<Vec<u8>, ImageError> {
        format::encode(self)
    }

    /// Decodes and structurally validates a `FLKM` binary image.
    pub fn decode(bytes: &[u8]) -> Result<Self, ImageError> {
        format::decode(bytes)
    }

    /// Returns optional CBOR-encoded REPL session metadata stored in this image.
    #[must_use]
    pub fn repl_meta(&self) -> Option<&[u8]> {
        self.repl_meta.as_deref()
    }

    /// Attaches optional CBOR-encoded REPL session metadata to this image.
    #[must_use]
    pub fn with_repl_meta(mut self, meta: Vec<u8>) -> Self {
        self.repl_meta = Some(meta);
        self
    }

    /// Attaches closed type schemes for non-exported `foreign` bindings from
    /// module declaration interfaces (e.g. `Compiled.declarations`).
    #[cfg(not(target_arch = "wasm32"))]
    pub fn with_declaration_foreign_schemes(
        mut self,
        declarations: &[&Interface],
    ) -> Result<Self, ImageError> {
        save::attach_foreign_schemes(&mut self.interfaces, &self.program, declarations)?;
        Ok(self)
    }

    /// Returns a copy with overridden header hashes (for negative compatibility testing).
    #[must_use]
    pub fn with_hashes(mut self, compiler: ImageHash, memory_ir: ImageHash) -> Self {
        self.compiler_hash = compiler;
        self.memory_ir_hash = memory_ir;
        self
    }

    pub(crate) fn verify_hashes(&self) -> Result<(), ImageError> {
        let expected_compiler = compiler_hash();
        if self.compiler_hash != expected_compiler {
            return Err(ImageError::CompilerHashMismatch {
                expected: expected_compiler,
                found: self.compiler_hash,
            });
        }
        let expected_ir = memory_ir_hash();
        if self.memory_ir_hash != expected_ir {
            return Err(ImageError::MemoryIrHashMismatch {
                expected: expected_ir,
                found: self.memory_ir_hash,
            });
        }
        Ok(())
    }
}

/// Structured errors returned by VM image save, encode, decode, load, and unload operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImageError {
    /// Image bytes ended before the header, section directory, or a section payload completed.
    Truncated(String),
    /// Header magic, format version, section directory, CBOR payload, or graph indices are invalid.
    Corrupt(String),
    /// Image was built by a different compiler revision.
    CompilerHashMismatch {
        expected: ImageHash,
        found: ImageHash,
    },
    /// Image was built with a different memory-IR revision.
    MemoryIrHashMismatch {
        expected: ImageHash,
        found: ImageHash,
    },
    /// A value reachable from a saved global holds an unserializable host resource or transient handle.
    UnserializableHostResource {
        global: Name,
        path: String,
        kind: String,
    },
    /// A module interface is open (contains solver-local variables or error markers).
    OpenInterface { module: String, detail: String },
    /// A requested module to save or unload is not present in the session.
    UnknownModule(String),
    /// A required imported module is not loaded in the target VM.
    MissingDependency { module: String, dependency: String },
    /// An imported module is loaded in the target VM, but its interface differs from what the image expects.
    InterfaceMismatch {
        dependency: String,
        expected: String,
        found: String,
    },
    /// A module in the image is already loaded in the target VM.
    ModuleAlreadyLoaded(String),
    /// A sandbox policy check (such as capability denial) rejected the image.
    Sandbox(SandboxError),
    /// Underlying memory-IR validation or counted-heap error.
    Vm(String),
}

impl fmt::Display for ImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated(detail) => write!(f, "truncated VM image: {detail}"),
            Self::Corrupt(detail) => write!(f, "corrupt VM image: {detail}"),
            Self::CompilerHashMismatch { expected, found } => write!(
                f,
                "VM image compiler hash mismatch: expected {}, found {}",
                format_hash(expected),
                format_hash(found)
            ),
            Self::MemoryIrHashMismatch { expected, found } => write!(
                f,
                "VM image memory-IR hash mismatch: expected {}, found {}",
                format_hash(expected),
                format_hash(found)
            ),
            Self::UnserializableHostResource { global, path, kind } => write!(
                f,
                "cannot serialize host resource ({kind}) reachable from global {}.{} at `{path}`",
                global.module, global.name
            ),
            Self::OpenInterface { module, detail } => {
                write!(
                    f,
                    "cannot serialize open interface for `{module}`: {detail}"
                )
            }
            Self::UnknownModule(module) => write!(f, "module `{module}` is not loaded in the VM"),
            Self::MissingDependency { module, dependency } => write!(
                f,
                "cannot load module `{module}`: required dependency `{dependency}` is not loaded in the VM"
            ),
            Self::InterfaceMismatch {
                dependency,
                expected,
                found,
            } => write!(
                f,
                "dependency `{dependency}` interface mismatch: expected fingerprint {expected}, found {found}"
            ),
            Self::ModuleAlreadyLoaded(module) => {
                write!(f, "module `{module}` is already loaded in the VM")
            }
            Self::Sandbox(err) => write!(f, "VM image sandbox error: {err}"),
            Self::Vm(detail) => write!(f, "VM image error: {detail}"),
        }
    }
}

impl From<SandboxError> for ImageError {
    fn from(err: SandboxError) -> Self {
        Self::Sandbox(err)
    }
}

impl From<heap_snap::HeapSnapError> for ImageError {
    fn from(err: heap_snap::HeapSnapError) -> Self {
        match err {
            heap_snap::HeapSnapError::Corrupt(detail) => Self::Corrupt(detail),
            heap_snap::HeapSnapError::UnserializableHostResource { global, path, kind } => {
                Self::UnserializableHostResource { global, path, kind }
            }
            heap_snap::HeapSnapError::Vm(detail) => Self::Vm(detail),
        }
    }
}

impl error::Error for ImageError {}
