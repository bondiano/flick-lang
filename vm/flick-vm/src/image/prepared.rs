//! Prepared images (`.fvb`): the code of a cold program as the Engine runs it.
//!
//! An ordinary image holds the ownership IR, which each start checks and
//! prepares. A prepared image holds what preparation made of it on another
//! machine, without the IR, the interfaces and the state of a session. A start
//! reads it, verifies all of it and runs it, so a file from an unknown place can
//! do no more than an ordinary image from there.
//!
//! What follows from the instructions is not in the file but derived again:
//! which objects end with their frame, the stack of `@no_alloc` functions, the
//! lookup tables. The file does say which capabilities and services the program
//! needs, so a host can refuse it before it reads the code. A claim that leaves
//! out one that the code uses makes the image corrupt.
//!
//! The format fits only the version of the compiler that wrote it, but a VM of
//! any pointer width.

use std::iter;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::path::Path;
use std::sync::Arc;

use flick_core::ir::memory::{MemorySpan, Name};
use flick_vm_engine::BytecodeVerifyError;
use flick_vm_engine::functions::{Body, Shelf, Signature};
use flick_vm_engine::restore::Tables;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_map::MappedFile;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use super::{ImageError, VmImage};
use crate::engine::opcode::Instr;
use crate::engine::{self, Prepared};
use crate::runtime::requirements::Requirement;
use crate::sandbox::{CapabilitySet, SandboxError};

mod codec;
mod layout;
mod needs;
mod shelf;
mod source;
#[cfg(test)]
mod tests;

pub use layout::PREPARED_MAGIC;
pub use source::ImageSource;

use layout::{FunctionPlace, Payloads, Section, Sections};
use needs::Need;
use shelf::FileShelf;

/// What a host decides by whether it runs the program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Manifest {
    entry: Name,
    capabilities: Vec<Need>,
    services: Vec<Requirement>,
    /// The bytes that each `Static.area` takes, as the ordinary image says them.
    static_areas: Vec<(Name, Option<u64>)>,
}

/// A cold program that needs no preparation.
#[derive(Debug, Clone)]
pub struct PreparedImage {
    manifest: Manifest,
    bytecode: Prepared,
}

fn corrupt<T>(detail: impl Into<String>) -> Result<T, ImageError> {
    Err(ImageError::Corrupt(detail.into()))
}

fn read<T: DeserializeOwned>(bytes: &[u8], of: &str, budget: &mut usize) -> Result<T, ImageError> {
    codec::read(bytes, budget).map_err(|err| ImageError::Corrupt(format!("{of}: {err}")))
}

fn write<T: Serialize>(value: &T, out: &mut Vec<u8>) -> Result<(), ImageError> {
    codec::write(value, out).map_err(|err| ImageError::Corrupt(err.to_string()))
}

/// A register takes memory in each frame, so a short file must not ask for many.
/// Code names a register in a byte or two, but passes leave some without a use.
const REGISTERS_PER_BYTE: usize = 8;

/// How many values the sections may hold, as many as those of an ordinary image.
const MAX_VALUES: usize = 2_000_000;

/// The places of instructions in the source, once for each run of equal ones.
type Runs = Vec<(usize, Option<MemorySpan>)>;

fn runs(spans: &[Option<MemorySpan>]) -> Runs {
    spans
        .chunk_by(|a, b| a == b)
        .map(|run| (run.len(), run[0]))
        .collect()
}

/// What a function's entry in the file says of its code, checked before any
/// memory is taken for it.
fn check_registers(place: &FunctionPlace, signature: &Signature) -> Result<(), ImageError> {
    if signature.slots > signature.params.len() + REGISTERS_PER_BYTE * place.code.len() {
        return corrupt("a function has more registers than its code can need");
    }
    Ok(())
}

/// The body of `count` instructions that `code` and `positions` say.
fn read_body(
    code: &[u8],
    positions: &[u8],
    count: usize,
    budget: &mut usize,
) -> Result<Body, ImageError> {
    let instructions: Vec<Instr> = read(code, "code", budget)?;
    let runs: Runs = read(positions, "positions", budget)?;
    let mut spans = Vec::with_capacity(instructions.len());
    for (len, span) in runs {
        if len > instructions.len() - spans.len() {
            break;
        }
        spans.extend(iter::repeat_n(span, len));
    }
    if instructions.len() != count || spans.len() != count {
        return corrupt("a function has another number of instructions than it says");
    }
    Ok((instructions, spans))
}

/// All of a file but the bodies of its functions.
struct Front {
    manifest: Manifest,
    tables: Tables,
    places: Vec<FunctionPlace>,
    /// How many values the bodies may hold.
    budget: usize,
}

impl Front {
    fn read<S: ImageSource>(sections: &Sections<S>) -> Result<Self, ImageError> {
        let mut budget = MAX_VALUES;
        let manifest = read(&sections.get(Section::Manifest)?, "manifest", &mut budget)?;
        let tables: Tables = read(&sections.get(Section::Tables)?, "tables", &mut budget)?;
        let places = sections.places()?;
        if places.len() != tables.signatures.len() {
            return corrupt("functions without a signature");
        }
        for (place, signature) in places.iter().zip(&tables.signatures) {
            check_registers(place, signature)?;
        }
        Ok(Self {
            manifest,
            tables,
            places,
            budget,
        })
    }
}

impl PreparedImage {
    /// Whether `bytes` start as a prepared image does.
    #[must_use]
    pub fn is_one(bytes: &[u8]) -> bool {
        bytes.starts_with(PREPARED_MAGIC)
    }

    /// Prepares the `main` of a cold image.
    ///
    /// # Errors
    /// When the image has no `main` or the state of a session, when it needs VM
    /// plugins or C functions, or when the Engine cannot run it.
    pub fn build(image: &VmImage) -> Result<Self, ImageError> {
        let refused = |why: &str| Err(ImageError::Vm(format!("a prepared image {why}")));
        let Some(entry) = image.entry() else {
            return refused("starts with `main`, which the program does not have");
        };
        if image.has_initialized_globals() || !image.heap.objects.is_empty() {
            return refused("holds no state of a session");
        }
        if !image.vm_plugins.is_empty() {
            return refused("cannot hold VM plugins");
        }
        let bytecode = match image.root_layer() {
            Some(root) => engine::prepare_rooted(image.program(), entry, root),
            None => engine::prepare(image.program(), entry),
        }
        .map_err(|err| ImageError::Vm(err.to_string()))?;
        if bytecode.tables().is_none() {
            return refused("cannot call C functions or hold C structs");
        }
        Ok(Self {
            manifest: Manifest {
                entry: entry.clone(),
                capabilities: needs::of_program(image.program(), entry),
                services: image.requirements(),
                static_areas: image.static_areas().to_vec(),
            },
            bytecode,
        })
    }

    /// The bytes of the file. Reads them again, so that no device gets one that
    /// it must refuse.
    ///
    /// # Errors
    /// When the program is too large for the format.
    pub fn encode(&self) -> Result<Vec<u8>, ImageError> {
        let Some(tables) = self.bytecode.tables() else {
            return corrupt("a prepared image cannot call C functions or hold C structs");
        };
        let [mut manifest, mut table, mut places, mut code, mut positions] = Payloads::default();
        write(&self.manifest, &mut manifest)?;
        write(&tables, &mut table)?;
        for function in &self.bytecode.functions {
            let (code_start, positions_start) = (code.len(), positions.len());
            write(&function.instructions, &mut code)?;
            write(&runs(&function.spans), &mut positions)?;
            let place = FunctionPlace {
                code: code_start..code.len(),
                positions: positions_start..positions.len(),
                instructions: function.instructions.len(),
            };
            layout::write_place(&place, &mut places)?;
        }
        let bytes = layout::write(&[manifest, table, places, code, positions])?;
        Self::decode(&bytes).map(|_| bytes)
    }

    /// Reads a file and verifies all of it, but runs nothing.
    ///
    /// # Errors
    /// When the file is no whole prepared image of this compiler.
    pub fn decode(bytes: &[u8]) -> Result<Self, ImageError> {
        crate::ensure_host_installed();
        let sections = Sections::parse(bytes)?;
        let mut front = Front::read(&sections)?;
        let mut bodies = Vec::with_capacity(front.places.len());
        for place in &front.places {
            let code = sections.part(Section::Code, &place.code)?;
            let positions = sections.part(Section::Positions, &place.positions)?;
            let count = place.instructions;
            bodies.push(read_body(&code, &positions, count, &mut front.budget)?);
        }
        Self::verified(front.manifest, front.tables.restore(bodies))
    }

    /// Verifies all of `file` as [`Self::decode`] does, but leaves the bodies of
    /// the functions there. Each one is read again when a run first calls it, and
    /// the run fails if its bytes are not what they were.
    ///
    /// # Errors
    /// When the file is no whole prepared image of this compiler.
    pub fn open(file: Arc<dyn ImageSource>) -> Result<Self, ImageError> {
        crate::ensure_host_installed();
        let sections = Sections::parse(file)?;
        let front = Front::read(&sections)?;
        let (shelf, returns) = FileShelf::new(sections, front.places, front.budget)?;
        let shelf: Arc<dyn Shelf> = Arc::new(shelf);
        Self::verified(front.manifest, front.tables.restore_on(returns, &shelf))
    }

    /// Opens the prepared image at `path`, mapped into memory. The file has to be
    /// read-only; a new version of the program is another file, renamed over it.
    ///
    /// # Errors
    /// When the file cannot be mapped or is no whole prepared image of this
    /// compiler.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub fn map(path: &Path) -> Result<Self, ImageError> {
        let file = MappedFile::open(path).map_err(|err| ImageError::Vm(err.to_string()))?;
        Self::open(Arc::new(file))
    }

    fn verified(
        manifest: Manifest,
        bytecode: Result<Prepared, BytecodeVerifyError>,
    ) -> Result<Self, ImageError> {
        let bytecode =
            bytecode.map_err(|err| ImageError::Sandbox(SandboxError::BytecodeVerification(err)))?;
        if bytecode.global_names[bytecode.entry] != manifest.entry {
            return corrupt("the entry is not the one of the manifest");
        }
        needs::check(&bytecode, &manifest.capabilities, &manifest.services)?;
        if let Some(why) = bytecode.functions.lost() {
            return corrupt(why);
        }
        Ok(Self { manifest, bytecode })
    }

    /// The global whose code runs.
    #[must_use]
    pub const fn entry(&self) -> &Name {
        &self.manifest.entry
    }

    /// The services that the program needs, each with the first place that does.
    #[must_use]
    pub fn requirements(&self) -> &[Requirement] {
        &self.manifest.services
    }

    /// The bytes that each `Static.area` takes for as long as the program runs.
    #[must_use]
    pub fn static_areas(&self) -> &[(Name, Option<u64>)] {
        &self.manifest.static_areas
    }

    /// Checks that `granted` has all capabilities that the program needs.
    ///
    /// # Errors
    /// Names the first that is missing.
    pub fn check_capabilities(&self, granted: CapabilitySet) -> Result<(), SandboxError> {
        needs::denied(&self.manifest.capabilities, granted).map_or(Ok(()), Err)
    }

    /// The verified code, which a run does not change.
    #[must_use]
    pub const fn bytecode(&self) -> &Prepared {
        &self.bytecode
    }

    pub(super) fn into_bytecode(self) -> Prepared {
        self.bytecode
    }
}

/// The parts of a file with their sizes, as [`super::image_parts`] gives them.
pub(super) fn parts(bytes: &[u8]) -> Result<super::Parts, ImageError> {
    Sections::parse(bytes).map(|sections| sections.parts())
}
