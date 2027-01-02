//! Self-framing binary container format (`FLKM`) for Flick VM images.
//!
//! Layout (little-endian):
//! - `[0..4]`   magic: `b"FLKM"`
//! - `[4..8]`   `format_version`: `u32` (3)
//! - `[8..40]`  `compiler_hash`: `[u8; 32]`
//! - `[40..72]` `memory_ir_hash`: `[u8; 32]`
//! - `[72..76]` `section_count`: `u32`
//! - `[76..80]` reserved: `u32` (must be 0)
//! - `[80..80 + section_count * 20]` section directory entries:
//!   - `tag: u32`
//!   - `offset: u64`
//!   - `length: u64`
//! - Followed by section payloads encoded with CBOR (`ciborium`), except for the
//!   memory IR and its raw SHA-256
//!
//! The memory-IR section holds programs one after another, each of which
//! counts its codes, loops and files from zero, as [`Program::link`] takes
//! them. So a build writes a definition that did not change as it did before.
//! It is most of an image, so it does not name types and fields, which would
//! be three quarters of it: [`IMAGE_FORMS`] says what the numbers in it mean.
//! The interfaces section holds the records of the modules one after another.
//! An image in which no global has a value yet has no globals and heap sections.
//!
//! [`IMAGE_FORMS`]: super::IMAGE_FORMS

#[cfg(not(target_arch = "wasm32"))]
use std::collections::BTreeMap;

use flick_core::ir::cbor;
use flick_core::ir::memory::{self, Numbers, Program};
use flick_core::parallel::parallel;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::types::Type;
use serde::Serialize;
use serde::de::DeserializeOwned;
use sha2::{Digest as _, Sha256};

use super::heap_types::HeapSnapshot;
use super::{
    BundledVmPlugin, GlobalEntry, ImageError, ImageHash, ImageManifest, ModuleRecord,
    PreparedImage, VmImage, compiler_hash, memory_ir_hash,
};
use crate::sandbox::{MAX_IMAGE_BYTES, split_cbor_values, verify_cbor_budget, verify_image};

mod sizes;
mod values;
pub use sizes::{Parts, image_parts};
pub(super) use values::framed;
use values::unframed;

/// Fixed 4-byte container magic header.
pub const IMAGE_MAGIC: &[u8; 4] = b"FLKM";

/// Current binary container format version. The site reads the header by
/// itself: see `docs/src/repl/storage.ts`.
pub const IMAGE_FORMAT_VERSION: u32 = 3;

const HEADER_BYTES: usize = 80;
const DIR_ENTRY_BYTES: usize = 20;
const MAX_SECTIONS: u32 = 16;

const TAG_MANIFEST: u32 = 1;
const TAG_INTERFACES: u32 = 2;
const TAG_MEMORY_IR: u32 = 3;
const TAG_MEMORY_IR_DIGEST: u32 = 4;
const TAG_GLOBALS: u32 = 5;
const TAG_HEAP: u32 = 6;
const TAG_REPL_META: u32 = 7;
const TAG_VM_PLUGINS: u32 = 8;

// Tags are dense and start at one. Validate the tag before indexing,
// so an untrusted directory cannot size the table or address outside it.
type Sections<'a> = [Option<&'a [u8]>; TAG_VM_PLUGINS as usize + 1];

pub(crate) fn sha256_bytes(bytes: &[u8]) -> ImageHash {
    Sha256::digest(bytes).into()
}

pub(crate) fn cbor_encode<T: Serialize>(value: &T, label: &str) -> Result<Vec<u8>, ImageError> {
    let mut buf = Vec::new();
    ciborium::into_writer(value, &mut buf)
        .map_err(|err| ImageError::Corrupt(format!("failed to encode {label} section: {err}")))?;
    Ok(buf)
}

fn cbor_decode<T: DeserializeOwned>(slice: &[u8], label: &str) -> Result<T, ImageError> {
    verify_cbor_budget(slice, label)?;
    let mut rest = slice;
    let value: T = cbor::read(&mut rest)
        .map_err(|err| ImageError::Corrupt(format!("failed to decode {label} section: {err}")))?;
    if !rest.is_empty() {
        return Err(ImageError::Corrupt(format!(
            "{label} section has {} trailing bytes",
            rest.len()
        )));
    }
    Ok(value)
}

/// The values of a section that holds them one after another.
fn cbor_sequence<T: DeserializeOwned + Send>(
    slice: &[u8],
    label: &str,
) -> Result<Vec<T>, ImageError> {
    let values = split_cbor_values(slice, label)?;
    let all: Vec<usize> = (0..values.len()).collect();
    let read = |i: usize| {
        cbor::read(&mut &*values[i])
            .map_err(|err| ImageError::Corrupt(format!("failed to decode {label} section: {err}")))
    };
    parallel(&all, read).into_iter().collect()
}

/// Encodes `image` into the self-framing `FLKM` binary format.
pub(crate) fn encode(image: &VmImage) -> Result<Vec<u8>, ImageError> {
    // the sections that grow with the program, each on a thread of its own
    let mut large = parallel(&[0, 1], |section| match section {
        0 => image
            .interfaces
            .iter()
            .try_fold(Vec::new(), |mut all, record| {
                all.append(&mut cbor_encode(record, "interfaces")?);
                Ok(all)
            }),
        _ => framed(&image.program, "memory-ir"),
    });
    let program = large.remove(1)?;
    let interfaces = large.remove(0)?;
    encode_around(image, interfaces, program)
}

/// The file of an image whose interfaces and memory IR are encoded: those
/// of `image` itself are not read.
pub(crate) fn encode_around(
    image: &VmImage,
    interfaces: Vec<u8>,
    program: Vec<u8>,
) -> Result<Vec<u8>, ImageError> {
    let digest = sha256_bytes(&program).to_vec();
    let mut sections: Vec<(u32, Vec<u8>)> = vec![
        (TAG_MANIFEST, cbor_encode(&image.manifest, "manifest")?),
        (TAG_INTERFACES, interfaces),
        (TAG_MEMORY_IR, program),
        (TAG_MEMORY_IR_DIGEST, digest),
    ];
    if image.has_initialized_globals() || image.heap != HeapSnapshot::default() {
        sections.push((TAG_GLOBALS, cbor_encode(&image.globals, "globals")?));
        sections.push((TAG_HEAP, cbor_encode(&image.heap, "heap-snapshot")?));
    }
    if let Some(meta) = &image.repl_meta {
        sections.push((TAG_REPL_META, meta.clone()));
    }
    if !image.vm_plugins.is_empty() {
        sections.push((
            TAG_VM_PLUGINS,
            cbor_encode(&image.vm_plugins, "vm-plugins")?,
        ));
    }

    let section_count = u32::try_from(sections.len())
        .map_err(|_| ImageError::Corrupt("section count overflow".into()))?;
    let dir_bytes = sections.len() * DIR_ENTRY_BYTES;
    let payload_total: usize = sections.iter().map(|(_, b)| b.len()).sum();
    let total_len = HEADER_BYTES
        .checked_add(dir_bytes)
        .and_then(|n| n.checked_add(payload_total))
        .ok_or_else(|| ImageError::Corrupt("image size overflow".into()))?;

    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(IMAGE_MAGIC);
    out.extend_from_slice(&IMAGE_FORMAT_VERSION.to_le_bytes());
    out.extend_from_slice(&image.compiler_hash);
    out.extend_from_slice(&image.memory_ir_hash);
    out.extend_from_slice(&section_count.to_le_bytes());
    out.extend_from_slice(&0_u32.to_le_bytes());

    let mut next_offset = u64::try_from(HEADER_BYTES + dir_bytes)
        .map_err(|_| ImageError::Corrupt("section offset overflow".into()))?;
    for (tag, payload) in &sections {
        let len = u64::try_from(payload.len())
            .map_err(|_| ImageError::Corrupt("section length overflow".into()))?;
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&next_offset.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        next_offset = next_offset
            .checked_add(len)
            .ok_or_else(|| ImageError::Corrupt("section offset overflow".into()))?;
    }
    for (_, payload) in sections {
        out.extend_from_slice(&payload);
    }
    Ok(out)
}

/// Decodes and structurally validates a `FLKM` binary container.
pub(crate) fn decode(bytes: &[u8]) -> Result<VmImage, ImageError> {
    if bytes.len() > MAX_IMAGE_BYTES {
        return Err(ImageError::Corrupt(format!(
            "VM image size {} exceeds maximum {MAX_IMAGE_BYTES} bytes",
            bytes.len(),
        )));
    }
    let (found_compiler, found_ir, section_count) = parse_header(bytes)?;
    let slices = parse_section_directory(bytes, section_count)?;

    let manifest_slice = require_section(&slices, TAG_MANIFEST, "manifest")?;
    let interfaces_slice = require_section(&slices, TAG_INTERFACES, "interfaces")?;
    let memory_ir_slice = require_section(&slices, TAG_MEMORY_IR, "memory-ir")?;
    let digest_slice = require_section(&slices, TAG_MEMORY_IR_DIGEST, "memory-ir digest")?;

    let manifest: ImageManifest = cbor_decode(manifest_slice, "manifest")?;
    let interfaces: Vec<ModuleRecord> = cbor_sequence(interfaces_slice, "interfaces")?;
    let program = linked(unframed(memory_ir_slice, "memory-ir")?)?;
    let globals: Vec<GlobalEntry> = match slices[TAG_GLOBALS as usize] {
        Some(slice) => cbor_decode(slice, "globals")?,
        None => cold_globals(&program),
    };
    let heap: HeapSnapshot = match slices[TAG_HEAP as usize] {
        Some(slice) => cbor_decode(slice, "heap-snapshot")?,
        None => HeapSnapshot::default(),
    };
    let repl_meta = match slices[TAG_REPL_META as usize] {
        Some(slice) => {
            verify_cbor_budget(slice, "repl-meta")?;
            Some(slice.to_vec())
        }
        None => None,
    };
    let vm_plugins: Vec<BundledVmPlugin> = match slices[TAG_VM_PLUGINS as usize] {
        Some(slice) => cbor_decode(slice, "vm-plugins")?,
        None => Vec::new(),
    };

    validate_decoded_image(
        &manifest,
        &interfaces,
        &program,
        (memory_ir_slice, digest_slice),
        &globals,
        &heap,
    )?;

    let image = VmImage {
        compiler_hash: found_compiler,
        memory_ir_hash: found_ir,
        manifest,
        interfaces,
        program,
        globals,
        heap,
        repl_meta,
        vm_plugins,
    };
    verify_image(&image)?;
    Ok(image)
}

/// The program that `parts` make together.
fn linked(mut parts: Vec<Program>) -> Result<Program, ImageError> {
    if parts.len() == 1 {
        return Ok(parts.remove(0));
    }
    let mut program = Program::default();
    let mut at = Numbers::default();
    for part in parts {
        at = (program.link(part, at))
            .map_err(|err| ImageError::Corrupt(format!("invalid memory IR: {err}")))?;
    }
    Ok(program)
}

/// The globals of a program that has not run.
pub(super) fn cold_globals(program: &Program) -> Vec<GlobalEntry> {
    let cold = program.globals.iter().map(|global| GlobalEntry {
        name: global.name.clone(),
        initializer: global.initializer,
        value: None,
    });
    cold.collect()
}

fn parse_header(bytes: &[u8]) -> Result<(ImageHash, ImageHash, u32), ImageError> {
    if bytes.len() < HEADER_BYTES {
        return Err(ImageError::Truncated(format!(
            "expected at least {HEADER_BYTES}-byte header, got {} bytes",
            bytes.len()
        )));
    }
    if PreparedImage::is_one(bytes) {
        return Err(ImageError::Corrupt(
            "it is a prepared image, which only `flick-vm run` starts".into(),
        ));
    }
    if &bytes[0..4] != IMAGE_MAGIC {
        return Err(ImageError::Corrupt(format!(
            "invalid magic header: expected {:?}, got {:?}",
            IMAGE_MAGIC,
            &bytes[0..4]
        )));
    }
    let version = read_u32(bytes, 4)?;
    if version != IMAGE_FORMAT_VERSION {
        return Err(ImageError::Corrupt(format!(
            "unsupported VM image format version {version} (expected {IMAGE_FORMAT_VERSION}). Rebuild the image with this version of Flick"
        )));
    }
    let found_compiler: ImageHash = bytes[8..40]
        .try_into()
        .map_err(|_| ImageError::Truncated("compiler hash".into()))?;
    let expected_compiler = compiler_hash();
    if found_compiler != expected_compiler {
        return Err(ImageError::CompilerHashMismatch {
            expected: expected_compiler,
            found: found_compiler,
        });
    }
    let found_ir: ImageHash = bytes[40..72]
        .try_into()
        .map_err(|_| ImageError::Truncated("memory-IR hash".into()))?;
    let expected_ir = memory_ir_hash();
    if found_ir != expected_ir {
        return Err(ImageError::MemoryIrHashMismatch {
            expected: expected_ir,
            found: found_ir,
        });
    }
    let section_count = read_u32(bytes, 72)?;
    let reserved = read_u32(bytes, 76)?;
    if reserved != 0 {
        return Err(ImageError::Corrupt(format!(
            "non-zero reserved header flags: {reserved:#x}"
        )));
    }
    if section_count > MAX_SECTIONS {
        return Err(ImageError::Corrupt(format!(
            "section count {section_count} exceeds maximum {MAX_SECTIONS}"
        )));
    }
    Ok((found_compiler, found_ir, section_count))
}

fn parse_section_directory(bytes: &[u8], section_count: u32) -> Result<Sections<'_>, ImageError> {
    let dir_len = (section_count as usize)
        .checked_mul(DIR_ENTRY_BYTES)
        .ok_or_else(|| ImageError::Corrupt("section directory size overflow".into()))?;
    let dir_end = HEADER_BYTES
        .checked_add(dir_len)
        .ok_or_else(|| ImageError::Corrupt("section directory end overflow".into()))?;
    if bytes.len() < dir_end {
        return Err(ImageError::Truncated(format!(
            "section directory requires {dir_end} bytes, got {}",
            bytes.len()
        )));
    }

    let mut ranges: Vec<(usize, usize, u32)> = Vec::with_capacity(section_count as usize);
    let mut slices: Sections<'_> = [None; TAG_VM_PLUGINS as usize + 1];
    for i in 0..(section_count as usize) {
        let base = HEADER_BYTES + i * DIR_ENTRY_BYTES;
        let tag = read_u32(bytes, base)?;
        let offset = read_u64(bytes, base + 4)?;
        let length = read_u64(bytes, base + 12)?;
        if !(TAG_MANIFEST..=TAG_VM_PLUGINS).contains(&tag) {
            return Err(ImageError::Corrupt(format!("unknown section tag {tag}")));
        }
        if slices[tag as usize].is_some() {
            return Err(ImageError::Corrupt(format!("duplicate section tag {tag}")));
        }
        let start = usize::try_from(offset)
            .map_err(|_| ImageError::Corrupt(format!("section {tag} offset overflow")))?;
        let len = usize::try_from(length)
            .map_err(|_| ImageError::Corrupt(format!("section {tag} length overflow")))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| ImageError::Corrupt(format!("section {tag} range overflow")))?;
        if start < dir_end {
            return Err(ImageError::Corrupt(format!(
                "section {tag} starts at {start} inside header/directory (end {dir_end})"
            )));
        }
        if end > bytes.len() {
            return Err(ImageError::Truncated(format!(
                "section {tag} range {start}..{end} exceeds image length {}",
                bytes.len()
            )));
        }
        ranges.push((start, end, tag));
        slices[tag as usize] = Some(&bytes[start..end]);
    }

    for i in 1..ranges.len() {
        let mut j = i;
        while j > 0 && ranges[j - 1].0 > ranges[j].0 {
            ranges.swap(j - 1, j);
            j -= 1;
        }
    }
    for pair in ranges.windows(2) {
        if pair[0].1 > pair[1].0 {
            return Err(ImageError::Corrupt(format!(
                "section {} overlaps section {}",
                pair[0].2, pair[1].2
            )));
        }
    }
    Ok(slices)
}

fn require_section<'a>(
    slices: &Sections<'a>,
    tag: u32,
    name: &str,
) -> Result<&'a [u8], ImageError> {
    slices[tag as usize]
        .ok_or_else(|| ImageError::Corrupt(format!("missing required {name} section (tag {tag})")))
}

fn read_u32(bytes: &[u8], offset: usize) -> Result<u32, ImageError> {
    let slice: [u8; 4] = bytes
        .get(offset..offset + 4)
        .ok_or_else(|| ImageError::Truncated(format!("u32 at offset {offset}")))?
        .try_into()
        .map_err(|_| ImageError::Truncated(format!("u32 at offset {offset}")))?;
    Ok(u32::from_le_bytes(slice))
}

fn read_u64(bytes: &[u8], offset: usize) -> Result<u64, ImageError> {
    let slice: [u8; 8] = bytes
        .get(offset..offset + 8)
        .ok_or_else(|| ImageError::Truncated(format!("u64 at offset {offset}")))?
        .try_into()
        .map_err(|_| ImageError::Truncated(format!("u64 at offset {offset}")))?;
    Ok(u64::from_le_bytes(slice))
}

fn validate_decoded_image(
    manifest: &ImageManifest,
    interfaces: &[ModuleRecord],
    program: &Program,
    (memory_ir_slice, digest_slice): (&[u8], &[u8]),
    globals: &[GlobalEntry],
    heap: &HeapSnapshot,
) -> Result<(), ImageError> {
    // Structural check of each function body and code reference in `program`.
    // Note: partial module images may reference globals of external imported
    // modules not yet linked, so we validate function bodies and local code IDs
    // directly, and validate full `memory::validate_program` when self-contained.
    if manifest.external_imports.is_empty() {
        memory::validate_program(program)
            .map_err(|err| ImageError::Corrupt(format!("invalid memory IR: {err}")))?;
    } else {
        for (&code, func) in &program.functions {
            memory::validate(func)
                .map_err(|err| ImageError::Corrupt(format!("invalid function {code}: {err}")))?;
        }
        for g in &program.globals {
            if !program.functions.contains_key(&g.initializer) {
                return Err(ImageError::Corrupt(format!(
                    "global {}.{} references missing initializer code {}",
                    g.name.module, g.name.name, g.initializer
                )));
            }
        }
    }

    if sha256_bytes(memory_ir_slice) != *digest_slice {
        return Err(ImageError::Corrupt(
            "the digest does not match the memory-IR section".into(),
        ));
    }

    // Check every interface matches a module declared in manifest.
    for rec in interfaces {
        if rec.interface.module != rec.name {
            return Err(ImageError::Corrupt(format!(
                "interface record `{}` carries interface for `{}`",
                rec.name, rec.interface.module
            )));
        }
        #[cfg(not(target_arch = "wasm32"))]
        if !rec.foreign_schemes.is_empty() {
            validate_closed_foreign_schemes(&rec.name, &rec.foreign_schemes)?;
        }
    }

    // Check globals table indices & code references.
    for entry in globals {
        if !program.functions.contains_key(&entry.initializer) {
            return Err(ImageError::Corrupt(format!(
                "global entry {}.{} references missing code {}",
                entry.name.module, entry.name.name, entry.initializer
            )));
        }
        if let Some(val) = &entry.value {
            heap.validate_value_indices(val)?;
        }
    }

    heap.validate_structure(&program.functions)?;
    Ok(())
}

#[cfg(not(target_arch = "wasm32"))]
fn validate_closed_foreign_schemes(
    module: &str,
    foreign_schemes: &BTreeMap<String, Type>,
) -> Result<(), ImageError> {
    use flick_core::iface::{self, Decl, Entity, Export, Interface, Namespace};

    let exports = foreign_schemes
        .iter()
        .map(|(name, scheme)| Export {
            entity: Entity {
                module: module.to_owned(),
                namespace: Namespace::Value,
                name: name.clone(),
            },
            decl: Decl::Foreign,
            parent: None,
            scheme: Some(scheme.clone()),
            definition: None,
            blocked: None,
            at: None,
            via: Vec::new(),
        })
        .collect();
    let check_iface = Interface {
        module: module.to_owned(),
        exports,
        ..Interface::default()
    };
    let _ = iface::fingerprint(&check_iface).map_err(|detail| ImageError::OpenInterface {
        module: module.to_owned(),
        detail,
    })?;
    Ok(())
}
