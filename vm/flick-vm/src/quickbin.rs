//! Self-contained Quickbin executable packaging (`flick build --target vm --exe`).
//!
//! Appends a CBOR sandbox policy record, a `.fvm` binary image, and a fixed
//! 136-byte trailer (`b"FLKQ"`) onto a prebuilt `flick-vm` runtime binary.
//!
//! Layout (little-endian):
//! - `[0 .. meta_offset]`                   prebuilt `flick-vm` runtime executable
//! - `[meta_offset .. image_offset]`        CBOR `QuickbinMeta` (tier, capabilities, limits)
//! - `[image_offset .. trailer_offset]`     raw `FLKM` `.fvm` image bytes
//! - `[trailer_offset .. file_len]` (136 B) Quickbin trailer:
//!   - `[0..8]`     `meta_offset`: `u64`
//!   - `[8..16]`    `meta_len`: `u64`
//!   - `[16..24]`   `image_offset`: `u64`
//!   - `[24..32]`   `image_len`: `u64`
//!   - `[32..64]`   `payload_sha256`: `[u8; 32]` (SHA-256 over `meta || image`)
//!   - `[64..96]`   `compiler_hash`: `[u8; 32]`
//!   - `[96..128]`  `memory_ir_hash`: `[u8; 32]`
//!   - `[128..132]` `format_version`: `u32` (1)
//!   - `[132..136]` `magic`: `b"FLKQ"`

use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom};

use flick_core::ir::cbor;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::engine::native::is_native_regions_enabled;
use crate::image::{ImageError, ImageHash, Parts, VmImage, compiler_hash, memory_ir_hash};
use crate::quickbin_stamp;
use crate::sandbox::{
    CapabilitySet, MAX_IMAGE_BYTES, ResourceLimits, SandboxConfig, verify_cbor_budget,
};

pub use quickbin_stamp::{
    RUNTIME_STAMP_BYTES, build_runtime_stamp, build_runtime_stamp_with_hashes, const_compiler_hash,
    const_memory_ir_hash, runtime_from_binary, verify_runtime_binary_stamp,
};

/// Trailing 4-byte magic marker identifying a Quickbin executable.
pub const QUICKBIN_MAGIC: &[u8; 4] = b"FLKQ";

/// Current Quickbin trailer format version.
pub const QUICKBIN_FORMAT_VERSION: u32 = 1;

/// Fixed byte length of the Quickbin trailer at the end of an executable.
pub const QUICKBIN_TRAILER_BYTES: usize = 136;

/// Maximum serialized byte size of the CBOR `QuickbinMeta` policy header.
const MAX_QUICKBIN_META_BYTES: usize = 64 * 1024;

/// VM execution tier selected for standalone image or Quickbin execution.
///
/// The serde names are the ones Quickbin headers were written with before
/// the tiers were renamed, so the header encoding is unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum VmExecTier {
    /// Reference, the counted-heap interpreter (`flick_vm::reference`).
    #[serde(rename = "Tier0")]
    Reference,
    /// The Engine interpreting register bytecode (`flick_vm::engine`).
    #[default]
    #[serde(rename = "Tier1")]
    Engine,
    /// The Engine with native code (`flick_vm::engine::native`); a build
    /// without `native-regions` runs it interpreted.
    #[serde(rename = "Tier2")]
    EngineNative,
}

impl VmExecTier {
    /// The default: the Engine, with native code where `native-regions` is
    /// built.
    #[must_use]
    pub const fn default_tier() -> Self {
        Self::engine(is_native_regions_enabled())
    }

    /// The Engine with or without native code.
    #[must_use]
    pub const fn engine(native: bool) -> Self {
        if native {
            Self::EngineNative
        } else {
            Self::Engine
        }
    }

    /// Selects the tier `name` names (`reference` or `engine`); `native`
    /// switches the Engine's native code and Reference ignores it.
    #[must_use]
    pub fn parse(name: &str, native: Option<bool>) -> Option<Self> {
        match name {
            "reference" => Some(Self::Reference),
            "engine" => Some(native.map_or_else(Self::default_tier, Self::engine)),
            _ => None,
        }
    }

    /// The command line that replaces a tier from before the rename (`0`,
    /// `1` or `2`, each also written with a `tier` prefix), after `flag`.
    #[must_use]
    pub fn renamed(raw: &str, flag: &str) -> Option<String> {
        let replacement = match raw.strip_prefix("tier").unwrap_or(raw) {
            "0" => "reference",
            "1" => "engine --native off",
            "2" => "engine",
            _ => return None,
        };
        Some(format!("{flag} {replacement}"))
    }

    /// Whether this tier runs native code.
    #[must_use]
    pub const fn native(self) -> bool {
        matches!(self, Self::EngineNative)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct QuickbinMeta {
    tier: VmExecTier,
    capability_bits: u16,
    fuel: Option<u64>,
    heap_bytes: Option<u64>,
    wall_time_ms: Option<u64>,
    max_stack_depth: Option<u64>,
}

impl QuickbinMeta {
    fn from_policy(tier: VmExecTier, sandbox: &SandboxConfig) -> Result<Self, ImageError> {
        let heap_bytes = sandbox
            .limits
            .heap_bytes
            .map(u64::try_from)
            .transpose()
            .map_err(|_| ImageError::Corrupt("heap_bytes limit overflows u64".into()))?;
        let max_stack_depth = sandbox
            .limits
            .max_stack_depth
            .map(u64::try_from)
            .transpose()
            .map_err(|_| ImageError::Corrupt("max_stack_depth limit overflows u64".into()))?;
        Ok(Self {
            tier,
            capability_bits: sandbox.capabilities.to_bits(),
            fuel: sandbox.limits.fuel,
            heap_bytes,
            wall_time_ms: sandbox.limits.wall_time_ms,
            max_stack_depth,
        })
    }

    fn into_policy(self) -> Result<(VmExecTier, SandboxConfig), ImageError> {
        let capabilities = CapabilitySet::from_bits(self.capability_bits).ok_or_else(|| {
            ImageError::Corrupt(format!(
                "invalid quickbin capability bitmask {:#06x}",
                self.capability_bits
            ))
        })?;
        let heap_bytes = self
            .heap_bytes
            .map(usize::try_from)
            .transpose()
            .map_err(|_| {
                ImageError::Corrupt("quickbin heap_bytes exceeds platform usize".into())
            })?;
        let max_stack_depth = self
            .max_stack_depth
            .map(usize::try_from)
            .transpose()
            .map_err(|_| {
                ImageError::Corrupt("quickbin max_stack_depth exceeds platform usize".into())
            })?;
        let mut limits = ResourceLimits::unlimited();
        limits.fuel = self.fuel;
        limits.heap_bytes = heap_bytes;
        limits.wall_time_ms = self.wall_time_ms;
        limits.max_stack_depth = max_stack_depth;
        Ok((
            self.tier,
            SandboxConfig {
                capabilities,
                limits,
            },
        ))
    }
}

/// Decoded Quickbin application payload ready for execution.
#[derive(Debug, Clone)]
pub struct LoadedQuickbin {
    pub image: VmImage,
    pub tier: VmExecTier,
    pub sandbox: SandboxConfig,
}

/// Returns `true` if `bytes` ends with the `FLKQ` Quickbin magic marker.
#[must_use]
pub fn has_quickbin_trailer(bytes: &[u8]) -> bool {
    bytes.len() >= QUICKBIN_TRAILER_BYTES && &bytes[bytes.len() - 4..] == QUICKBIN_MAGIC
}

/// Packages `runtime_bytes`, `sandbox` policy, and `image_bytes` into a single
/// self-contained Quickbin executable byte vector.
pub fn pack_quickbin(
    runtime_bytes: &[u8],
    image_bytes: &[u8],
    tier: VmExecTier,
    sandbox: &SandboxConfig,
) -> Result<Vec<u8>, ImageError> {
    if has_quickbin_trailer(runtime_bytes) {
        return Err(ImageError::Corrupt(
            "runtime binary already contains an appended quickbin payload".into(),
        ));
    }
    let runtime = runtime_from_binary(runtime_bytes)?;
    let decoded = VmImage::decode(image_bytes)?;
    let Some(entry) = decoded.entry() else {
        return Err(ImageError::Corrupt(
            "cannot build standalone executable from VM image without a `main` entry".into(),
        ));
    };
    decoded
        .check_runtime(runtime, entry)
        .map_err(|err| ImageError::Vm(err.to_string()))?;

    if decoded.needs_bridge(entry) {
        return Err(ImageError::Vm(
            "a self-contained Quickbin cannot depend on the Node.js host bridge. Run the .fvm with `--tier reference` instead".into(),
        ));
    }
    let meta = QuickbinMeta::from_policy(tier, sandbox)?;
    let mut meta_bytes = Vec::new();
    ciborium::into_writer(&meta, &mut meta_bytes)
        .map_err(|err| ImageError::Corrupt(format!("failed to encode quickbin metadata: {err}")))?;
    if meta_bytes.len() > MAX_QUICKBIN_META_BYTES {
        return Err(ImageError::Corrupt(
            "quickbin metadata exceeds 64 KiB cap".into(),
        ));
    }

    let meta_offset = u64::try_from(runtime_bytes.len())
        .map_err(|_| ImageError::Corrupt("runtime binary offset overflow".into()))?;
    let meta_len = u64::try_from(meta_bytes.len())
        .map_err(|_| ImageError::Corrupt("quickbin metadata length overflow".into()))?;
    let image_offset = meta_offset
        .checked_add(meta_len)
        .ok_or_else(|| ImageError::Corrupt("quickbin image offset overflow".into()))?;
    let image_len = u64::try_from(image_bytes.len())
        .map_err(|_| ImageError::Corrupt("quickbin image length overflow".into()))?;
    let _trailer_offset = image_offset
        .checked_add(image_len)
        .ok_or_else(|| ImageError::Corrupt("quickbin trailer offset overflow".into()))?;

    let mut hasher = Sha256::new();
    hasher.update(&meta_bytes);
    hasher.update(image_bytes);
    let payload_sha256: ImageHash = hasher.finalize().into();

    let total_bytes = runtime_bytes
        .len()
        .checked_add(meta_bytes.len())
        .and_then(|n| n.checked_add(image_bytes.len()))
        .and_then(|n| n.checked_add(QUICKBIN_TRAILER_BYTES))
        .ok_or_else(|| ImageError::Corrupt("quickbin output size overflow".into()))?;

    let mut out = Vec::with_capacity(total_bytes);
    out.extend_from_slice(runtime_bytes);
    out.extend_from_slice(&meta_bytes);
    out.extend_from_slice(image_bytes);
    out.extend_from_slice(&meta_offset.to_le_bytes());
    out.extend_from_slice(&meta_len.to_le_bytes());
    out.extend_from_slice(&image_offset.to_le_bytes());
    out.extend_from_slice(&image_len.to_le_bytes());
    out.extend_from_slice(&payload_sha256);
    out.extend_from_slice(decoded.compiler_hash());
    out.extend_from_slice(decoded.memory_ir_hash());
    out.extend_from_slice(&QUICKBIN_FORMAT_VERSION.to_le_bytes());
    out.extend_from_slice(QUICKBIN_MAGIC);
    Ok(out)
}

#[derive(Debug)]
struct ParsedTrailer {
    meta_offset: u64,
    meta_len: usize,
    image_len: usize,
    payload_sha256: ImageHash,
}

fn parse_trailer(
    trailer: &[u8; QUICKBIN_TRAILER_BYTES],
    file_len: u64,
) -> Result<Option<ParsedTrailer>, ImageError> {
    if &trailer[132..136] != QUICKBIN_MAGIC {
        return Ok(None);
    }
    let version = u32::from_le_bytes(trailer[128..132].try_into().expect("4-byte version"));
    if version != QUICKBIN_FORMAT_VERSION {
        return Err(ImageError::Corrupt(format!(
            "unsupported quickbin trailer version {version} (expected {QUICKBIN_FORMAT_VERSION})"
        )));
    }
    let found_compiler: ImageHash = trailer[64..96].try_into().expect("32-byte compiler hash");
    let expected_compiler = compiler_hash();
    if found_compiler != expected_compiler {
        return Err(ImageError::CompilerHashMismatch {
            expected: expected_compiler,
            found: found_compiler,
        });
    }
    let found_ir: ImageHash = trailer[96..128].try_into().expect("32-byte memory-IR hash");
    let expected_ir = memory_ir_hash();
    if found_ir != expected_ir {
        return Err(ImageError::MemoryIrHashMismatch {
            expected: expected_ir,
            found: found_ir,
        });
    }

    let meta_offset = u64::from_le_bytes(trailer[0..8].try_into().expect("meta_offset"));
    let meta_len_u64 = u64::from_le_bytes(trailer[8..16].try_into().expect("meta_len"));
    let image_offset = u64::from_le_bytes(trailer[16..24].try_into().expect("image_offset"));
    let image_len_u64 = u64::from_le_bytes(trailer[24..32].try_into().expect("image_len"));
    let payload_sha256: ImageHash = trailer[32..64].try_into().expect("payload_sha256");

    let trailer_offset = file_len
        .checked_sub(QUICKBIN_TRAILER_BYTES as u64)
        .ok_or_else(|| ImageError::Truncated("quickbin file shorter than trailer".into()))?;
    let meta_len = usize::try_from(meta_len_u64)
        .ok()
        .filter(|&n| n <= MAX_QUICKBIN_META_BYTES)
        .ok_or_else(|| {
            ImageError::Corrupt(format!(
                "quickbin metadata length {meta_len_u64} exceeds cap"
            ))
        })?;
    let image_len = usize::try_from(image_len_u64)
        .ok()
        .filter(|&n| n <= MAX_IMAGE_BYTES)
        .ok_or_else(|| {
            ImageError::Corrupt(format!("quickbin image length {image_len_u64} exceeds cap"))
        })?;
    let expected_image_offset = meta_offset
        .checked_add(meta_len_u64)
        .ok_or_else(|| ImageError::Corrupt("quickbin metadata range overflow".into()))?;
    if image_offset != expected_image_offset {
        return Err(ImageError::Corrupt(
            "quickbin image offset is not contiguous with metadata".into(),
        ));
    }
    let payload_end = image_offset
        .checked_add(image_len_u64)
        .ok_or_else(|| ImageError::Corrupt("quickbin image range overflow".into()))?;
    if payload_end != trailer_offset {
        return Err(ImageError::Truncated(format!(
            "quickbin payload end {payload_end} does not match trailer offset {trailer_offset}"
        )));
    }
    Ok(Some(ParsedTrailer {
        meta_offset,
        meta_len,
        image_len,
        payload_sha256,
    }))
}

fn decode_payload(parsed: &ParsedTrailer, payload: &[u8]) -> Result<LoadedQuickbin, ImageError> {
    let actual_sha: ImageHash = Sha256::digest(payload).into();
    if actual_sha != parsed.payload_sha256 {
        return Err(ImageError::Corrupt(
            "quickbin payload SHA-256 digest mismatch".into(),
        ));
    }
    let meta_slice = &payload[..parsed.meta_len];
    let image_slice = &payload[parsed.meta_len..];
    verify_cbor_budget(meta_slice, "quickbin-meta")?;
    let mut rest = meta_slice;
    let meta: QuickbinMeta = cbor::read(&mut rest)
        .map_err(|err| ImageError::Corrupt(format!("invalid quickbin metadata: {err}")))?;
    if !rest.is_empty() {
        return Err(ImageError::Corrupt(
            "quickbin metadata has trailing bytes".into(),
        ));
    }
    let (tier, sandbox) = meta.into_policy()?;
    let image = VmImage::decode(image_slice)?;
    Ok(LoadedQuickbin {
        image,
        tier,
        sandbox,
    })
}

/// Inspects an in-memory executable byte buffer for an appended Quickbin
/// trailer, returning `Ok(None)` when no `FLKQ` trailer is present.
pub fn read_quickbin_from_bytes(bytes: &[u8]) -> Result<Option<LoadedQuickbin>, ImageError> {
    if bytes.len() < QUICKBIN_TRAILER_BYTES {
        return Ok(None);
    }
    let trailer_start = bytes.len() - QUICKBIN_TRAILER_BYTES;
    let trailer: &[u8; QUICKBIN_TRAILER_BYTES] = bytes[trailer_start..]
        .try_into()
        .expect("fixed quickbin trailer length");
    let file_len = u64::try_from(bytes.len())
        .map_err(|_| ImageError::Corrupt("quickbin size overflow".into()))?;
    let Some(parsed) = parse_trailer(trailer, file_len)? else {
        return Ok(None);
    };
    let start = usize::try_from(parsed.meta_offset)
        .map_err(|_| ImageError::Corrupt("quickbin payload offset overflow".into()))?;
    let total = parsed
        .meta_len
        .checked_add(parsed.image_len)
        .ok_or_else(|| ImageError::Corrupt("quickbin payload length overflow".into()))?;
    let payload = bytes
        .get(start..start + total)
        .ok_or_else(|| ImageError::Truncated("quickbin payload slice out of bounds".into()))?;
    decode_payload(&parsed, payload).map(Some)
}

/// The parts of the Quickbin `bytes` before its image with their sizes, and the
/// image; `None` when `bytes` has no Quickbin trailer.
pub fn quickbin_parts(bytes: &[u8]) -> Result<Option<(Parts, &[u8])>, ImageError> {
    let Some(at) = bytes.len().checked_sub(QUICKBIN_TRAILER_BYTES) else {
        return Ok(None);
    };
    let trailer = bytes[at..].try_into().expect("the length of a trailer");
    let Some(parsed) = parse_trailer(trailer, bytes.len() as u64)? else {
        return Ok(None);
    };
    let image = (at.checked_sub(parsed.image_len))
        .map(|start| &bytes[start..at])
        .ok_or_else(|| ImageError::Truncated("quickbin image out of bounds".into()))?;
    let parts = vec![
        ("virtual machine", parsed.meta_offset),
        ("run policy", parsed.meta_len as u64),
        ("trailer", QUICKBIN_TRAILER_BYTES as u64),
    ];
    Ok(Some((parts, image)))
}

/// Inspects an open executable file for an appended Quickbin trailer by seeking
/// directly to the last 136 bytes without reading the runtime binary into memory.
pub fn read_quickbin_from_file(file: &mut File) -> Result<Option<LoadedQuickbin>, ImageError> {
    let file_len = file
        .metadata()
        .map_err(|err| ImageError::Vm(format!("cannot stat executable: {err}")))?
        .len();
    if file_len < QUICKBIN_TRAILER_BYTES as u64 {
        return Ok(None);
    }
    let trailer_offset = file_len - QUICKBIN_TRAILER_BYTES as u64;
    file.seek(SeekFrom::Start(trailer_offset))
        .map_err(|err| ImageError::Vm(format!("cannot seek executable trailer: {err}")))?;
    let mut trailer = [0u8; QUICKBIN_TRAILER_BYTES];
    file.read_exact(&mut trailer)
        .map_err(|err| ImageError::Truncated(format!("cannot read executable trailer: {err}")))?;
    let Some(parsed) = parse_trailer(&trailer, file_len)? else {
        return Ok(None);
    };
    let total = parsed
        .meta_len
        .checked_add(parsed.image_len)
        .ok_or_else(|| ImageError::Corrupt("quickbin payload length overflow".into()))?;
    file.seek(SeekFrom::Start(parsed.meta_offset))
        .map_err(|err| ImageError::Vm(format!("cannot seek quickbin payload: {err}")))?;
    let mut payload = vec![0u8; total];
    file.read_exact(&mut payload)
        .map_err(|err| ImageError::Truncated(format!("cannot read quickbin payload: {err}")))?;
    decode_payload(&parsed, &payload).map(Some)
}

#[cfg(test)]
#[path = "quickbin_tests.rs"]
mod tests;
