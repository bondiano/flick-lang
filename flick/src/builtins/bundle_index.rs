//! Indexed random-access stdlib IR bundle (`FLKBIR02`, `#2551`).
//!
//! Layout:
//!   `[8-byte MAGIC "FLKBIR02"]`
//!   `[u32 LE header_len]`
//!   `[CBOR IndexedHeader]`
//!   `[32-byte header SHA-256]`
//!   `[concatenated per-module IR & declaration CBOR sections]`
//!
//! Opening the bundle reads and verifies only the compact header (names,
//! precomputed inter-module dependency edges, optimization summaries, and
//! per-section offsets + SHA-256 digests). Individual stdlib modules are
//! decoded on demand via O(1) positioned reads (`seek` + `read_exact`),
//! verifying each section's SHA-256 and span bounds before returning it.

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::Read;
#[cfg(not(unix))]
use std::io::{Seek, SeekFrom};
#[cfg(unix)]
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, LazyLock};

use flick_core::build::{BuiltinModules, BuiltinSource, LoweredBuiltin};
use flick_core::iface::Interface;
use flick_core::source::FileId;
use flick_core::{ir, opt, types};
use flick_ir::LangItem;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tracing::debug;

use super::bundle::on_threads;
use crate::toolchain;

#[cfg(test)]
#[path = "bundle_index_tests.rs"]
mod tests;

const MAGIC: &[u8; 8] = b"FLKBIR02";
const FORMAT_VERSION: u32 = 2;
const HEADER_DOMAIN: &[u8] = b"flick-builtin-ir-index-v2";
const SECTION_DOMAIN: &[u8] = b"flick-builtin-ir-section-v2";
const MAX_HEADER_BYTES: usize = 16 << 20;
const MAX_SECTION_BYTES: usize = 64 << 20;

/// Metadata for one independently addressable stdlib module inside `FLKBIR02`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct ModuleSectionMeta {
    pub ir_offset: u64,
    pub ir_len: u32,
    pub ir_sha256: [u8; 32],
    pub decl_offset: u64,
    pub decl_len: u32,
    pub decl_sha256: [u8; 32],
}

/// Compact per-module optimization summary stored directly in the bundle header.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct ModuleOptSummary {
    pub arities: Vec<(String, usize)>,
    pub exported_values: Vec<String>,
}

/// Self-describing, checksummed index header read once per process.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct IndexedHeader {
    pub format_version: u32,
    pub ir_version: String,
    pub compiler: String,
    pub std_hash: String,
    pub stages_by_class: bool,
    pub count: usize,
    pub names: Vec<String>,
    pub edges: Vec<Vec<usize>>,
    pub sections: Vec<ModuleSectionMeta>,
    pub opt_summaries: Vec<ModuleOptSummary>,
    pub lang: Vec<LangItem>,
}

#[derive(Serialize, Deserialize)]
struct ModuleSection {
    module: ir::Module,
    source_name: String,
    source_text: String,
    alternatives: Vec<ir::NativeAlternative>,
}

fn header_digest(action: &str, header_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(HEADER_DOMAIN);
    for part in [action.as_bytes(), header_bytes] {
        h.update((part.len() as u64).to_le_bytes());
        h.update(part);
    }
    h.finalize().into()
}

fn section_digest(kind: &[u8], idx: usize, payload: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(SECTION_DOMAIN);
    h.update(kind);
    h.update((idx as u64).to_le_bytes());
    h.update((payload.len() as u64).to_le_bytes());
    h.update(payload);
    h.finalize().into()
}

fn cbor_bytes(value: &impl Serialize) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    ciborium::into_writer(value, &mut out).ok()?;
    Some(out)
}

fn compute_edges(modules: &[ir::Module]) -> Vec<Vec<usize>> {
    let places: HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    modules
        .iter()
        .map(|module| {
            let mut named = HashSet::new();
            module.each_referenced_module(&mut |name| {
                if let Some(&idx) = places.get(name) {
                    named.insert(idx);
                }
            });
            let mut out: Vec<usize> = named.into_iter().collect();
            out.sort_unstable();
            out
        })
        .collect()
}

fn compute_opt_summaries(modules: &[ir::Module]) -> Vec<ModuleOptSummary> {
    modules
        .iter()
        .map(|m| {
            let arities = m
                .items
                .iter()
                .filter_map(opt::arity)
                .map(|(n, a)| (n.to_owned(), a))
                .collect();
            let exported_values = m.exports.values.iter().map(|v| v.name.clone()).collect();
            ModuleOptSummary {
                arities,
                exported_values,
            }
        })
        .collect()
}

/// Encodes `bundle` into the `FLKBIR02` random-access indexed archive format.
pub(super) fn encode_indexed(
    bundle: &BuiltinModules,
    std_hash: &str,
    stages_by_class: bool,
    action: &str,
) -> Option<Vec<u8>> {
    let count = bundle.modules.len();
    let workers = count.clamp(1, super::READERS);
    let encoded_parts = on_threads(workers, |worker| {
        let mut out = Vec::new();
        for idx in (worker..count).step_by(workers) {
            let mut module = bundle.modules[idx].clone();
            module.each_span_mut(&mut |span| span.file = FileId::new(0));
            let mut alternatives = bundle.alternatives[idx].clone();
            for alt in &mut alternatives {
                alt.each_span_mut(&mut |span| span.file = FileId::new(0));
            }
            let ir_bytes = cbor_bytes(&ModuleSection {
                module,
                source_name: bundle.sources[idx].name.clone(),
                source_text: bundle.sources[idx].text.clone(),
                alternatives,
            })?;
            let decl_bytes = cbor_bytes(bundle.declarations[idx].as_ref())?;
            out.push((idx, ir_bytes, decl_bytes));
        }
        Some(out)
    })?;

    let mut per_module: Vec<Option<(Vec<u8>, Vec<u8>)>> = (0..count).map(|_| None).collect();
    for bucket in encoded_parts {
        for (idx, ir_bytes, decl_bytes) in bucket {
            per_module[idx] = Some((ir_bytes, decl_bytes));
        }
    }
    let ordered: Vec<(Vec<u8>, Vec<u8>)> = per_module.into_iter().collect::<Option<_>>()?;

    let mut sections = Vec::with_capacity(count);
    let mut payload = Vec::new();
    for (idx, (ir_bytes, decl_bytes)) in ordered.into_iter().enumerate() {
        let ir_offset = u64::try_from(payload.len()).ok()?;
        let ir_len = u32::try_from(ir_bytes.len()).ok()?;
        let ir_sha256 = section_digest(b"ir", idx, &ir_bytes);
        payload.extend_from_slice(&ir_bytes);

        let decl_offset = u64::try_from(payload.len()).ok()?;
        let decl_len = u32::try_from(decl_bytes.len()).ok()?;
        let decl_sha256 = section_digest(b"decl", idx, &decl_bytes);
        payload.extend_from_slice(&decl_bytes);

        sections.push(ModuleSectionMeta {
            ir_offset,
            ir_len,
            ir_sha256,
            decl_offset,
            decl_len,
            decl_sha256,
        });
    }

    let header = IndexedHeader {
        format_version: FORMAT_VERSION,
        ir_version: flick_ir::VERSION.to_owned(),
        compiler: toolchain::COMPILER.to_owned(),
        std_hash: std_hash.to_owned(),
        stages_by_class,
        count,
        names: bundle.modules.iter().map(|m| m.name.clone()).collect(),
        edges: compute_edges(&bundle.modules),
        sections,
        opt_summaries: compute_opt_summaries(&bundle.modules),
        lang: ir::lang_items(),
    };
    let header_bytes = cbor_bytes(&header)?;
    let header_len = u32::try_from(header_bytes.len()).ok()?;
    let h_sha = header_digest(action, &header_bytes);

    let mut out = Vec::with_capacity(8 + 4 + header_bytes.len() + 32 + payload.len());
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&header_len.to_le_bytes());
    out.extend_from_slice(&header_bytes);
    out.extend_from_slice(&h_sha);
    out.extend_from_slice(&payload);
    Some(out)
}

/// Positioned random-access reader for an `FLKBIR02` indexed stdlib bundle.
pub(super) struct IndexedBundleReader {
    path: PathBuf,
    #[cfg(unix)]
    file: Arc<File>,
    payload_base: u64,
    file_len: u64,
    header: IndexedHeader,
}

impl IndexedBundleReader {
    /// Opens `path` and verifies only the index header (~15–25 KiB).
    /// Returns `None` on missing, truncated, corrupted, or mismatched files.
    pub(super) fn open(
        path: &Path,
        action: &str,
        expected_std_hash: &str,
        expected_stages_by_class: bool,
    ) -> Option<Self> {
        let mut file = File::open(path).ok()?;
        let file_len = file.metadata().ok()?.len();
        let mut prefix = [0u8; 12];
        if file.read_exact(&mut prefix).is_err() {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: truncated prefix", path.display()));
            return None;
        }
        if &prefix[..8] != MAGIC {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: bad magic", path.display()));
            return None;
        }
        let header_len = u32::from_le_bytes(prefix[8..12].try_into().ok()?) as usize;
        if header_len == 0 || header_len > MAX_HEADER_BYTES {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: invalid header size {header_len}", path.display()));
            return None;
        }
        let payload_base = 12_u64.checked_add(header_len as u64)?.checked_add(32)?;
        if payload_base > file_len {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: truncated header", path.display()));
            return None;
        }
        let mut header_bytes = vec![0u8; header_len];
        file.read_exact(&mut header_bytes).ok()?;
        let mut stored_sha = [0u8; 32];
        file.read_exact(&mut stored_sha).ok()?;
        if stored_sha != header_digest(action, &header_bytes) {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: header checksum mismatch", path.display()));
            return None;
        }
        let header: IndexedHeader = flick_ir::from_cbor_slice(&header_bytes).ok()?;
        let expected_names: Vec<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
        if header.format_version != FORMAT_VERSION
            || header.ir_version != flick_ir::VERSION
            || header.compiler != toolchain::COMPILER
            || header.std_hash != expected_std_hash
            || header.stages_by_class != expected_stages_by_class
            || header.count != expected_names.len()
            || header.sections.len() != header.count
            || header.edges.len() != header.count
            || header.names.len() != header.count
            || header
                .names
                .iter()
                .zip(&expected_names)
                .any(|(a, b)| a != b)
        {
            debug!(rejected = %format_args!("builtin-ir-v2 {}: header metadata mismatch", path.display()));
            return None;
        }
        debug!(counter = "stdlib.ir.decoded_bytes", count = payload_base);
        debug!(counter = "stdlib.ir.bundle_bytes", max = file_len);
        Some(Self {
            path: path.to_path_buf(),
            #[cfg(unix)]
            file: Arc::new(file),
            payload_base,
            file_len,
            header,
        })
    }

    pub(super) fn edges(&self) -> Vec<Vec<usize>> {
        self.header.edges.clone()
    }

    #[cfg(test)]
    pub(super) fn file_len(&self) -> u64 {
        self.file_len
    }

    fn read_slice(&self, offset: u64, len: u32) -> Option<Vec<u8>> {
        let len_usize = usize::try_from(len).ok()?;
        if len_usize > MAX_SECTION_BYTES {
            return None;
        }
        let abs_start = self.payload_base.checked_add(offset)?;
        let abs_end = abs_start.checked_add(u64::from(len))?;
        if abs_end > self.file_len {
            return None;
        }
        let mut buf = vec![0u8; len_usize];
        #[cfg(unix)]
        {
            self.file.read_exact_at(&mut buf, abs_start).ok()?;
        }
        #[cfg(not(unix))]
        {
            let mut file = File::open(&self.path).ok()?;
            file.seek(SeekFrom::Start(abs_start)).ok()?;
            file.read_exact(&mut buf).ok()?;
        }
        Some(buf)
    }

    fn read_ir_section(&self, idx: usize) -> Option<(ModuleSection, u64)> {
        let meta = self.header.sections.get(idx)?;
        let bytes = self.read_slice(meta.ir_offset, meta.ir_len)?;
        if section_digest(b"ir", idx, &bytes) != meta.ir_sha256 {
            debug!(rejected = %format_args!(
                "builtin-ir-v2 {}: corrupted IR section #{idx} ({})",
                self.path.display(),
                self.header.names[idx]
            ));
            return None;
        }
        let mut section: ModuleSection = flick_ir::from_cbor_slice(&bytes).ok()?;
        if section.module.name != self.header.names[idx] {
            return None;
        }
        if !spans_valid(&mut section) {
            debug!(rejected = %format_args!(
                "builtin-ir-v2 {}: invalid spans in section #{idx} ({})",
                self.path.display(),
                self.header.names[idx]
            ));
            return None;
        }
        Some((section, bytes.len() as u64))
    }

    /// The verified bytes of the declarations of module `idx`.
    fn read_decl_bytes(&self, idx: usize) -> Option<Vec<u8>> {
        let meta = self.header.sections.get(idx)?;
        let bytes = self.read_slice(meta.decl_offset, meta.decl_len)?;
        if section_digest(b"decl", idx, &bytes) != meta.decl_sha256 {
            debug!(rejected = %format_args!(
                "builtin-ir-v2 {}: corrupted declaration section #{idx} ({})",
                self.path.display(),
                self.header.names[idx]
            ));
            return None;
        }
        Some(bytes)
    }

    /// Reads, verifies, and decodes ONLY module `idx` on demand, deferring
    /// declaration CBOR decoding until a caller actually reads `.declarations`.
    pub(super) fn load_module(&self, idx: usize) -> Option<LoweredBuiltin> {
        let (section, ir_bytes) = self.read_ir_section(idx)?;
        let meta = self.header.sections.get(idx)?.clone();
        let abs_decl = self.payload_base.checked_add(meta.decl_offset)?;
        let decl_end = abs_decl.checked_add(u64::from(meta.decl_len))?;
        if decl_end > self.file_len || usize::try_from(meta.decl_len).ok()? > MAX_SECTION_BYTES {
            return None;
        }
        #[cfg(unix)]
        let file = Arc::clone(&self.file);
        #[cfg(not(unix))]
        let path = self.path.clone();
        let declarations = LazyLock::new(Box::new(move || {
            let mut buf = vec![0u8; meta.decl_len as usize];
            #[cfg(unix)]
            let ok = file.read_exact_at(&mut buf, abs_decl).is_ok();
            #[cfg(not(unix))]
            let ok = File::open(&path)
                .and_then(|mut f| {
                    f.seek(SeekFrom::Start(abs_decl))?;
                    f.read_exact(&mut buf)
                })
                .is_ok();
            if ok
                && section_digest(b"decl", idx, &buf) == meta.decl_sha256
                && let Ok(iface) = flick_ir::from_cbor_slice(&buf)
            {
                return Arc::new(iface);
            }
            Arc::new(types::builtins_of(false)[idx].clone())
        }) as Box<dyn FnOnce() -> Arc<Interface> + Send>);
        debug!(counter = "stdlib.ir.decoded_bytes", count = ir_bytes);
        debug!(counter = "stdlib.ir.decoded_modules", count = 1_u64);
        Some(LoweredBuiltin {
            module: section.module,
            source: BuiltinSource {
                name: section.source_name,
                text: section.source_text,
            },
            alternatives: section.alternatives,
            declarations,
        })
    }

    /// Decodes the entire bundle in parallel for callers that still request
    /// every built-in module at once (e.g., `--declarations`).
    pub(super) fn load_all(&self) -> Option<BuiltinModules> {
        let count = self.header.count;
        let workers = count.clamp(1, super::READERS);
        let decoded = on_threads(workers, |worker| {
            let mut out = Vec::new();
            for idx in (worker..count).step_by(workers) {
                let (mut section, ir_bytes) = self.read_ir_section(idx)?;
                let file = FileId::new(u32::try_from(idx).ok()?);
                section.module.each_span_mut(&mut |span| span.file = file);
                for alt in &mut section.alternatives {
                    alt.each_span_mut(&mut |span| span.file = file);
                }
                debug!(counter = "stdlib.ir.decoded_bytes", count = ir_bytes);
                out.push((idx, section, self.read_decl_bytes(idx)?));
            }
            Some(out)
        })?;

        let mut slots: Vec<Option<(ModuleSection, Vec<u8>)>> = (0..count).map(|_| None).collect();
        for bucket in decoded {
            for (idx, section, declared) in bucket {
                slots[idx] = Some((section, declared));
            }
        }
        let mut modules = Vec::with_capacity(count);
        let mut sources = Vec::with_capacity(count);
        let mut alternatives = Vec::with_capacity(count);
        let mut declared = Vec::with_capacity(count);
        for slot in slots {
            let (sec, bytes) = slot?;
            declared.push(bytes);
            modules.push(sec.module);
            sources.push(BuiltinSource {
                name: sec.source_name,
                text: sec.source_text,
            });
            alternatives.push(sec.alternatives);
        }

        Some(BuiltinModules {
            modules,
            sources,
            alternatives,
            // read and verified above: another compiler may remove the file by now
            declarations: LazyLock::new(Box::new(move || {
                (declared.iter())
                    .map(|bytes| {
                        flick_ir::from_cbor_slice(bytes).expect("saved declarations read back")
                    })
                    .collect()
            })),
        })
    }
}

fn spans_valid(section: &mut ModuleSection) -> bool {
    let text = section.source_text.as_str();
    let mut ok = true;
    section.module.each_span(&mut |span| {
        ok &= span.file.index() == 0 && span.start <= span.end && text.get(span.range()).is_some();
    });
    for alt in &mut section.alternatives {
        alt.each_span_mut(&mut |span| {
            ok &= span.file.index() == 0
                && span.start <= span.end
                && text.get(span.range()).is_some();
        });
    }
    ok
}
