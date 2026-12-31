//! Writes the index of the lowered built-in modules, whole or with only some
//! of them made anew.

use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use flick_core::build::{BuiltinModules, BuiltinSource, LoweredBuiltin};
use flick_core::iface::Interface;
use flick_core::source::FileId;
use flick_core::types::BuiltinRead;
use flick_core::{ir, opt, types};
use serde::Serialize;

use super::bundle::on_threads;
use super::bundle_index::{
    FORMAT_VERSION, IndexedHeader, MAGIC, ModuleOptSummary, ModuleSection, ModuleSectionMeta,
    header_digest, section_digest,
};
use super::{READERS, implicit_hash};
use crate::toolchain;

/// A module as the index holds it.
pub(super) struct Encoded {
    pub name: String,
    pub edges: Vec<usize>,
    pub opt: ModuleOptSummary,
    pub ir: Vec<u8>,
    pub ir_sha256: [u8; 32],
    pub decl: Vec<u8>,
    pub decl_sha256: [u8; 32],
}

fn cbor_bytes(value: &impl Serialize) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    ciborium::into_writer(value, &mut out).ok()?;
    Some(out)
}

/// The places of the built-in modules by their names.
pub(super) fn places() -> HashMap<&'static str, usize> {
    let names = types::builtin_sources().iter().enumerate();
    names.map(|(i, (name, _))| (*name, i)).collect()
}

impl Encoded {
    fn of(
        idx: usize,
        module: &ir::Module,
        source: &BuiltinSource,
        alternatives: &[ir::NativeAlternative],
        declarations: &Interface,
        places: &HashMap<&str, usize>,
    ) -> Option<Self> {
        let mut edges = BTreeSet::new();
        module.each_referenced_module(&mut |name| edges.extend(places.get(name)));
        let opt = ModuleOptSummary {
            arities: (module.items.iter().filter_map(opt::arity))
                .map(|(name, arity)| (name.to_owned(), arity))
                .collect(),
            exported_values: module
                .exports
                .values
                .iter()
                .map(|v| v.name.clone())
                .collect(),
        };
        let name = module.name.clone();
        let mut module = module.clone();
        module.each_span_mut(&mut |span| span.file = FileId::new(0));
        let mut alternatives = alternatives.to_vec();
        for alternative in &mut alternatives {
            alternative.each_span_mut(&mut |span| span.file = FileId::new(0));
        }
        let ir = cbor_bytes(&ModuleSection {
            module,
            source_name: source.name.clone(),
            source_text: source.text.clone(),
            alternatives,
        })?;
        let decl = cbor_bytes(declarations)?;
        Some(Self {
            name,
            edges: edges.into_iter().collect(),
            opt,
            ir_sha256: section_digest(b"ir", idx, &ir),
            ir,
            decl_sha256: section_digest(b"decl", idx, &decl),
            decl,
        })
    }

    /// Module `idx` of the built-in ones, lowered alone.
    pub(super) fn of_lowered(
        idx: usize,
        lowered: &LoweredBuiltin,
        places: &HashMap<&str, usize>,
    ) -> Option<Self> {
        let LoweredBuiltin {
            module,
            source,
            alternatives,
            declarations,
        } = lowered;
        Self::of(idx, module, source, alternatives, declarations, places)
    }
}

/// What `make` gives for each of the first `count` places, made on several
/// threads.
pub(super) fn each_place<T: Send>(
    count: usize,
    make: impl Fn(usize) -> Option<T> + Sync,
) -> Option<Vec<T>> {
    let workers = count.clamp(1, READERS);
    let parts = on_threads(workers, |worker| {
        let places = (worker..count).step_by(workers);
        places.map(&make).collect::<Option<Vec<T>>>()
    })?;
    let mut parts: Vec<_> = parts.into_iter().map(Vec::into_iter).collect();
    (0..count).map(|i| parts[i % workers].next()).collect()
}

/// Encodes `bundle` into the `FLKBIR02` random-access indexed archive format.
pub(super) fn encode_indexed(
    bundle: &BuiltinModules,
    stages_by_class: bool,
    action: &str,
) -> Option<Vec<u8>> {
    let places = places();
    // decoded on this thread, before several read them
    let declarations: &[Arc<Interface>] = &bundle.declarations;
    let modules = each_place(bundle.modules.len(), |i| {
        Encoded::of(
            i,
            &bundle.modules[i],
            &bundle.sources[i],
            &bundle.alternatives[i],
            &declarations[i],
            &places,
        )
    })?;
    let reads = types::builtin_reads(stages_by_class).unwrap_or_default();
    assemble(modules, reads, stages_by_class, action)
}

/// The index of `modules`, all the built-in ones in their order, whose checks
/// read `reads`.
pub(super) fn assemble(
    modules: Vec<Encoded>,
    reads: &[BuiltinRead],
    stages_by_class: bool,
    action: &str,
) -> Option<Vec<u8>> {
    let mut header = IndexedHeader {
        format_version: FORMAT_VERSION,
        ir_version: flick_ir::VERSION.to_owned(),
        compiler: toolchain::COMPILER.to_owned(),
        std_hash: implicit_hash().to_owned(),
        stages_by_class,
        count: modules.len(),
        names: Vec::new(),
        reads: reads.to_vec(),
        edges: Vec::new(),
        sections: Vec::new(),
        opt_summaries: Vec::new(),
        lang: ir::lang_items(),
    };
    let mut payload = Vec::new();
    let mut add = |bytes: Vec<u8>| {
        let place = (
            u64::try_from(payload.len()).ok()?,
            u32::try_from(bytes.len()).ok()?,
        );
        payload.extend(bytes);
        Some(place)
    };
    for module in modules {
        let (ir_offset, ir_len) = add(module.ir)?;
        let (decl_offset, decl_len) = add(module.decl)?;
        header.names.push(module.name);
        header.edges.push(module.edges);
        header.opt_summaries.push(module.opt);
        header.sections.push(ModuleSectionMeta {
            ir_offset,
            ir_len,
            ir_sha256: module.ir_sha256,
            decl_offset,
            decl_len,
            decl_sha256: module.decl_sha256,
        });
    }
    let header = cbor_bytes(&header)?;
    let mut out = Vec::with_capacity(MAGIC.len() + 4 + header.len() + 32 + payload.len());
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&u32::try_from(header.len()).ok()?.to_le_bytes());
    out.extend_from_slice(&header);
    out.extend_from_slice(&header_digest(action, &header));
    out.extend_from_slice(&payload);
    Some(out)
}
