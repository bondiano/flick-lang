//! What a host keeps of the project's modules between processes.

#[cfg(test)]
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;
#[cfg(test)]
use std::sync::Mutex;

#[cfg(test)]
use super::ModuleCache;
use super::queries::{Body, Kept};
use super::{Checking, Diagnostic, FileId, IFACE_VERSION};
use crate::project::{KeptInterface, module_ir};
use crate::query::{Fingerprint, Values};

/// Where a host keeps what the checks of a project found, by names, and the
/// values of its answers.
/// The core gives and takes bytes, and does no I/O itself.
pub struct ModuleStore {
    /// The compiler, as the host identifies it.
    pub salt: String,
    /// What was last saved under a name, if anything: a graph, or what the
    /// texts of a project say of their modules.
    pub load: Box<Load>,
    /// Saves something under a name; a failure only means the work is done
    /// again.
    pub save: Box<Save>,
    pub values: Box<dyn Values + Send>,
}

pub type Load = dyn Fn(&str) -> Option<Vec<u8>> + Send + Sync;

pub type Save = dyn Fn(&str, &[u8]) + Send + Sync;

/// The start of the names of all graphs of the project at `root`.
pub fn graphs_of(root: &Path) -> String {
    format!("{}-", Fingerprint::of(root.as_os_str().as_encoded_bytes()))
}

impl Checking<'_> {
    /// Names the graph of the commands that share answers: of one project,
    /// compiler and kind of check. `None` for modules without a project.
    pub(super) fn graph_name(&self, store: &ModuleStore) -> Option<String> {
        let root = &self.project?.root;
        let kind = self.kind_of_check(store, &root.to_string_lossy());
        Some(graphs_of(root) + &kind)
    }

    /// Names what `store` keeps `of` something for one compiler and kind of
    /// check.
    pub(super) fn kind_of_check(&self, store: &ModuleStore, of: &str) -> String {
        let backend = self.env_ctx.foreign_backend_for(None);
        let parts = [
            store.salt.as_bytes(),
            &IFACE_VERSION.to_le_bytes(),
            flick_ir::VERSION.as_bytes(),
            of.as_bytes(),
            &[u8::from(self.stages_by_class)],
            &serde_json::to_vec(&backend).unwrap_or_default(),
        ]
        .map(<[u8]>::to_vec);
        Fingerprint::of_parts(parts.iter().map(Vec::as_slice)).to_string()
    }
}

/// The warnings of the module in `file` with their spans in file 0, in no bytes
/// when there are none; `None` when one has a span in another file.
pub(super) fn encode_warnings(file: FileId, warnings: &[Diagnostic]) -> Option<Vec<u8>> {
    if warnings.is_empty() {
        return Some(Vec::new());
    }
    let mut warnings = warnings.to_vec();
    let mut own = true;
    for warning in &mut warnings {
        warning.each_span_mut(&mut |span| {
            own &= span.file == file;
            span.file = FileId::default();
        });
    }
    own.then(|| serde_json::to_vec(&warnings).ok()).flatten()
}

pub(super) fn decode_warnings(file: FileId, bytes: &[u8]) -> Option<Vec<Diagnostic>> {
    if bytes.is_empty() {
        return Some(Vec::new());
    }
    let mut warnings: Vec<Diagnostic> = serde_json::from_slice(bytes).ok()?;
    for warning in &mut warnings {
        warning.each_span_mut(&mut |span| span.file = file);
    }
    Some(warnings)
}

/// A lowered module with its spans in file 0: after the lengths of both, its
/// declarations and what plugins say of it, then its IR, if any. `None` for
/// one that says why it is not lowered, has proofs, or spans in another file.
pub(super) fn encode_body(body: &Body) -> Option<Vec<u8>> {
    if !body.refused.is_empty() || !body.proofs.is_empty() {
        return None;
    }
    let parts = [
        serde_json::to_vec(&*body.declarations).ok()?,
        serde_json::to_vec(&body.projections).ok()?,
    ];
    let mut out = Vec::new();
    for part in &parts {
        out.extend(u32::try_from(part.len()).ok()?.to_le_bytes());
    }
    out.extend(parts.concat());
    if let Some(ir) = body.ir.get() {
        out.extend(module_ir::encode(&ir, body.file)?);
    }
    Some(out)
}

pub(super) fn decode_body(file: FileId, bytes: Vec<u8>) -> Option<Body> {
    let (lengths, _) = bytes.as_chunks();
    let length = |at: usize| usize::try_from(u32::from_le_bytes(*lengths.get(at)?)).ok();
    let declared = 8..length(0)?.checked_add(8)?;
    let projected = declared.end..length(1)?.checked_add(declared.end)?;
    let projections = serde_json::from_slice(bytes.get(projected.clone())?).ok()?;
    let bytes = Arc::new(bytes);
    let code = projected.end..bytes.len();
    let ir = match code.len() {
        0 => None,
        _ => Some(module_ir::decode(Arc::clone(&bytes), code, file)?),
    };
    Some(Body {
        file,
        ir: Kept::new(ir),
        declarations: KeptInterface::saved(bytes, declared),
        proofs: Vec::new(),
        projections,
        refused: Vec::new(),
    })
}

/// What a host keeps between processes, in a test: graphs by name and
/// values by the hash of their bytes.
#[cfg(test)]
pub(in crate::project::load) type Saved = Arc<Mutex<BTreeMap<String, Vec<u8>>>>;

#[cfg(test)]
struct SavedValues(Saved);

#[cfg(test)]
impl Values for SavedValues {
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>> {
        let saved = self.0.lock().expect("the store");
        let bytes = saved.get(&format!("{id:?}"))?;
        (blake3::hash(bytes).as_bytes() == id).then(|| bytes.clone())
    }

    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]> {
        let id = *blake3::hash(bytes).as_bytes();
        let mut saved = self.0.lock().expect("the store");
        saved.insert(format!("{id:?}"), bytes.to_vec());
        Some(id)
    }
}

#[cfg(test)]
impl ModuleCache {
    /// The cache of a process that finds what earlier ones left in `saved`,
    /// and says what it took.
    pub(in crate::project::load) fn of_process(salt: &str, saved: &Saved) -> Self {
        let (reader, writer) = (Arc::clone(saved), Arc::clone(saved));
        let mut cache = Self::stored(ModuleStore {
            salt: salt.to_owned(),
            load: Box::new(move |name| reader.lock().expect("the store").get(name).cloned()),
            save: Box::new(move |name, bytes| {
                (writer.lock().expect("the store")).insert(name.to_owned(), bytes.to_vec());
            }),
            values: Box::new(SavedValues(Arc::clone(saved))),
        });
        cache.explain(true);
        cache
    }

    /// How many modules the last run took from the store.
    #[cfg(feature = "ide")]
    pub(in crate::project::load) fn taken(&self) -> usize {
        let reasons = self.reasons();
        reasons
            .iter()
            .filter(|(_, reason)| reason == "taken from the store")
            .count()
    }
}
