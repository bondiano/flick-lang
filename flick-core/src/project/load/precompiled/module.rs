//! The checked modules of a package as bytes: first what a run asks of every
//! module it takes, then the interfaces and the code of each, read when
//! something looks into them.

use std::ops::{Deref, Range};
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, OnceLock};

use flick_plugin::ProjectionFact;
use serde::{Deserialize, Serialize};

use super::hash;
use crate::project::load::Compiled;
use crate::project::load::checking::exported_digest;
use crate::project::{KeptInterface, ModuleIr, deep_json, module_ir};
use crate::query::Fingerprint;
use crate::source::FileId;

/// A module of a source package as a run checked and lowered it.
#[derive(Clone)]
pub struct CachedModule {
    told: Arc<Told>,
    pub interface: KeptInterface,
    /// Every top-level entity with its type, for the reference model.
    pub(super) declarations: KeptInterface,
    /// The bytes of its code, and where in them it is.
    code: (Arc<Vec<u8>>, Range<usize>),
    ir: OnceLock<ModuleIr>,
}

/// What a run asks of every module it takes.
#[derive(Serialize, Deserialize)]
pub struct Told {
    pub name: String,
    /// Its path under the source directory of its package.
    pub path: PathBuf,
    pub imports: Vec<String>,
    /// The digest of what importers read of the interface.
    pub(super) digest: Fingerprint,
    /// A hash of the text it was checked from, which its spans point into.
    pub(super) source: u64,
    /// That text, for portable template instantiation and source-map
    /// locations when the immutable package's original files are unavailable.
    /// A template has its own.
    pub(in crate::project::load) source_text: Option<String>,
    /// Target-facing facts projected by plugins for this module.
    pub(super) projections: Vec<ProjectionFact>,
}

impl Deref for CachedModule {
    type Target = Told;

    fn deref(&self) -> &Told {
        &self.told
    }
}

impl CachedModule {
    /// `compiled`, checked from `text`, to save, unless its IR has spans in
    /// another file.
    pub(super) fn of(compiled: &Compiled, dir: &Path, text: &str) -> Option<Self> {
        // a build asks for both, and finds them without reading the code
        compiled.ir.abi(&compiled.interface);
        // one that cannot be published is an error of a build
        let _ = compiled.ir.print(&compiled.interface);
        let code = Arc::new(module_ir::encode(&compiled.ir, compiled.file)?);
        let all = 0..code.len();
        Some(Self {
            told: Arc::new(Told {
                name: compiled.name.clone(),
                path: compiled.path.strip_prefix(dir).ok()?.to_path_buf(),
                imports: compiled.imports.clone(),
                digest: exported_digest(&compiled.interface),
                source: hash(text),
                source_text: (compiled.interface.template.is_none()).then(|| text.to_owned()),
                projections: compiled.projections.clone(),
            }),
            interface: compiled.interface.clone(),
            declarations: compiled.declarations.clone(),
            code: (code, all),
            ir: OnceLock::new(),
        })
    }

    /// Its IR with the spans in file 0.
    pub(in crate::project::load) fn ir(&self) -> &ModuleIr {
        self.ir.get_or_init(|| self.ir_in(FileId::default()))
    }

    pub(super) fn ir_in(&self, file: FileId) -> ModuleIr {
        let (bytes, at) = &self.code;
        module_ir::decode(Arc::clone(bytes), at.clone(), file).expect("the code this compiler kept")
    }

    /// The modules of a package as bytes: after the length of the list of what
    /// each tells, with the lengths of its parts, that list and the parts.
    pub fn encode(modules: &[Self]) -> Option<Vec<u8>> {
        let (mut list, mut parts) = (Vec::new(), Vec::new());
        for module in modules {
            let (bytes, at) = &module.code;
            let own = [module.interface.encode()?, module.declarations.encode()?];
            let code = bytes.get(at.clone())?;
            list.push((&*module.told, [own[0].len(), own[1].len(), code.len()]));
            parts.extend(own.concat());
            parts.extend_from_slice(code);
        }
        let list = serde_json::to_vec(&list).ok()?;
        let mut out = u32::try_from(list.len()).ok()?.to_le_bytes().to_vec();
        out.extend(list);
        out.extend(parts);
        Some(out)
    }

    /// The modules that [`Self::encode`] gave `bytes` for; `None` for other
    /// bytes, or when a module is not under the directory of its package.
    pub fn decode(bytes: Vec<u8>) -> Option<Vec<Self>> {
        let bytes = Arc::new(bytes);
        let (length, rest) = bytes.split_first_chunk()?;
        let length = usize::try_from(u32::from_le_bytes(*length)).ok()?;
        let (list, parts) = rest.split_at_checked(length)?;
        let list: Vec<(Told, [usize; 3])> = deep_json::read(list).ok()?;
        let mut at = bytes.len() - parts.len();
        let modules = list.into_iter().map(|(told, lengths)| {
            let inside = |part| matches!(part, Component::Normal(_));
            if told.path.as_os_str().is_empty() || !told.path.components().all(inside) {
                return None;
            }
            let mut part = |length: usize| {
                let start = at;
                at = at.checked_add(length)?;
                (at <= bytes.len()).then_some(start..at)
            };
            let [interface, declarations, code] = lengths.map(&mut part);
            Some(Self {
                told: Arc::new(told),
                interface: KeptInterface::decode_at(&bytes, interface?)?,
                declarations: KeptInterface::decode_at(&bytes, declarations?)?,
                code: (Arc::clone(&bytes), code?),
                ir: OnceLock::new(),
            })
        });
        modules.collect()
    }
}
