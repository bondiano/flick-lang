//! The bytes a host keeps of a module's IR: first what a build asks of every
//! module, then the code.

use std::sync::{Arc, OnceLock};

use flick_ir::{Exports, FileMap, ModuleFacts, ModuleRef, ModuleView};
use serde::{Deserialize, Serialize};

use super::{Facts, ModuleIr, Shared};
use crate::iface::{Abi, Print};
use crate::ir::Module;
use crate::project::deep_json::{DEEPEST, from_json, nesting, read};
use crate::project::target_preflight::ModuleUses;
use crate::source::{FileId, Span};

/// The code of a module as it was kept, with what is said beside it.
pub(super) struct Code {
    pub(super) name: String,
    pub(super) package: Option<String>,
    pub(super) builtin: bool,
    pub(super) exports: Exports,
    /// The bytes that [`decode`] took, whose last `length` are the code.
    bytes: Arc<Vec<u8>>,
    length: usize,
    depth: usize,
    /// The file of the module, which its code leaves out.
    pub(super) file: FileId,
}

impl Code {
    fn json(&self) -> &[u8] {
        &self.bytes[self.bytes.len() - self.length..]
    }

    pub(super) fn read(&self) -> Module {
        let mut module: Module =
            from_json(self.json(), self.depth).expect("the code this compiler kept");
        module.each_span_mut(&mut |span| span.file = self.file);
        module
    }

    /// Whether the text of the code has `name` in it.
    pub(super) fn mentions(&self, name: &str) -> bool {
        str::from_utf8(self.json()).is_ok_and(|code| code.contains(name))
    }
}

#[derive(Serialize, Deserialize)]
struct Head {
    name: String,
    package: Option<String>,
    builtin: bool,
    exports: Exports,
    walked: ModuleFacts,
    uses: ModuleUses,
    inline: Box<[String]>,
    abi: Option<Abi>,
    print: Option<Print>,
    depth: usize,
    digest: [u8; 32],
}

/// The module in `file` as bytes, which do not name the file; `None` when it
/// has a span in another one or nests deeper than [`DEEPEST`].
pub(crate) fn encode(ir: &ModuleIr, file: FileId) -> Option<Vec<u8>> {
    if ir.files().iter().any(|named| *named != file) {
        return None;
    }
    let code = code(ir);
    let depth = nesting(&code);
    if depth > DEEPEST {
        return None;
    }
    let mut exports = ir.exports().clone();
    for span in places(&mut exports) {
        span.file = FileId::default();
    }
    let head = Head {
        name: ir.name().to_owned(),
        package: ir.package().map(str::to_owned),
        builtin: ir.builtin(),
        exports,
        walked: ir.facts().clone(),
        uses: ir.uses().clone(),
        inline: ir.inline_types().into(),
        abi: ir.0.facts.abi.get().cloned(),
        print: ir.0.facts.print.get().copied(),
        depth,
        digest: *(ir.0.digest).get_or_init(|| *blake3::hash(&code).as_bytes()),
    };
    let head = serde_json::to_vec(&head).ok()?;
    let mut out = u32::try_from(head.len()).ok()?.to_le_bytes().to_vec();
    out.extend(head);
    out.extend(code);
    Some(out)
}

/// The places in the source that the exports of a module name.
fn places(exports: &mut Exports) -> impl Iterator<Item = &mut Span> {
    let host = exports.host.iter_mut().map(|export| &mut export.span);
    host.chain((exports.no_alloc.iter_mut()).map(|demand| &mut demand.span))
}

/// The module as bytes, with its files numbered as its spans first name them:
/// the same whatever other files a run has.
fn code(ir: &ModuleIr) -> Vec<u8> {
    let files = (ir.files().into_iter().zip(0..)).map(|(file, at)| (file, FileId::new(at)));
    let view = ModuleView {
        module: ModuleRef::Ready(ir),
        files: FileMap::Map(files.collect()),
        builtin: ir.builtin(),
    };
    serde_json::to_vec(&view).expect("a module as JSON")
}

impl ModuleIr {
    /// A digest of the code and of the places in the source it names, known
    /// without reading the code of a module from a store.
    pub fn id(&self) -> &[u8; 32] {
        (self.0.digest).get_or_init(|| *blake3::hash(&code(self)).as_bytes())
    }
}

/// The module that [`encode`] gave the last `length` of `bytes` for, now in
/// `file`.
pub(crate) fn decode(bytes: Arc<Vec<u8>>, length: usize, file: FileId) -> Option<ModuleIr> {
    let saved = &bytes[bytes.len().checked_sub(length)?..];
    let (length, rest) = saved.split_first_chunk()?;
    let length = usize::try_from(u32::from_le_bytes(*length)).ok()?;
    let (head, code) = rest.split_at_checked(length)?;
    let mut head: Head = read(head).ok()?;
    for span in places(&mut head.exports) {
        span.file = file;
    }
    let length = code.len();
    Some(ModuleIr(Arc::new(Shared {
        code: OnceLock::new(),
        saved: Some(Code {
            name: head.name,
            package: head.package,
            builtin: head.builtin,
            exports: head.exports,
            bytes,
            length,
            depth: head.depth,
            file,
        }),
        facts: Facts {
            walked: head.walked.into(),
            uses: head.uses.into(),
            inline: head.inline.into(),
            abi: head.abi.map_or_default(OnceLock::from),
            print: head.print.map_or_default(OnceLock::from),
        },
        digest: head.digest.into(),
    })))
}
