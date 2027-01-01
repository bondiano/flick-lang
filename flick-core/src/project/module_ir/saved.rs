//! The bytes a host keeps of a module's IR: first what a build asks of every
//! module, then the code.

use std::panic::resume_unwind;
use std::sync::{Arc, OnceLock};
use std::thread::Builder;
use std::{iter, thread};

use flick_ir::{Exports, FileMap, ModuleFacts, ModuleRef, ModuleView};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::Deserializer;

use super::{Facts, ModuleIr, Shared};
use crate::iface::Abi;
use crate::ir::Module;
use crate::project::target_preflight::ModuleUses;
use crate::source::{FileId, Span};

/// The code of a module as it was kept, with what is said beside it.
pub(super) struct Code {
    pub(super) name: String,
    pub(super) package: Option<String>,
    pub(super) builtin: bool,
    pub(super) exports: Exports,
    /// The bytes that [`decode`] took, whose last `length` are the code.
    bytes: Vec<u8>,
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
/// `file`; `None` for other bytes, as nobody can answer for damaged code once
/// it is read.
pub(crate) fn decode(bytes: Vec<u8>, length: usize, file: FileId) -> Option<ModuleIr> {
    let saved = &bytes[bytes.len().checked_sub(length)?..];
    let (length, rest) = saved.split_first_chunk()?;
    let length = usize::try_from(u32::from_le_bytes(*length)).ok()?;
    let (head, code) = rest.split_at_checked(length)?;
    let mut head: Head = serde_json::from_slice(head).ok()?;
    if *blake3::hash(code).as_bytes() != head.digest {
        return None;
    }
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
        },
        digest: head.digest.into(),
    })))
}

/// How deep the code of a kept module may nest: some 10,000 operators in a
/// row.
const DEEPEST: usize = 40_000;

/// How deep JSON may nest to be read on the stack of any thread.
const SHALLOW: usize = 120;

/// The stack that a level of nesting takes at most, in a debug build.
const LEVEL: usize = 32 << 10;

/// How deep the values of `json` nest.
fn nesting(json: &[u8]) -> usize {
    let (mut depth, mut deepest) = (0_usize, 0);
    let mut bytes = json.iter();
    while let Some(byte) = bytes.next() {
        match byte {
            b'[' | b'{' => {
                depth += 1;
                deepest = deepest.max(depth);
            }
            b']' | b'}' => depth -= 1,
            b'"' => {
                let inside = iter::from_fn(|| match bytes.next() {
                    Some(b'\\') => bytes.next(),
                    byte => byte.filter(|byte| **byte != b'"'),
                });
                inside.for_each(drop);
            }
            _ => {}
        }
    }
    deepest
}

/// Reads `json`, which nests `depth` deep, on a stack with room for that.
fn from_json<T: DeserializeOwned + Send>(json: &[u8], depth: usize) -> serde_json::Result<T> {
    let read = || {
        let mut from = Deserializer::from_slice(json);
        from.disable_recursion_limit();
        T::deserialize(&mut from)
    };
    if depth <= SHALLOW {
        return read();
    }
    thread::scope(|scope| {
        Builder::new()
            .stack_size(depth * LEVEL)
            .spawn_scoped(scope, read)
            .expect("a thread for deep code")
            .join()
            .unwrap_or_else(|panic| resume_unwind(panic))
    })
}
