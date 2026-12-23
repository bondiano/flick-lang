//! The lowered built-in modules as a program in the IR's CBOR, in chunks
//! that several threads encode and decode at once. What checking each module
//! declared stands apart from them: only the counted lowering of a phrase
//! reads it, so a build leaves it encoded.

use std::sync::{Arc, LazyLock};
use std::thread;

use flick_core::build::{BuiltinModules, BuiltinSource};
use flick_core::iface::Interface;
use flick_core::ir;
use flick_ir::{FileMap, ModuleView, Program, ProgramView};
use serde::{Deserialize, Serialize};
use serde_bytes::{ByteBuf, Bytes};

use super::READERS;
use crate::toolchain;

#[cfg(test)]
mod tests;

#[derive(Serialize)]
struct CachedArchiveOut<'a> {
    ir_version: &'a str,
    compiler: &'a str,
    count: usize,
    chunks: Vec<ByteBuf>,
    declarations: Vec<ByteBuf>,
}

#[derive(Deserialize)]
struct CachedArchiveIn<'a> {
    ir_version: &'a str,
    compiler: &'a str,
    count: usize,
    #[serde(borrow)]
    chunks: Vec<&'a Bytes>,
    #[serde(borrow)]
    declarations: Vec<&'a Bytes>,
}

#[derive(Serialize)]
struct CachedChunkOut<'a> {
    program: ProgramView<'a>,
    sources: Vec<&'a str>,
    alternatives: Vec<&'a [ir::NativeAlternative]>,
}

#[derive(Serialize, Deserialize)]
struct CachedChunk {
    program: Program,
    sources: Vec<String>,
    alternatives: Vec<Vec<ir::NativeAlternative>>,
}

impl CachedChunk {
    fn checked(self, stride: usize, offset: usize) -> Option<Self> {
        if self.program.ir_version != flick_ir::VERSION
            || self.program.compiler != toolchain::COMPILER
            || self.program.files.len() != self.sources.len()
            || self.program.files.len() != self.program.modules.len()
            || self.alternatives.len() != self.program.modules.len()
        {
            return None;
        }
        for (local, module) in self.program.modules.iter().enumerate() {
            let expected_file = local * stride + offset;
            let text = self.sources.get(local)?;
            let mut valid = true;
            module.each_span(&mut |span| {
                valid &= span.file.index() as usize == expected_file
                    && span.start <= span.end
                    && text.get(span.range()).is_some();
            });
            if !valid {
                return None;
            }
        }
        Some(self)
    }
}

/// What `make` gives for each of `parts`, each made on its own thread.
fn on_threads<T: Send>(parts: usize, make: impl Fn(usize) -> Option<T> + Sync) -> Option<Vec<T>> {
    let make = &make;
    thread::scope(|scope| {
        let handles: Vec<_> = (0..parts)
            .map(|part| {
                thread::Builder::new()
                    .spawn_scoped(scope, move || make(part))
                    .map_err(|_| part)
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(thread) => thread.join().ok()?,
                // a thread the system refuses is work this one does
                Err(part) => make(part),
            })
            .collect()
    })
}

fn encoded(value: &impl Serialize) -> Option<ByteBuf> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes).ok()?;
    Some(ByteBuf::from(bytes))
}

pub(super) fn encode_modules(bundle: &BuiltinModules) -> Option<Vec<u8>> {
    let count = bundle.modules.len();
    let stride = count.clamp(1, READERS);
    let lang = ir::lang_items();
    let chunks = on_threads(stride, |offset| {
        let mut files = Vec::new();
        let mut modules = Vec::new();
        let mut sources = Vec::new();
        let mut alternatives = Vec::new();
        for idx in (offset..count).step_by(stride) {
            files.push(bundle.sources[idx].name.clone());
            modules.push(ModuleView {
                module: &bundle.modules[idx],
                builtin: bundle.modules[idx].builtin,
                files: FileMap::Identity,
            });
            sources.push(bundle.sources[idx].text.as_str());
            alternatives.push(bundle.alternatives[idx].as_slice());
        }
        encoded(&CachedChunkOut {
            program: ProgramView {
                ir_version: flick_ir::VERSION.into(),
                compiler: toolchain::COMPILER.into(),
                files,
                modules,
                lang: if offset == 0 {
                    lang.clone()
                } else {
                    Vec::new()
                },
            },
            sources,
            alternatives,
        })
    })?;
    let declarations = on_threads(stride, |offset| {
        let declared = bundle.declarations.iter().skip(offset).step_by(stride);
        encoded(&declared.map(AsRef::as_ref).collect::<Vec<&Interface>>())
    })?;
    let archive = CachedArchiveOut {
        ir_version: flick_ir::VERSION,
        compiler: toolchain::COMPILER,
        count,
        chunks,
        declarations,
    };
    encoded(&archive).map(ByteBuf::into_vec)
}

/// The declarations `parts` hold, `count` of them in the order of the modules.
fn decode_declarations(parts: &[ByteBuf], count: usize) -> Option<Vec<Arc<Interface>>> {
    let mut read: Vec<_> = on_threads(parts.len(), |part| {
        flick_ir::from_cbor_slice::<Vec<Arc<Interface>>>(&parts[part]).ok()
    })?
    .into_iter()
    .map(Vec::into_iter)
    .collect();
    let declarations: Option<Vec<_>> = (0..count).map(|i| read[i % parts.len()].next()).collect();
    declarations.filter(|_| read.iter().all(|part| part.len() == 0))
}

pub(super) fn decode_modules(bytes: &[u8]) -> Option<BuiltinModules> {
    let archive: CachedArchiveIn<'_> = flick_ir::from_cbor_slice(bytes).ok()?;
    if archive.ir_version != flick_ir::VERSION
        || archive.compiler != toolchain::COMPILER
        || archive.chunks.is_empty()
        || archive.declarations.len() != archive.chunks.len()
    {
        return None;
    }
    let stride = archive.chunks.len();
    let count = archive.count;
    let decoded = on_threads(stride, |offset| {
        let chunk: CachedChunk = flick_ir::from_cbor_slice(archive.chunks[offset].as_ref()).ok()?;
        chunk.checked(stride, offset)
    })?;

    let total: usize = decoded.iter().map(|c| c.program.modules.len()).sum();
    if total != count {
        return None;
    }

    let mut modules = Vec::with_capacity(count);
    let mut sources = Vec::with_capacity(count);
    let mut alternatives = Vec::with_capacity(count);
    let mut iters: Vec<_> = decoded
        .into_iter()
        .map(|chunk| {
            (
                chunk.program.modules.into_iter(),
                chunk.program.files.into_iter(),
                chunk.sources.into_iter(),
                chunk.alternatives.into_iter(),
            )
        })
        .collect();
    for idx in 0..count {
        let slot = &mut iters[idx % stride];
        modules.push(slot.0.next()?);
        sources.push(BuiltinSource {
            name: slot.1.next()?,
            text: slot.2.next()?,
        });
        alternatives.push(slot.3.next()?);
    }

    let declared: Vec<ByteBuf> = (archive.declarations.iter())
        .map(|part| ByteBuf::from(part.to_vec()))
        .collect();
    Some(BuiltinModules {
        modules,
        sources,
        alternatives,
        // the checksum of the file covers them, and this binary wrote them
        declarations: LazyLock::new(Box::new(move || {
            decode_declarations(&declared, count).expect("saved declarations read back")
        })),
    })
}
