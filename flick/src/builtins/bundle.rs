//! The lowered built-in modules as a program in the IR's CBOR, in chunks
//! that several threads encode and decode at once.

use std::sync::Arc;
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
}

#[derive(Deserialize)]
struct CachedArchiveIn<'a> {
    ir_version: &'a str,
    compiler: &'a str,
    count: usize,
    #[serde(borrow)]
    chunks: Vec<&'a Bytes>,
}

#[derive(Serialize)]
struct CachedChunkOut<'a> {
    program: ProgramView<'a>,
    sources: Vec<&'a str>,
    alternatives: Vec<&'a [ir::NativeAlternative]>,
    declarations: Vec<&'a Interface>,
}

#[derive(Serialize, Deserialize)]
struct CachedChunk {
    program: Program,
    sources: Vec<String>,
    alternatives: Vec<Vec<ir::NativeAlternative>>,
    declarations: Vec<Interface>,
}

impl CachedChunk {
    fn checked(self, stride: usize, offset: usize) -> Option<Self> {
        let declared = self.declarations.iter().map(|d| &d.module);
        if self.program.ir_version != flick_ir::VERSION
            || self.program.compiler != toolchain::COMPILER
            || self.program.files.len() != self.sources.len()
            || self.program.files.len() != self.program.modules.len()
            || self.alternatives.len() != self.program.modules.len()
            || !declared.eq(self.program.modules.iter().map(|m| &m.name))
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

pub(super) fn encode_modules(bundle: &BuiltinModules) -> Option<Vec<u8>> {
    let count = bundle.modules.len();
    let stride = count.clamp(1, READERS);
    let lang = ir::lang_items();
    let encode_chunk = |offset: usize| -> Option<ByteBuf> {
        let mut files = Vec::new();
        let mut modules = Vec::new();
        let mut sources = Vec::new();
        let mut alternatives = Vec::new();
        let mut declarations = Vec::new();
        for idx in (offset..count).step_by(stride) {
            files.push(bundle.sources[idx].name.clone());
            modules.push(ModuleView {
                module: &bundle.modules[idx],
                builtin: bundle.modules[idx].builtin,
                files: FileMap::Identity,
            });
            sources.push(bundle.sources[idx].text.as_str());
            alternatives.push(bundle.alternatives[idx].as_slice());
            declarations.push(bundle.declarations[idx].as_ref());
        }
        let chunk = CachedChunkOut {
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
            declarations,
        };
        let mut bytes = Vec::new();
        ciborium::into_writer(&chunk, &mut bytes).ok()?;
        Some(ByteBuf::from(bytes))
    };

    let chunks = thread::scope(|scope| {
        let handles: Vec<_> = (0..stride)
            .map(|offset| {
                thread::Builder::new()
                    .spawn_scoped(scope, move || encode_chunk(offset))
                    .map_err(|_| offset)
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(reader) => reader.join().ok()?,
                Err(offset) => encode_chunk(offset),
            })
            .collect::<Option<Vec<_>>>()
    })?;

    let archive = CachedArchiveOut {
        ir_version: flick_ir::VERSION,
        compiler: toolchain::COMPILER,
        count,
        chunks,
    };
    let mut bytes = Vec::new();
    ciborium::into_writer(&archive, &mut bytes).ok()?;
    Some(bytes)
}

pub(super) fn decode_modules(bytes: &[u8]) -> Option<BuiltinModules> {
    let archive: CachedArchiveIn<'_> = flick_ir::from_cbor_slice(bytes).ok()?;
    if archive.ir_version != flick_ir::VERSION
        || archive.compiler != toolchain::COMPILER
        || archive.chunks.is_empty()
    {
        return None;
    }
    let stride = archive.chunks.len();
    let count = archive.count;
    let decode_chunk = |offset: usize, slice: &[u8]| -> Option<CachedChunk> {
        let chunk: CachedChunk = flick_ir::from_cbor_slice(slice).ok()?;
        chunk.checked(stride, offset)
    };
    let decoded: Vec<CachedChunk> = thread::scope(|scope| {
        let handles: Vec<_> = archive
            .chunks
            .iter()
            .enumerate()
            .map(|(offset, slice)| {
                let slice: &[u8] = slice.as_ref();
                thread::Builder::new()
                    .spawn_scoped(scope, move || decode_chunk(offset, slice))
                    .map_err(|_| (offset, slice))
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(reader) => reader.join().ok()?,
                Err((offset, slice)) => decode_chunk(offset, slice),
            })
            .collect::<Option<Vec<_>>>()
    })?;

    let total: usize = decoded.iter().map(|c| c.program.modules.len()).sum();
    if total != count {
        return None;
    }

    let mut modules = Vec::with_capacity(count);
    let mut sources = Vec::with_capacity(count);
    let mut alternatives = Vec::with_capacity(count);
    let mut declarations = Vec::with_capacity(count);
    let mut iters: Vec<_> = decoded
        .into_iter()
        .map(|chunk| {
            (
                chunk.program.modules.into_iter(),
                chunk.program.files.into_iter(),
                chunk.sources.into_iter(),
                chunk.alternatives.into_iter(),
                chunk.declarations.into_iter(),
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
        declarations.push(Arc::new(slot.4.next()?));
    }

    Some(BuiltinModules {
        modules,
        sources,
        alternatives,
        declarations,
    })
}
