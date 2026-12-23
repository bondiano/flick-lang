use flick_core::build;

use super::*;

fn first_chunk(bundle: &BuiltinModules) -> (CachedChunk, usize) {
    let bytes = encode_modules(bundle).expect("cache encodes");
    let archive: CachedArchiveIn<'_> = flick_ir::from_cbor_slice(&bytes).expect("archive decodes");
    let stride = archive.chunks.len();
    let chunk: CachedChunk =
        flick_ir::from_cbor_slice(archive.chunks[0].as_ref()).expect("chunk decodes");
    (chunk, stride)
}

#[test]
fn the_builtin_ir_cache_keeps_source_text_and_identities() {
    let bundle = build::builtin_bundle_of(false);
    let bytes = encode_modules(bundle).expect("cache writes");
    let restored = decode_modules(&bytes).expect("cache reads via cbor4ii slice decoder");
    assert_eq!(restored.modules, bundle.modules);
    assert_eq!(restored.alternatives, bundle.alternatives);
    assert_eq!(*restored.declarations, *bundle.declarations);
    assert_eq!(restored.sources.len(), bundle.sources.len());
    for (a, b) in restored.sources.iter().zip(&bundle.sources) {
        assert_eq!(a.name, b.name);
        assert_eq!(a.text, b.text);
    }
}

#[test]
fn a_legacy_ir_only_builtin_cache_must_be_regenerated() {
    let bundle = build::builtin_bundle_of(false);
    let legacy = Program {
        ir_version: flick_ir::VERSION.into(),
        compiler: toolchain::COMPILER.into(),
        files: bundle.sources.iter().map(|s| s.name.clone()).collect(),
        modules: bundle.modules.clone(),
        lang: ir::lang_items(),
    };
    let old = legacy.to_cbor();
    assert!(decode_modules(&old).is_none());
}

#[test]
fn a_builtin_cache_cannot_drop_its_lowering_source() {
    let bundle = build::builtin_bundle_of(false);

    let (mut chunk, stride) = first_chunk(bundle);
    chunk.sources.clear();
    assert!(chunk.checked(stride, 0).is_none());

    let (mut chunk, stride) = first_chunk(bundle);
    for text in &mut chunk.sources {
        text.clear();
    }
    assert!(
        chunk.checked(stride, 0).is_none(),
        "out-of-bounds spans invalidate cached lowering"
    );

    let (mut chunk, stride) = first_chunk(bundle);
    chunk.alternatives.pop();
    assert!(chunk.checked(stride, 0).is_none());
}

#[test]
fn every_module_keeps_its_declarations() {
    let bundle = build::builtin_bundle_of(false);
    let bytes = encode_modules(bundle).expect("cache encodes");
    let archive: CachedArchiveIn<'_> = flick_ir::from_cbor_slice(&bytes).expect("archive decodes");
    let parts: Vec<ByteBuf> = (archive.declarations.iter())
        .map(|part| ByteBuf::from(part.to_vec()))
        .collect();
    assert!(decode_declarations(&parts, archive.count).is_some());
    assert!(decode_declarations(&parts, archive.count - 1).is_none());
    assert!(decode_declarations(&parts, archive.count + 1).is_none());
}
