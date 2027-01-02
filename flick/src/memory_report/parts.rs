//! What the bytes of a built file are, by the kind of the file.

use std::ffi::OsStr;
use std::path::Path;

use flick_backend::{ArtifactKind, sha256};
use flick_core::project::memory::{Known, Use};
#[cfg(feature = "vm")]
use flick_vm::image::{PreparedImage, VmImage, image_parts};
#[cfg(feature = "vm")]
use flick_vm::quickbin::{has_quickbin_trailer, quickbin_parts};

use super::{Basis, Figure, Quantity, Stage};
use crate::artifact::{Artifact, MANIFEST};

#[cfg(feature = "wasm-backends")]
mod boundary;
mod go;
mod wasm;

/// The stage of a file that is a program; `None` for what is made beside it.
pub(super) fn stage(file: &Artifact) -> Option<Stage> {
    let extension = Path::new(&file.path).extension().and_then(OsStr::to_str);
    match (extension, file.kind) {
        #[cfg(feature = "vm")]
        (_, ArtifactKind::Executable) if has_quickbin_trailer(&file.contents) => {
            Some(Stage::PackedImage)
        }
        (Some("fvm" | "fvb"), _) => Some(Stage::VmImage),
        // the backend marks the module it writes as executable
        (Some("wasm"), _) => Some(Stage::WebAssembly),
        (_, ArtifactKind::Executable) => Some(Stage::LinkedBinary),
        (Some("js" | "mjs"), ArtifactKind::Source) => Some(Stage::GeneratedSource),
        _ => None,
    }
}

/// The identity of a program an engine loads from several files: the paths of
/// its modules and of the manifest of its build with their hashes. The program
/// computes the same for its memory log (`runtime/src/rt/runner/memory.ts`).
pub(super) fn modules(artifacts: &[Artifact]) -> String {
    let mut files: Vec<_> = (artifacts.iter())
        .filter(|file| {
            let extension = Path::new(&file.path).extension().and_then(OsStr::to_str);
            matches!(extension, Some("js" | "mjs")) || file.path == MANIFEST
        })
        .collect();
    files.sort_by_key(|file| &file.path);
    let all = files.iter().fold(String::new(), |all, file| {
        all + &file.path + "\0" + &sha256(&file.contents)
    });
    sha256(all.as_bytes())
}

/// The compiler `bytes` name as theirs, with its settings.
pub(super) fn toolchain(bytes: &[u8], stage: Stage) -> Option<String> {
    (stage == Stage::LinkedBinary)
        .then(|| go::toolchain(bytes))
        .flatten()
}

/// The parts of `file`, and the memory uses its size decides in `known`.
pub(super) fn figures(
    target: &str,
    file: &Artifact,
    stage: Stage,
    known: &mut Known,
) -> Vec<Figure> {
    known.insert(Use::Image, file.contents.len() as u64);
    match stage {
        #[cfg(feature = "vm")]
        Stage::VmImage => image(&file.contents, known),
        #[cfg(feature = "vm")]
        Stage::PackedImage => packed(&file.contents, known),
        Stage::WebAssembly => module(target, &file.contents),
        // the sections of an executable are the business of the platform's own tools
        Stage::LinkedBinary => vec![Figure::unknown(
            "sections",
            Quantity::File,
            "read them with the tools of the platform, such as `size`",
        )],
        _ => Vec::new(),
    }
}

fn module(target: &str, bytes: &[u8]) -> Vec<Figure> {
    let mut figures = wasm::figures(bytes);
    #[cfg(feature = "wasm-backends")]
    figures.extend(boundary::figures(bytes, target == "native"));
    #[cfg(not(feature = "wasm-backends"))]
    let _ = target;
    figures.push(Figure::unknown(
        "call stack",
        Quantity::TargetMemory,
        "the engine keeps it outside the memory of the module",
    ));
    figures
}

/// The files of a build that writes source, together: an entry shares its
/// modules with the other entries.
pub(super) fn sources(artifacts: &[Artifact]) -> Vec<Figure> {
    let kinds = [
        ("source", ArtifactKind::Source),
        ("source maps", ArtifactKind::SourceMap),
        ("declarations", ArtifactKind::Declaration),
    ];
    let figures = kinds.into_iter().filter_map(|(name, kind)| {
        let files = artifacts.iter().filter(|file| file.kind == kind);
        let (count, bytes) = files.fold((0u64, 0), |(count, bytes), file| {
            (count + 1, bytes + file.contents.len() as u64)
        });
        (count > 0).then(|| exact(name, Quantity::File, bytes, format!("{count} files")))
    });
    figures.collect()
}

fn exact(name: &str, of: Quantity, bytes: u64, source: impl Into<String>) -> Figure {
    Figure {
        name: name.into(),
        of,
        bytes: Some(bytes),
        basis: Basis::Exact,
        source: source.into(),
    }
}

#[cfg(feature = "vm")]
fn image(bytes: &[u8], known: &mut Known) -> Vec<Figure> {
    let areas = if PreparedImage::is_one(bytes) {
        PreparedImage::decode(bytes).map(|image| image.static_areas().to_vec())
    } else {
        VmImage::decode(bytes).map(|image| image.static_areas().to_vec())
    };
    if let Ok(areas) = areas
        && let Some(bytes) = areas.into_iter().map(|(_, bytes)| bytes).sum()
    {
        known.insert(Use::Static, bytes);
    }
    match image_parts(bytes) {
        Ok(parts) => (parts.into_iter())
            .map(|(name, bytes)| exact(name, Quantity::File, bytes, "a section of the image"))
            .collect(),
        Err(error) => vec![Figure::unknown(
            "sections",
            Quantity::File,
            error.to_string(),
        )],
    }
}

#[cfg(feature = "vm")]
fn packed(bytes: &[u8], known: &mut Known) -> Vec<Figure> {
    match quickbin_parts(bytes) {
        Ok(Some((parts, inner))) => (parts.into_iter())
            .map(|(name, bytes)| exact(name, Quantity::File, bytes, "a part of the executable"))
            .chain(image(inner, known))
            .collect(),
        Ok(None) => Vec::new(),
        Err(error) => vec![Figure::unknown(
            "sections",
            Quantity::File,
            error.to_string(),
        )],
    }
}
