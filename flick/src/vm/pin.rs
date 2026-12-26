//! Pinned programs for `--target vm`: `build --store <dir>` publishes each
//! entry's program manifest with its closure and VM image into a content
//! store, and `run --store <dir> --program <root>` restores the program from
//! that store alone and runs its image, whatever the checkout holds now.
//! Each exported value of an entry's module that has closed code is an
//! entry point of its program too, and its code group's image is recorded
//! for `run --code` (see [`super::code`]).

use std::collections::BTreeMap;
use std::path::Path;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::{
    ActionError, ActionKey, ArtifactHash, ContentId, DecodeLimits, DirectoryHost, PROGRAM_OUTPUT,
    SemanticRef, VerifiedObject, code_text, parse_root, publish_program, resolve_program,
    root_text,
};
use flick_core::project::cache::Key;
use flick_core::project::lock::LOCK_FILE;
use flick_core::project::{Compilation, Project, SidecarOptions, program_manifest};
use flick_core::source::SourceMap;
use flick_vm::image::{VmImage, compiler_hash, format_hash, memory_ir_hash};

use super::build::exported_values;
use super::remote;
use crate::artifact::Artifact;
use crate::fetch::read_lock;
use crate::sources::FsHost;
use crate::toolchain;

/// The action whose result is a program's VM image.
const PROVIDER: &str = "flick:vm-image:v1";
/// The image's name among the action's outputs.
pub(super) const IMAGE: &str = "image.fvm";

/// The key of the VM image built by this VM under the profile `release`
/// names for the `program` root or the `code` group at `address`.
pub(super) fn image_key(subject: &str, address: &str, release: bool) -> ActionKey {
    let mut key = Key::default();
    key.add(subject, address);
    key.add("compiler", format_hash(&compiler_hash()));
    key.add("memory-ir", format_hash(&memory_ir_hash()));
    key.add("profile", if release { "release" } else { "debug" });
    key.action_key(PROVIDER)
}

pub(super) fn failed(message: String) -> Diagnostic {
    Diagnostic::new(codes::P012, Severity::Error, message)
}

/// Publishes the program of each of `entries`, by name and module, into
/// the store at `dir`, with the image `artifacts` holds for it, and returns
/// each entry's name and root, each followed by the name and code
/// reference of each value with closed code its module exports.
#[expect(clippy::too_many_arguments, reason = "the build's inputs")]
pub(super) fn pin(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    entries: &[(String, String)],
    release: bool,
    artifacts: &[Artifact],
    dir: &Path,
) -> Result<Vec<(String, String)>, Diagnostic> {
    let Some(project) = project.filter(|project| project.config.package.is_some()) else {
        return Err(failed(
            "`--store` pins a project with a `[package]` name and version".to_owned(),
        ));
    };
    let lock = read_lock(&project.root.join(LOCK_FILE)).ok();
    let origins = Compilation::package_origins_for_project(project, lock.as_ref())
        .ok_or_else(|| failed("the project's packages have no logical names".to_owned()))?
        .with_builtins();
    let options = SidecarOptions::new().with_checkout_root(&project.root);
    let compiler = format!("flick {}", toolchain::COMPILER);
    let (program, sidecar) = compilation
        .materialize_program_with_sidecar(&compiler, sources, &origins, &options)
        .map_err(|error| failed(format!("cannot pin the program: {error}")))?;
    // no collector runs from the first object to the last record
    (DirectoryHost::new(dir).create())
        .map_err(|error| failed(format!("cannot pin into `{}`: {error}", dir.display())))?;
    let store = remote::store(dir);
    // the staging files that interrupted builds left
    store.host().local().sweep();
    let mut pinned = Vec::with_capacity(entries.len());
    for (name, module) in entries {
        let exported = exported_values(compilation, Some(module)).into_iter();
        let values: Vec<_> = [(module.clone(), "main".to_owned())]
            .into_iter()
            .chain(exported.map(|value| (value.module, value.name)))
            .collect();
        let cannot = |error| failed(format!("cannot pin `{name}`: {error}"));
        let mut build = program_manifest(
            host,
            sources,
            project,
            compilation,
            &program,
            &sidecar,
            &values,
        )
        .map_err(cannot)?;
        // a value without closed code stays pinned by its module's manifest
        (build.manifest.entrypoints).retain(|entry| entry.code.is_some() || entry.name == "main");
        let root = root_text(publish_program(&store, &build).map_err(cannot)?);
        let image = (artifacts.iter())
            .find(|artifact| artifact.path == format!("{name}.fvm"))
            .ok_or_else(|| failed(format!("`{name}` has no VM image to pin")))?;
        let id = ContentId::from(ArtifactHash::from_payload(&image.contents));
        let object = VerifiedObject::from_payload(id, &image.contents)
            .map_err(|error| failed(format!("cannot pin `{name}`: {error}")))?;
        let image_failed = |error| failed(format!("cannot pin the image of `{name}`: {error}"));
        let manifest = build.manifest.object().map_err(cannot)?;
        let outputs = BTreeMap::from([
            (IMAGE.to_owned(), object),
            // the program the image is of, so it goes when the program does
            (PROGRAM_OUTPUT.to_owned(), manifest),
        ]);
        (store.publish_action(image_key("program", &root, release), &outputs))
            .map_err(image_failed)?;
        pinned.push((name.clone(), root));
        for entry in &build.manifest.entrypoints {
            let Some(code) = entry.code else { continue };
            let group = SemanticRef::from(code.group).to_string();
            (store.publish_action(image_key("code", &group, release), &outputs))
                .map_err(image_failed)?;
            pinned.push((format!("{}.{}", entry.module, entry.name), code_text(code)));
        }
    }
    Ok(pinned)
}

/// The image of the program `root` names, read from the store at `dir`
/// after its whole closure checks.
pub(super) fn restore(dir: &Path, root: &str, release: bool) -> Result<VmImage, Diagnostic> {
    let address = parse_root(root).ok_or_else(|| {
        Diagnostic::new(
            codes::P007,
            Severity::Error,
            format!("`{root}` is no program root: 72 hexadecimal digits"),
        )
    })?;
    let store = remote::store(dir);
    // a missing or damaged object is set aside; building the program again
    // with `--store` keeps it anew
    let again = "; build it again with `--store`";
    resolve_program(&store, address, DecodeLimits::DEFAULT)
        .map_err(|error| failed(format!("cannot restore program {root}: {error}{again}")))?;
    let hit = match store.resolve_action(image_key("program", root, release)) {
        Ok(hit) => hit,
        Err(ActionError::Unrecorded) => {
            return Err(failed(format!(
                "program {root} has no {} VM image for this VM (compiler {}); build it again with `--store`",
                if release { "release" } else { "debug" },
                format_hash(&compiler_hash()),
            )));
        }
        Err(error) => return Err(failed(format!("program {root}: {error}{again}"))),
    };
    let bytes = (hit.outputs.get(IMAGE))
        .and_then(VerifiedObject::payload)
        .ok_or_else(|| failed(format!("program {root} has no VM image among its outputs")))?;
    VmImage::decode(&bytes)
        .map_err(|error| failed(format!("program {root}: invalid VM image: {error}")))
}
