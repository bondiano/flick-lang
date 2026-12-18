//! Pinned programs for `--target vm`: `build --store <dir>` publishes each
//! entry's program manifest with its closure and VM image into a content
//! store, and `run --store <dir> --program <root>` restores the program from
//! that store alone and runs its image, whatever the checkout holds now.

use std::collections::BTreeMap;
use std::path::Path;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::identity::{
    ActionError, ActionKey, ArtifactHash, ContentId, ContentStore, DecodeLimits, DirectoryHost,
    VerifiedObject, parse_root, publish_program, resolve_program, root_text,
};
use flick_core::project::cache::Key;
use flick_core::project::lock::LOCK_FILE;
use flick_core::project::{Compilation, Project, SidecarOptions, program_manifest};
use flick_core::source::SourceMap;
use flick_vm::image::{VmImage, compiler_hash, format_hash, memory_ir_hash};

use crate::artifact::Artifact;
use crate::fetch::read_lock;
use crate::sources::FsHost;
use crate::toolchain;

/// The action whose result is a program's VM image.
const PROVIDER: &str = "flick:vm-image:v1";
/// The image's name among the action's outputs.
const IMAGE: &str = "image.fvm";

/// The key of the VM image of the program `root` built by this VM under
/// the profile `release` names.
fn image_key(root: &str, release: bool) -> ActionKey {
    let mut key = Key::default();
    key.add("program", root);
    key.add("compiler", format_hash(&compiler_hash()));
    key.add("memory-ir", format_hash(&memory_ir_hash()));
    key.add("profile", if release { "release" } else { "debug" });
    key.action_key(PROVIDER)
}

fn failed(message: String) -> Diagnostic {
    Diagnostic::new(codes::P012, Severity::Error, message)
}

/// Publishes the program of each of `entries`, by name and module, into
/// the store at `dir`, with the image `artifacts` holds for it, and returns
/// each entry's name and root.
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
    let store = ContentStore::new(DirectoryHost::new(dir));
    // the staging files that interrupted builds left
    store.host().sweep();
    let mut pinned = Vec::with_capacity(entries.len());
    for (name, module) in entries {
        let main = [(module.clone(), "main".to_owned())];
        let build = program_manifest(
            host,
            sources,
            project,
            compilation,
            &program,
            &sidecar,
            &main,
        )
        .and_then(|build| publish_program(&store, &build))
        .map_err(|error| failed(format!("cannot pin `{name}`: {error}")))?;
        let root = root_text(build);
        let image = (artifacts.iter())
            .find(|artifact| artifact.path == format!("{name}.fvm"))
            .ok_or_else(|| failed(format!("`{name}` has no VM image to pin")))?;
        let id = ContentId::from(ArtifactHash::from_payload(&image.contents));
        let object = VerifiedObject::from_payload(id, &image.contents)
            .map_err(|error| failed(format!("cannot pin `{name}`: {error}")))?;
        store
            .publish_action(
                image_key(&root, release),
                &BTreeMap::from([(IMAGE.to_owned(), object)]),
            )
            .map_err(|error| failed(format!("cannot pin the image of `{name}`: {error}")))?;
        pinned.push((name.clone(), root));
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
    let store = ContentStore::new(DirectoryHost::new(dir));
    // a missing or damaged object is set aside; building the program again
    // with `--store` keeps it anew
    let again = "; build it again with `--store`";
    resolve_program(&store, address, DecodeLimits::DEFAULT)
        .map_err(|error| failed(format!("cannot restore program {root}: {error}{again}")))?;
    let hit = match store.resolve_action(image_key(root, release)) {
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
