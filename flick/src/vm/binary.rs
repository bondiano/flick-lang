//! Resolve the runtime once, before consulting the build cache. `FsHost` pins
//! both the bytes and failed lookups until the publication check.
use std::env;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::Host;
use flick_vm::quickbin::{has_quickbin_trailer, runtime_from_binary};
use flick_vm::runtime::{Distribution, Runtime};

use crate::backends::options::ResolvedOptions;
use crate::sources::FsHost;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RuntimeBinary {
    pub(super) path: PathBuf,
    pub(super) bytes: Arc<[u8]>,
    pub(super) runtime: Runtime,
    pub(crate) digest: String,
}

fn read(
    host: &FsHost,
    distribution: Distribution,
    explicit: Option<&Path>,
) -> Result<(PathBuf, Vec<u8>), Diagnostic> {
    let missing = |message: String| Diagnostic::new(codes::P013, Severity::Error, message);
    if let Some(path) = explicit {
        return host
            .read(path)
            .map(|bytes| (path.to_owned(), bytes))
            .map_err(|error| {
                missing(format!(
                    "cannot read `{distribution}` VM runtime at `{}` from FLICK_VM_BIN: {error}",
                    path.display()
                ))
            });
    }
    let exe = env::current_exe().map_err(|error| {
        missing(format!(
            "cannot locate flick: {error}. Set FLICK_VM_BIN to the {distribution} runtime"
        ))
    })?;
    let dir = exe
        .parent()
        .ok_or_else(|| missing("cannot locate the flick directory. Set FLICK_VM_BIN".to_owned()))?;
    let name = format!("flick-vm{}", env::consts::EXE_SUFFIX);
    let installed = dir
        .join("runtimes")
        .join(distribution.to_string())
        .join(&name);
    match host.read(&installed) {
        Ok(bytes) => Ok((installed, bytes)),
        Err(err) if err.kind() == ErrorKind::NotFound => {
            let sibling = dir.join(name);
            let bytes = host.read(&sibling).map_err(|error| {
                missing(format!(
                    "cannot read `{distribution}` VM runtime beside flick at `{}` ({error}). Install `{}` or set FLICK_VM_BIN",
                    sibling.display(), installed.display()
                ))
            })?;
            Ok((sibling, bytes))
        }
        Err(err) => Err(missing(format!(
            "cannot read installed `{distribution}` VM runtime at `{}`: {err}",
            installed.display()
        ))),
    }
}

pub(crate) fn prepare_build(
    host: &FsHost,
    mut options: ResolvedOptions,
) -> Result<ResolvedOptions, Diagnostic> {
    if !options.flag("exe") {
        super::selected_runtime(&options)?;
        return Ok(options);
    }
    // A reduced CLI can package an installed VM that has more services.
    // Admission must use the inventory of the bytes being shipped.
    let requested = super::requested_distribution(&options)?;
    let explicit = env::var_os("FLICK_VM_BIN")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from);
    let (path, bytes) = read(host, requested, explicit.as_deref())?;
    let incompatible = |reason: String| {
        let origin = if explicit.is_some() {
            " from FLICK_VM_BIN"
        } else {
            ""
        };
        Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!(
                "incompatible flick-vm runtime `{}`{origin}: {reason}. Install the matching `{requested}` runtime for this compiler",
                path.display()
            ),
        )
    };
    if has_quickbin_trailer(&bytes) {
        return Err(incompatible(
            "already contains an appended quickbin payload".to_owned(),
        ));
    }
    let runtime = runtime_from_binary(&bytes).map_err(|err| incompatible(err.to_string()))?;
    if runtime.distribution != requested {
        return Err(incompatible(format!(
            "requested `{requested}`, found `{}`",
            runtime.distribution
        )));
    }
    let digest = flick_backend::sha256(&bytes);
    options.vm_binary = Some(RuntimeBinary {
        path,
        runtime,
        digest,
        bytes: bytes.into(),
    });
    Ok(options)
}

pub(crate) fn cache_identity(options: &ResolvedOptions) -> String {
    let name = options.get("runtime").unwrap_or("dev");
    if let Some(binary) = &options.vm_binary {
        format!("flick/vm:exe:{name}:{}", binary.digest)
    } else {
        // A cache hit skips service checks. Include the compiled inventory
        // and image contract, even for an in-process build without --exe.
        format!("flick/vm:image:{name}:{}", Runtime::compiled().inventory())
    }
}
