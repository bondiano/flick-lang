//! The foreign libraries a package's bindings name, as the VM's loader finds
//! them: a specifier starting `./` or `../` is a file beside its module, with
//! the platform's library extension when it has none; any other name is the
//! system loader's.

use std::path::{Path, PathBuf};
use std::{env, fs, io};

use super::{ForeignResource, PackageError};
use crate::ir::identity::address::ArtifactHash;
use crate::ir::identity::store::{ContentId, VerifiedObject};

impl ForeignResource {
    /// The library `specifier` names for a binding in `module`, whose source
    /// file is in `dir`. A file is read and pinned by its bytes, returned as
    /// an artifact to publish beside the manifest; a missing file is
    /// [`ForeignResource::Absent`]. `dir` locates the file and enters nothing.
    ///
    /// # Errors
    ///
    /// [`PackageError::Foreign`] when the file exists but cannot be read.
    pub fn resolve(
        module: &str,
        specifier: &str,
        dir: &Path,
    ) -> Result<(Self, Option<VerifiedObject>), PackageError> {
        if !(specifier.starts_with("./") || specifier.starts_with("../")) {
            let name = specifier.to_owned();
            return Ok((Self::System { name }, None));
        }
        let failed = |error| PackageError::Foreign {
            specifier: specifier.to_owned(),
            error,
        };
        let Some(bytes) = read_library(&dir.join(specifier)).map_err(failed)? else {
            let (module, specifier) = (module.to_owned(), specifier.to_owned());
            return Ok((Self::Absent { module, specifier }, None));
        };
        let library = ArtifactHash::from_payload(&bytes);
        let object = VerifiedObject::from_payload(ContentId::from(library), &bytes)
            .expect("an artifact's own bytes verify");
        let resource = Self::Present {
            module: module.to_owned(),
            specifier: specifier.to_owned(),
            library,
        };
        Ok((resource, Some(object)))
    }
}

/// The bytes of the library at `path`, or of `path` with the platform's
/// library extension when it has none; `None` when neither exists.
fn read_library(path: &Path) -> io::Result<Option<Vec<u8>>> {
    let mut candidates: Vec<PathBuf> = vec![path.to_path_buf()];
    if path.extension().is_none() {
        candidates.push(path.with_extension(env::consts::DLL_EXTENSION));
    }
    for candidate in candidates {
        match fs::read(&candidate) {
            Ok(bytes) => return Ok(Some(bytes)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(None)
}
