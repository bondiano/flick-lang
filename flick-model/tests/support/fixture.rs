//! Run and language corpora in tests that do not load TOML, including the reference model.
use std::path::{Path, PathBuf};
use std::{fs, io};

use flick_core::diagnostics::Severity;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::project::{self, Compiled, Host};
use flick_core::source::SourceMap;

#[path = "../../../tests/fixture.rs"]
mod corpus;

struct Files;

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }
}

pub fn compile(path: &Path) -> Result<Vec<Compiled>, String> {
    compile_files(&[path.to_path_buf()], Some(false))
}

pub fn compile_files(files: &[PathBuf], rt: Option<bool>) -> Result<Vec<Compiled>, String> {
    let mut sources = SourceMap::default();
    let roots = files
        .iter()
        .map(|path| {
            fs::canonicalize(path)
                .map(|p| project::normalize(&p))
                .map_err(|e| format!("{}: {e}", path.display()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let project = roots
        .first()
        .and_then(|path| corpus::project(path, &mut sources));
    let (diagnostics, compilation, _) = project::compile_with(
        &Files,
        &mut sources,
        project.as_ref(),
        &roots,
        None,
        rt,
        None,
    );
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(format!("{diagnostics:?}"));
    }
    Ok(compilation.modules)
}
