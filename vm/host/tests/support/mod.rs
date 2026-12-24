//! A module compiled and lowered for the VM, as `flick build` does it.

use std::path::{Path, PathBuf};
use std::{fs, io};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus::LowerError;
use flick_core::project::{self, Compilation, TargetOverride};
use flick_core::repl::lower_compilation_for_vm_run;
use flick_core::source::SourceMap;

struct Source<'a> {
    path: PathBuf,
    text: &'a str,
}

impl project::Host for Source<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.path {
            return Ok(self.text.as_bytes().to_vec());
        }
        fs::read(path)
    }
    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

/// Compiles `text`, the module `module`, for the target `vm`.
pub fn compiled(module: &str, text: &str) -> Compilation {
    let path = PathBuf::from(format!("/virtual/{module}.fl"));
    let host = Source {
        path: path.clone(),
        text,
    };
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        ..TargetOverride::default()
    };
    let mut sources = SourceMap::default();
    let (diagnostics, compilation, _) = project::compile_for(
        &host,
        &mut sources,
        None,
        &[path],
        None,
        Some(&target),
        None,
    );
    let errors: Vec<_> = (diagnostics.iter())
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:#?}");
    compilation
}

pub fn lowered(
    compilation: &Compilation,
    entries: &[Name],
    release: bool,
) -> Result<Program, LowerError> {
    lower_compilation_for_vm_run(compilation, entries, release, false)
        .map(|lowered| lowered.program)
}
