//! The packages of a run without a project.

use std::path::Path;

use super::{Fetched, Libraries, Packages};
use crate::diagnostics::Diagnostic;
use crate::implicit_packages::STD;
use crate::project::config::{Dependency, Source};
use crate::project::lock::Lock;
use crate::project::{CONFIG_FILE, Host, normalize};
use crate::source::{FileId, SourceMap, Span};

impl Packages {
    /// The packages of a run without a project, the host's graph: `std`
    /// with its prelude, which the run's modules import.
    /// shortcut: only where `FLICK_STD_PATH` names `std`, as checkout builds
    /// and tests do; a release CLI names its own once hosts pick their graph (#1759).
    pub fn host_graph(
        host: &dyn Host,
        sources: &mut SourceMap,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Self {
        let Some(dir) = host.std_override().filter(|d| !d.as_os_str().is_empty()) else {
            return Self::default();
        };
        let dir = normalize(&dir);
        // a host that cannot read it, as one of files in memory, has no `std`
        if host.read(&dir.join(CONFIG_FILE)).is_err() {
            return Self::default();
        }
        let std = Dependency {
            name: STD.to_owned(),
            source: Source::Path(dir.to_string_lossy().into_owned()),
            span: Span::new(FileId::default(), 0, 0),
        };
        let fetched = Fetched {
            lock: Lock::default(),
            store: None,
            std: Some(dir.clone()),
        };
        let mut packages = Vec::new();
        Libraries {
            host,
            sources,
            project: Path::new(""),
            fetched: &fetched,
            out: &mut packages,
            diagnostics,
        }
        .add(&dir, &[std]);
        Self::with(host, packages)
    }
}
