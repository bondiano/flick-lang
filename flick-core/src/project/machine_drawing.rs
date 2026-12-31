//! The machines that a view of one file shows, for the browser and for an
//! editor.

use flick_spec::{Graph, Unsupported};
use serde::Serialize;

use super::load::{Analysis, Compiled};
use super::machine_source::{MachineSource, Range};
use super::machines::{machines, published};
use crate::diagnostics::Severity;
use crate::source::{FileId, SourceMap};

/// What a view of a file gets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Drawings {
    /// The program does not check, so nothing is known of its machines.
    pub errors: bool,
    /// All its errors are in other files.
    pub elsewhere: bool,
    pub machines: Vec<Drawing>,
}

/// A machine as a view gets it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Drawing {
    pub module: String,
    /// The value that is the machine.
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
    /// None when the machine cannot be read at all.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub graph: Option<Graph>,
    /// The places in the file. A machine of another module has none.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<MachineSource>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unsupported: Option<Unread>,
}

/// Code of a machine that has no description.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Unread {
    pub what: String,
    /// Its place, when it is in the file.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at: Option<Range>,
}

impl Unread {
    pub(super) fn new(why: &Unsupported, viewed: FileId, sources: &SourceMap) -> Self {
        let span = why.at.0.filter(|span| span.file == viewed);
        Self {
            what: why.what.clone(),
            at: span.map(|span| Range::of(sources.get(span.file), span)),
        }
    }
}

/// The machines for a view of `file`, which has none when the program does
/// not have it.
pub fn drawings(analysis: &Analysis, sources: &SourceMap, file: Option<FileId>) -> Drawings {
    let errors = analysis.diagnostics.iter();
    let mut errors = errors.filter(|d| d.severity == Severity::Error).peekable();
    let viewed = file.and_then(|file| analysis.by_file(file));
    Drawings {
        machines: viewed.map_or_else(Vec::new, |viewed| {
            of_module(&analysis.compilation.modules, sources, &viewed.name)
        }),
        errors: errors.peek().is_some(),
        elsewhere: errors.peek().is_some()
            && viewed.is_some()
            && errors.all(|d| d.span.map(|span| span.file) != file),
    }
}

/// The machines of `module` with all they have, then those of the modules it
/// imports as their interfaces tell of them.
fn of_module(modules: &[Compiled], sources: &SourceMap, module: &str) -> Vec<Drawing> {
    let Some(viewed) = modules.iter().find(|m| m.name == module) else {
        return Vec::new();
    };
    let unread = |why: &Unsupported| Unread::new(why, viewed.file, sources);
    let found = machines(modules);
    let own = found.iter().filter(|found| found.value.module == module);
    let own = own.map(|found| {
        let machine = found.machine.as_ref();
        Drawing {
            module: found.value.module.clone(),
            name: found.value.name.clone(),
            digest: found.digest.clone(),
            graph: machine.ok().map(|machine| machine.graph(&|_| true)),
            source: (machine.ok()).and_then(|machine| MachineSource::new(machine, sources)),
            unsupported: match machine {
                Ok(machine) => machine.unsupported().map(unread),
                Err(why) => Some(unread(why)),
            },
        }
    });
    let imported = viewed.imports.iter().filter(|name| **name != module);
    let others = imported.flat_map(|name| {
        let of = modules.iter().find(|m| m.name == *name);
        let all = found
            .iter()
            .filter(move |found| found.value.module == *name);
        all.filter_map(move |found| published(found, &of?.interface))
            .map(|machine| Drawing {
                module: name.clone(),
                name: machine.name,
                digest: machine.digest,
                graph: Some(machine.graph),
                source: None,
                unsupported: None,
            })
    });
    own.chain(others).collect()
}
