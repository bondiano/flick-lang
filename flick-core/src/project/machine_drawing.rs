//! The machines that a view of one file shows, for the browser and for an
//! editor.

use flick_spec::{Graph, Unsupported};
use serde::Serialize;

use super::load::Compiled;
use super::machine_source::{MachineSource, Range};
use super::machines::{machines, published};
use crate::source::SourceMap;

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

/// The machines of `module` with all they have, then those of the modules it
/// imports as their interfaces tell of them.
pub fn drawings(modules: &[Compiled], sources: &SourceMap, module: &str) -> Vec<Drawing> {
    let Some(viewed) = modules.iter().find(|m| m.name == module) else {
        return Vec::new();
    };
    let unread = |why: &Unsupported| {
        let span = why.at.0.filter(|span| span.file == viewed.file);
        Unread {
            what: why.what.clone(),
            at: span.map(|span| Range::of(sources.get(span.file), span)),
        }
    };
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
