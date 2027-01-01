//! The library of a release build, planned once the program's own modules are
//! optimized: what they reach of it then is what its modules keep.

use std::collections::HashMap;

use flick_backend::units::{Conclusion, EmissionPlan, PlannedUnit, Remainder, UnitReport};
use flick_backend::{BuildRequest, BuildResult, Diagnostic};
use flick_backend_support::reach::Key;
use serde::{Deserialize, Serialize};

use super::super::data::Data;
use super::super::emit::known;
use super::super::failure;
use super::plan::{Facts, reached, runners};
use super::summary::{Named, Summary};
use super::{decode, encode};

/// What the closing call makes of the units.
#[derive(Serialize, Deserialize)]
pub(super) struct Closing {
    /// The modules of the library with their facts but for what they keep.
    pub library: Vec<(String, Facts, Summary)>,
    /// What the library keeps for others than the program's modules.
    pub seeds: Vec<Key>,
    /// Whether its units were planned, so that the reports have them.
    pub planned: bool,
    /// The files that are no module's.
    pub rest: BuildResult,
}

/// What the emission of a module of a release build tells.
#[derive(Serialize, Deserialize)]
pub(super) enum Report {
    /// One of the program's: itself once it is optimized, and what its code
    /// imports.
    Own(Box<Summary>, Vec<String>),
    /// One of the library: the names only the optimized code uses.
    Library(Vec<Key>),
}

pub(super) fn conclude(
    request: &BuildRequest,
    data: &Data,
    closing: Closing,
    reports: &[UnitReport],
) -> Result<Conclusion, Vec<Diagnostic>> {
    let mut own = HashMap::new();
    let mut roots: Vec<_> = runners(request).collect();
    let mut used = Vec::new();
    for given in reports {
        match decode(&given.report)? {
            Report::Own(summary, imports) => {
                own.insert(given.module.as_str(), *summary);
                roots.extend(imports);
            }
            Report::Library(names) => used.extend(names),
        }
    }
    let (mut library, mut facts) = (HashMap::new(), HashMap::new());
    for (name, its, summary) in closing.library {
        library.insert(name.clone(), summary);
        facts.insert(name, its);
    }
    let modules = (request.modules.iter())
        .map(|meta| {
            let name = meta.name.as_str();
            let summary = own.remove(name).or_else(|| library.remove(name));
            let summary =
                summary.ok_or_else(|| failure("a module was neither emitted nor planned"))?;
            Ok(Named { name, summary })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    let lang = known(request, data);
    let mut seeds = closing.seeds;
    let mut kept = reached(request, &modules, &seeds, &lang);
    if closing.planned {
        // the optimizer can make a module of the library call a function that
        // was left out: those that have more to keep then are emitted again
        let missing = kept.without(used);
        if missing.is_empty() {
            return Ok(Conclusion::Finished(closing.rest));
        }
        seeds.extend(missing);
        kept = reached(request, &modules, &seeds, &lang);
    }
    roots.sort();
    roots.dedup();
    roots.retain(|name| facts.contains_key(name));
    let units = (modules.iter().enumerate())
        .filter_map(|(at, module)| {
            let (items, named) = kept.of_module(at, module);
            let facts = Facts {
                kept: items,
                named,
                ..facts.get(module.name)?.clone()
            };
            Some(PlannedUnit {
                module: module.name.to_owned(),
                facts: encode(&facts),
            })
        })
        .collect();
    let library = (modules.into_iter())
        .filter_map(|module| {
            let facts = facts.remove(module.name)?;
            Some((module.name.to_owned(), facts, module.summary))
        })
        .collect();
    Ok(Conclusion::More(EmissionPlan {
        units,
        roots,
        rest: Remainder::Closing(encode(&Closing {
            library,
            seeds,
            planned: true,
            rest: closing.rest,
        })),
    }))
}
