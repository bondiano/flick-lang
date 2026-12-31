//! A run of a machine that a person leads in a view of one file, for the
//! browser and for an editor.

use flick_explore::form::Inputs;
use flick_explore::simulate::{Choice, Simulated, simulate};
use flick_spec::{Levels, Machine, Place, Unsupported};
use serde::{Deserialize, Serialize};

use super::load::Analysis;
use super::machine_drawing::Unread;
use super::machines::{Descriptions, FoundMachine, published};
use crate::source::{FileId, SourceMap};

/// A machine, as [`super::Drawing`] names it, and what it is given.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Led {
    pub module: String,
    pub name: String,
    pub choices: Vec<Choice>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct Replayed {
    /// That of the machine that ran, which may be another than was drawn.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub digest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub run: Option<Simulated>,
    /// The code of the machine that has no description.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unsupported: Option<Unread>,
}

/// Gives the machine its choices. There is neither a run nor a reason when the
/// program does not have the machine. One of another module runs only if that
/// publishes its rules and names all that its chart shows.
pub fn replayed(
    analysis: &Analysis,
    sources: &SourceMap,
    file: Option<FileId>,
    led: &Led,
) -> Replayed {
    let code = Descriptions::new(&analysis.compilation.modules);
    let viewed = file.and_then(|file| analysis.by_file(file));
    let mut modules = analysis.compilation.modules.iter();
    let Some(viewed) = viewed.and_then(|one| modules.find(|m| m.name == one.name)) else {
        return Replayed::default();
    };
    let found = code
        .machines()
        .into_iter()
        .find(|found| found.value.module == led.module && found.value.name == led.name);
    let Some(found) = found else {
        return Replayed::default();
    };
    let ran = found.machine.as_ref().map_err(Clone::clone);
    let ran = ran.and_then(|machine| {
        if let Some(what) = withheld(analysis, &viewed.name, &found, machine) {
            return Err(Unsupported {
                what: what.to_owned(),
                at: Place::default(),
            });
        }
        let mut reader = code.reader();
        let chart = found.chart.as_ref();
        let levels = chart.and_then(|chart| Levels::new(&mut reader, (&chart.code, &chart.name)));
        let inputs = Inputs {
            machine,
            hides: &|module, ty| {
                module != "Prelude" && module != viewed.ir.name && !code.shows(module, ty)
            },
        };
        simulate(inputs, &mut reader, levels.as_ref(), &led.choices)
    });
    let (run, unsupported) = match ran {
        Ok(run) => (Some(run), None),
        Err(why) => (None, Some(Unread::new(&why, viewed.file, sources))),
    };
    Replayed {
        digest: found.digest,
        run,
        unsupported,
    }
}

/// What the module of the machine keeps from the viewed one, when a run would
/// tell it.
fn withheld(
    analysis: &Analysis,
    viewed: &str,
    found: &FoundMachine,
    machine: &Machine,
) -> Option<&'static str> {
    if found.value.module == viewed {
        return None;
    }
    if !machine.publish {
        return Some("rules that their module does not publish");
    }
    let mut modules = analysis.compilation.modules.iter();
    let home = modules.find(|module| module.name == found.value.module)?;
    let shown = published(found, &home.interface)?.graph;
    (shown != machine.graph(&|_| true)).then_some("names that their module does not expose")
}
