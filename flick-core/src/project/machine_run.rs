//! A run of a machine that a person leads in a view of one file, for the
//! browser and for an editor.

use flick_explore::Explored;
use flick_explore::form::Inputs;
use flick_explore::simulate::{Choice, Simulated, simulate};
use flick_spec::{Levels, Machine, Place, Unsupported};
use serde::{Deserialize, Serialize};

use super::load::{Analysis, Compiled};
use super::machine_drawing::Unread;
use super::machine_review::{Named, Opened, Review, Specs};
use super::machines::{Descriptions, FoundMachine, published};
use crate::source::{FileId, SourceMap};

/// A machine, as [`super::Drawing`] names it, and what it is given.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Led {
    pub module: String,
    pub name: String,
    pub choices: Vec<Choice>,
    /// The system with the machine as a part, when the choices are of that.
    #[serde(default)]
    pub system: Option<Named>,
    /// A file with a run, which says what machine and what choices it is of.
    #[serde(default)]
    pub file: Option<Opened>,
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
    /// What the file says, if there was one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub review: Option<Review>,
    /// Why there is nothing to go through in the file.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub refused: Option<String>,
}

/// Gives the machine its choices, or those of a file. There is neither a run
/// nor a reason when the program does not have the machine. One of another
/// module runs only if that publishes its rules and names all that its chart
/// shows.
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
    let hides = |module: &str, ty: &str| {
        module != "Prelude" && module != viewed.ir.name() && !code.shows(module, ty)
    };
    let machines = code.machines();
    // most runs are of a machine alone
    let specs = if led.file.is_some() || led.system.is_some() {
        code.specs()
    } else {
        Vec::new()
    };
    let known = Specs {
        machines: &machines,
        all: &specs,
        withheld: &|found, machine| unknown(analysis, viewed, found, machine),
    };
    let mut reader = code.reader();
    let (picked, mut reading) = (led.system.as_ref(), None);
    if let Some(opened) = &led.file {
        match known.read(&mut reader, opened, picked, &hides) {
            Ok(read) => reading = Some(read),
            Err(why) => {
                return Replayed {
                    refused: Some(why),
                    ..Replayed::default()
                };
            }
        }
    }
    let mut named = machines.iter();
    let found = match &reading {
        Some(reading) => Some(reading.found),
        None => {
            named.find(|found| found.value.module == led.module && found.value.name == led.name)
        }
    };
    let Some(found) = found else {
        return Replayed::default();
    };
    let on = match &reading {
        Some(_) => None,
        None => picked.and_then(|system| known.on(&mut reader, system, found)),
    };
    let machine = found.machine.as_ref().map_err(Clone::clone);
    let ran = machine.clone().and_then(|machine| {
        let refused = |what: &str| Unsupported {
            what: what.to_owned(),
            at: Place::default(),
        };
        if let Some(what) = withheld(analysis, &viewed.name, found, machine) {
            return Err(refused(what));
        }
        let spec = reading.as_ref().and_then(|reading| reading.spec.as_ref());
        let system = spec
            .or(on.as_ref())
            .and_then(|spec| spec.spec.system.as_ref());
        if system.is_none() && picked.is_some() {
            return Err(refused("a system that no spec is checked on"));
        }
        let chart = found.chart.as_ref();
        let levels = chart.and_then(|chart| Levels::new(&mut reader, (&chart.code, &chart.name)));
        let inputs = Inputs {
            model: system.map_or(Explored::Machine(machine), Explored::System),
            machine,
            hides: &hides,
        };
        let choices = match &reading {
            Some(reading) => &reading.review.reviewed.choices,
            None => &led.choices,
        };
        simulate(inputs, &mut reader, levels.as_ref(), choices)
    });
    let (run, unsupported) = match ran {
        Ok(run) => (Some(run), None),
        Err(why) => (None, Some(Unread::new(&why, viewed.file, sources))),
    };
    let review = reading.map(|mut reading| {
        if let (Some(run), Ok(machine)) = (&run, &machine) {
            let inputs = Inputs {
                model: Explored::Machine(machine),
                machine,
                hides: &hides,
            };
            (reading.review.reviewed).compare(inputs, run, reading.checked.as_ref());
        }
        reading.review
    });
    Replayed {
        digest: found.digest.clone(),
        run,
        unsupported,
        review,
        refused: None,
    }
}

/// Why a file about the machine is not opened in the view of a module.
fn unknown(
    analysis: &Analysis,
    viewed: &Compiled,
    found: &FoundMachine,
    machine: &Machine,
) -> Option<String> {
    let (own, of) = (&viewed.name, &found.value.module);
    if of != own && !viewed.imports.contains(of) {
        return Some(format!(
            "it is about a machine in {of}, which {own} neither has nor imports"
        ));
    }
    let what = withheld(analysis, own, found, machine)?;
    Some(format!("the machine in {of} has {what}"))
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
