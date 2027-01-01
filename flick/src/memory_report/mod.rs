//! `flick build --memory-report`: where the output of a build uses memory, and
//! whether it fits the memory profile of its target.

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::path::Path;

use flick_backend::{ArtifactKind, RuntimeDependency, sha256};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::memory::{Entry, Fit, Known, Measured, Profile, Use};
use serde::Serialize;

use crate::artifact::Artifact;
use crate::static_areas::{self, LIBRARY, StaticArea, StaticAreas};

mod parts;
#[cfg(test)]
mod tests;
mod text;

/// The version of the JSON form.
const SCHEMA: u32 = 1;

#[derive(Debug, Serialize)]
pub struct Report {
    pub schema: u32,
    pub target: String,
    /// `debug` or `release`.
    pub build: &'static str,
    /// Names everything the memory profile says; `null` without one.
    pub profile: Option<String>,
    /// The firmware the profile counts.
    pub firmware: Option<String>,
    /// The runtime packages the programs load, with the adapter among them.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub runtime: Vec<RuntimeDependency>,
    pub programs: Vec<Program>,
}

/// One entry of the build, or the library it makes.
#[derive(Debug, Serialize)]
pub struct Program {
    pub entry: Option<String>,
    pub module: Option<String>,
    /// `null` when the build made no single file for it.
    pub artifact: Option<Built>,
    pub figures: Vec<Figure>,
    pub allocations: Allocations,
    pub regions: Vec<Region>,
    pub overruns: Vec<Overrun>,
}

#[derive(Debug, Serialize)]
pub struct Built {
    pub path: String,
    pub stage: Stage,
    pub bytes: u64,
    pub sha256: String,
    /// The identity of the program the file starts, when an engine loads it
    /// from several: of all modules and of what the build says about them.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub program: Option<String>,
    /// The compiler that made the file and its settings, when the file says
    /// them.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub toolchain: Option<String>,
}

/// How many objects a run of the program put on the heap.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Allocations {
    /// `null` when no run of this very file counted them.
    pub count: Option<u64>,
    pub basis: Basis,
    pub source: String,
    /// What the runtime made itself in that run, by kind: a part of all.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub made: BTreeMap<String, u64>,
}

/// The step of a build a file comes from, and so what its size says.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Stage {
    /// Source in another language: an engine compiles it when it runs.
    GeneratedSource,
    /// WebAssembly, which an engine compiles when it runs.
    WebAssembly,
    /// An image a virtual machine loads.
    VmImage,
    /// A virtual machine and an image in one file.
    #[cfg(feature = "vm")]
    PackedImage,
    /// An executable a linker made.
    LinkedBinary,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Figure {
    pub name: String,
    /// What the number counts.
    pub of: Quantity,
    /// `null` when it is not known.
    pub bytes: Option<u64>,
    pub basis: Basis,
    /// Where the number comes from, or why there is none.
    pub source: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Quantity {
    /// Bytes of the built file.
    File,
    /// Memory the program sees as its own.
    GuestMemory,
    /// Memory of the target that a use takes.
    TargetMemory,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Basis {
    /// Counted in the built file, or fixed by it.
    Exact,
    /// Set by an option or the memory profile.
    Limit,
    /// Seen in a run of this very program.
    Measured,
    Unknown,
}

#[derive(Debug, Serialize)]
pub struct Region {
    #[serde(flatten)]
    pub fit: Fit,
    /// `null` when a use has no known size.
    pub unassigned: Option<u64>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Overrun {
    /// The region, or the use that is above its limit.
    pub place: String,
    pub required: u64,
    pub available: u64,
    pub entries: Vec<Entry>,
}

/// What a build knows when its files are ready.
pub struct Input<'a> {
    pub target: &'a str,
    pub release: bool,
    /// The entries, by name and module.
    pub entries: &'a [(String, String)],
    /// The path of the file each entry starts from, by its name.
    pub runners: &'a [(String, String)],
    pub artifacts: &'a [Artifact],
    pub profile: Option<&'a Profile>,
    /// The heap limit of the virtual machine, in counted bytes.
    pub heap_limit: Option<u64>,
    /// The static areas each entry reserves, when the backend says them.
    pub static_areas: &'a StaticAreas,
    /// The runtime packages the build pins.
    pub runtime: &'a [RuntimeDependency],
}

impl Report {
    pub fn new(input: &Input<'_>) -> Self {
        let programs = if input.entries.is_empty() {
            let files = (input.artifacts.iter()).filter(|file| {
                parts::stage(file).is_some_and(|stage| stage != Stage::GeneratedSource)
            });
            let mut all: Vec<_> = files.map(|file| program(input, None, Some(file))).collect();
            if all.is_empty() {
                all.push(program(input, None, None));
            }
            all
        } else {
            let entries = input.entries.iter();
            entries
                .map(|entry| program(input, Some(entry), started_from(input, &entry.0)))
                .collect()
        };
        Self {
            schema: SCHEMA,
            target: input.target.to_owned(),
            build: if input.release { "release" } else { "debug" },
            profile: input.profile.map(Profile::identity),
            firmware: (input.profile)
                .and_then(|profile| profile.firmware.as_ref())
                .map(|firmware| format!("{} {}", firmware.name, firmware.identity)),
            runtime: input.runtime.to_vec(),
            programs,
        }
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).expect("a report is plain data")
    }

    /// An error for each region and limit that is too small.
    pub fn problems(&self) -> Vec<Diagnostic> {
        let overruns = self.programs.iter().flat_map(|program| {
            let what = program.artifact.as_ref().map_or_else(
                || program.entry.clone().unwrap_or_else(|| "the build".into()),
                |built| built.path.clone(),
            );
            (program.overruns.iter()).map(move |overrun| overrun.diagnostic(&what))
        });
        overruns.collect()
    }
}

impl Overrun {
    fn diagnostic(&self, what: &str) -> Diagnostic {
        let mut entries: Vec<_> = self.entries.iter().collect();
        entries.sort_by_key(|entry| Reverse(entry.bytes));
        let entries = (entries.iter())
            .map(|entry| format!("{} {}", entry.name, entry.bytes))
            .collect::<Vec<_>>();
        let listed = if entries.is_empty() {
            String::new()
        } else {
            format!(": {}", entries.join(", "))
        };
        Diagnostic::new(
            codes::P073,
            Severity::Error,
            format!(
                "`{what}` needs {} bytes of `{}`, which has {}, {} too few{listed}",
                self.required,
                self.place,
                self.available,
                self.required - self.available,
            ),
        )
    }
}

/// The file the entry `name` starts from. A backend that writes a module and
/// no runner names the module after the entry. When the runner is a script that
/// loads the only module of the build, the program is that module.
fn started_from<'a>(input: &Input<'a>, name: &str) -> Option<&'a Artifact> {
    let runner = (input.runners.iter())
        .find(|(entry, _)| entry == name)
        .and_then(|(_, path)| input.artifacts.iter().find(|file| file.path == *path));
    if runner.is_some_and(|file| parts::stage(file) == Some(Stage::GeneratedSource)) {
        let mut modules = (input.artifacts.iter()).filter(|file| {
            file.kind != ArtifactKind::Resource && parts::stage(file) == Some(Stage::WebAssembly)
        });
        if let (Some(module), None) = (modules.next(), modules.next()) {
            return Some(module);
        }
    }
    runner.or_else(|| {
        input.artifacts.iter().find(|file| {
            let path = Path::new(&file.path);
            parts::stage(file).is_some() && path.file_stem().is_some_and(|stem| stem == name)
        })
    })
}

fn program(
    input: &Input<'_>,
    entry: Option<&(String, String)>,
    file: Option<&Artifact>,
) -> Program {
    let mut known = Known::new();
    let mut figures;
    let stage = file.and_then(parts::stage);
    match file.zip(stage) {
        None | Some((_, Stage::GeneratedSource)) => figures = parts::sources(input.artifacts),
        Some((file, stage)) => figures = parts::figures(input.target, file, stage, &mut known),
    }
    let name = entry.map_or(LIBRARY, |(name, _)| name);
    let areas = input.static_areas.get(name);
    // an engine reserves the areas of the modules it loads, which may be fewer
    let loads = matches!(stage, None | Some(Stage::GeneratedSource));
    if let Some(bytes) = areas.and_then(|areas| static_areas::total(areas))
        && (bytes == 0 || !loads)
    {
        known.insert(Use::Static, bytes);
    }
    let planned = input.profile.is_some() || stage == Some(Stage::VmImage);
    if planned || areas.is_some() {
        let all = |it: &Use| planned || *it == Use::Static;
        uses(input, &known, areas.map(Vec::as_slice), all, &mut figures);
    }
    let identity = file.map(|file| sha256(&file.contents));
    let modules = (stage == Some(Stage::GeneratedSource)).then(|| parts::modules(input.artifacts));
    let mut allocations = Allocations::unknown("only a run shows how many there are".into());
    if let Some((profile, ran_as)) = input
        .profile
        .zip(modules.as_deref().or(identity.as_deref()))
        && let Some(measured) = &profile.measured
    {
        allocations = ran(input.target, ran_as, profile, measured, &mut figures);
    }
    if stage.is_some_and(|stage| stage != Stage::VmImage) {
        figures.push(Figure::unknown(
            "process",
            Quantity::TargetMemory,
            "only a run shows how much memory the process takes",
        ));
    }
    let fits = (input.profile).map_or_else(Vec::new, |profile| profile.fit(&known));
    let mut overruns: Vec<Overrun> = (fits.iter())
        .filter(|fit| fit.missing().is_some())
        .map(|fit| Overrun {
            place: fit.region.clone(),
            required: fit.at_start,
            available: fit.capacity,
            entries: fit.entries.clone(),
        })
        .collect();
    let above = (input.profile).map_or_else(Vec::new, |profile| profile.above_limit(&known));
    overruns.extend(above.into_iter().map(|(it, required, available)| Overrun {
        place: format!("limits.{}", it.name()),
        required,
        available,
        entries: Vec::new(),
    }));
    Program {
        entry: entry.map(|(name, _)| name.clone()),
        module: entry.map(|(_, module)| module.clone()),
        artifact: file
            .zip(stage)
            .zip(identity)
            .map(|((file, stage), sha256)| Built {
                path: file.path.clone(),
                stage,
                bytes: file.contents.len() as u64,
                sha256,
                program: modules,
                toolchain: parts::toolchain(&file.contents, stage),
            }),
        figures,
        allocations,
        regions: (fits.into_iter())
            .map(|fit| Region {
                unassigned: fit.unassigned(),
                fit,
            })
            .collect(),
        overruns,
    }
}

/// What each use of the target's memory takes.
fn uses(
    input: &Input<'_>,
    known: &Known,
    areas: Option<&[StaticArea]>,
    shown: impl Fn(&Use) -> bool,
    figures: &mut Vec<Figure>,
) {
    if let Some(limit) = input.heap_limit {
        figures.push(Figure {
            name: "counted heap".into(),
            of: Quantity::GuestMemory,
            bytes: Some(limit),
            basis: Basis::Limit,
            source: "the option `heap-bytes`; counts values, not the memory they are kept in"
                .into(),
        });
    }
    for it in Use::ALL.into_iter().filter(shown) {
        let limit = (input.profile).and_then(|profile| profile.limits.get(&it));
        let figure = if let Some(&bytes) = known.get(&it) {
            Figure {
                name: it.name().into(),
                of: Quantity::TargetMemory,
                bytes: Some(bytes),
                basis: Basis::Exact,
                source: match areas.filter(|_| it == Use::Static) {
                    Some(areas) => static_areas::listed(areas),
                    None => "the built file".into(),
                },
            }
        } else if let Some(areas) = areas.filter(|_| it == Use::Static)
            && let Some(bytes) = static_areas::total(areas)
        {
            Figure {
                name: it.name().into(),
                of: Quantity::TargetMemory,
                bytes: Some(bytes),
                basis: Basis::Limit,
                source: format!("with every module loaded, {}", static_areas::listed(areas)),
            }
        } else if let Some(&bytes) = limit {
            Figure {
                name: it.name().into(),
                of: Quantity::TargetMemory,
                bytes: Some(bytes),
                basis: Basis::Limit,
                source: format!("`target.{}.limits.{}`", input.target, it.name()),
            }
        } else {
            Figure::unknown(
                it.name(),
                Quantity::TargetMemory,
                format!("`target.{}.limits.{}` is not set", input.target, it.name()),
            )
        };
        figures.push(figure);
    }
}

/// What a run showed, when it ran the program `identity` names.
fn ran(
    target: &str,
    identity: &str,
    profile: &Profile,
    measured: &Measured,
    figures: &mut Vec<Figure>,
) -> Allocations {
    if let Some(what) = measured.differs(target, identity, profile.firmware.as_ref()) {
        let why = format!("`{}` was measured with another {what}", measured.path);
        figures.push(Figure::unknown("peaks", Quantity::TargetMemory, &why));
        return Allocations::unknown(why);
    }
    let run = &measured.run;
    let source = match &run.engine {
        Some(engine) => format!("`{}`, {engine}", measured.path),
        None => format!("`{}`", measured.path),
    };
    let peaks = (run.peaks.iter()).map(|(it, &bytes)| (format!("{} at most", it.name()), bytes));
    let others = [
        ("allocator at most", run.allocator),
        ("used of the buffers", run.used),
        ("heap after the run", run.retained),
        ("backing after the run", run.backing),
    ];
    let others = (others.into_iter()).filter_map(|(name, bytes)| Some((name.to_owned(), bytes?)));
    figures.extend(peaks.chain(others).map(|(name, bytes)| Figure {
        name,
        of: Quantity::TargetMemory,
        bytes: Some(bytes),
        basis: Basis::Measured,
        source: source.clone(),
    }));
    figures.extend((run.unmeasured.iter()).map(|(name, why)| {
        Figure::unknown(&format!("{name} at most"), Quantity::TargetMemory, why)
    }));
    Allocations {
        made: run.made.clone(),
        ..match run.allocations {
            Some(count) => Allocations {
                count: Some(count),
                basis: Basis::Measured,
                source,
                made: BTreeMap::new(),
            },
            None if run.made.is_empty() => {
                Allocations::unknown(format!("{source} does not count them"))
            }
            None => Allocations::unknown(format!(
                "the engine does not count them; `{}` counts what the runtime made",
                measured.path
            )),
        }
    }
}

impl Allocations {
    fn unknown(why: String) -> Self {
        Self {
            count: None,
            basis: Basis::Unknown,
            source: why,
            made: BTreeMap::new(),
        }
    }
}

impl Figure {
    fn unknown(name: &str, of: Quantity, why: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            of,
            bytes: None,
            basis: Basis::Unknown,
            source: why.into(),
        }
    }
}
