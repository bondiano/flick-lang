//! Emission in units: one module at a time, from its own IR and the outlines
//! the plan hands it. Every part of the program an answer depends on reaches
//! the call as data, so equal calls give equal files and a host may keep them.
//!
//! Builds of one executable go this way. In release a module reads what the
//! others offer of their functions, and is emitted in several rounds. A test
//! program has a runner of its own.

mod links;
mod offers;
mod plan;
mod release;
mod summary;

use std::collections::{BTreeMap, BTreeSet};

use flick_backend::units::{
    BackendUnits, Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, ModuleSummary, Offer,
    UNITS_CAPABILITY, UnitReport,
};
use flick_backend::{
    BuildRequest, BuildResult, Capability, Diagnostic, Inputs, Mode, ModuleRole, Profile,
    check_unit_storage,
};
use flick_backend_support::Known;
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_backend_support::reach;
use flick_ir::{Module, to_cbor as encode};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use super::data::{BuildKind, Command, Data};
use super::emit::{Code, add, diagnostic, source};
use super::{Go, failure};
use crate::codegen::Input;
use crate::codegen::units::{self, ReleaseUnit, Report, Whole};
use crate::specialize::home;
use plan::{Facts, Program};
use summary::Summary;

/// The profiles emitted in units.
pub(super) fn capabilities() -> impl Iterator<Item = Capability> {
    ["debug", "release"].into_iter().map(|profile| Capability {
        name: format!("{UNITS_CAPABILITY}{profile}"),
        version: "0.1.0".into(),
    })
}

/// Refuses a build that does not make one application.
fn supported(request: &BuildRequest, data: &Data) -> Result<(), Vec<Diagnostic>> {
    let whole = data.kind == BuildKind::Library
        || data.sources_only
        || !matches!(data.command, Command::Build | Command::Run | Command::Dev)
        || (request.modules.iter()).any(|m| m.role == ModuleRole::External);
    if whole {
        return Err(refused("this build needs the whole program at once"));
    }
    Ok(())
}

fn refused(why: impl Into<String>) -> Vec<Diagnostic> {
    failure("P012", why)
}

/// The module a unit request is about, with whether it is one of the program's.
fn only<'a>(request: &BuildRequest, data: &'a Data) -> Result<(&'a Module, bool), Vec<Diagnostic>> {
    match (data.program.modules.as_slice(), request.modules.as_slice()) {
        ([module], [meta])
            if request.target.mode == Mode::PerModule
                && meta.name == module.name
                && request.module_root.as_deref() == Some(module.name.as_str()) =>
        {
            Ok((module, meta.role == ModuleRole::Own))
        }
        _ => Err(refused("a unit request holds one module, its root")),
    }
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, Vec<Diagnostic>> {
    flick_ir::from_cbor_slice(bytes).map_err(|e| refused(format!("unit data: {e}")))
}

/// What an emission does, and what it is told of the program for it.
#[derive(Serialize, Deserialize)]
enum Step {
    /// Optimizes a module of the program.
    Optimize(ReviewedPrimitives),
    /// Gives a module the instances its code needs, but for that of these
    /// names, which the program does not reach.
    Specialize(Vec<String>),
    Compile(Facts),
    /// Compiles a module again with these dictionaries, which it lacked.
    Complete(Vec<String>),
}

/// What an emission reports of its module.
#[derive(Serialize, Deserialize)]
enum Reported {
    Optimized,
    Specialized(Box<Summary>),
    Compiled(Box<Report>),
}

/// What a closing call goes on from.
#[derive(Serialize, Deserialize)]
enum Closing {
    /// The modules of a release build are optimized or have their instances.
    Prepared(Program),
    /// The modules are compiled, in release with the dictionaries `live` that
    /// they lacked at first.
    Compiled {
        /// The name of the program.
        program: String,
        whole: Box<Whole>,
        live: Option<BTreeMap<String, Vec<String>>>,
    },
}

impl BackendUnits for Go {
    fn summarize(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<ModuleOutline, Vec<Diagnostic>> {
        let mut data = Data::read_unbound(request, inputs)?;
        supported(request, &data)?;
        let (module, _) = only(request, &data)?;
        let storage = flick_ir::PRIVATE_STORAGE_CAPABILITIES;
        check_unit_storage(request, &data.program, &storage)?;
        data.check_modules(request)?;
        let release = request.target.profile == Profile::Release;
        let offers = release.then(|| offers::of_module(request, &data, module));
        Ok(ModuleOutline {
            offers: offers.unwrap_or_default(),
            summary: encode(&Summary::of(data.program.modules.remove(0), false)),
        })
    }

    fn plan(
        &self,
        request: &BuildRequest,
        summaries: &[ModuleSummary],
        inputs: &mut dyn Inputs,
    ) -> Result<EmissionPlan, Vec<Diagnostic>> {
        let data = Data::read(request, inputs)?;
        supported(request, &data)?;
        plan::plan(request, &data, summaries)
    }

    fn emit(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        inputs: &mut dyn Inputs,
    ) -> Result<EmittedUnit, Vec<Diagnostic>> {
        let data = Data::read(request, inputs)?;
        supported(request, &data)?;
        let (module, is_own) = only(request, &data)?;
        match decode(facts)? {
            Step::Optimize(primitives) => Ok(release::optimize(
                request,
                &data,
                module,
                &primitives,
                inputs,
            )),
            Step::Specialize(idle) => release::specialize(&data, module, is_own, &idle, inputs),
            Step::Compile(facts) => compile(&data, module, is_own, facts, &[], inputs),
            Step::Complete(live) => {
                let facts = offers::earlier(inputs, &module.name, offers::FACTS)?;
                compile(&data, module, is_own, facts, &live, inputs)
            }
        }
    }

    fn conclude(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        reports: &[UnitReport],
        inputs: &mut dyn Inputs,
    ) -> Result<Conclusion, Vec<Diagnostic>> {
        let data = Data::read(request, inputs)?;
        supported(request, &data)?;
        let (program, whole, live) = match decode(facts)? {
            Closing::Prepared(program) => {
                return plan::after(program, &data, reports).map(Conclusion::More);
            }
            Closing::Compiled {
                program,
                whole,
                live,
            } => (program, whole, live),
        };
        let mut compiled = BTreeMap::new();
        for given in reports {
            // one that came to have no code reported an earlier step last
            if let Reported::Compiled(report) = decode(&given.report)? {
                compiled.insert(given.module.clone(), *report);
            }
        }
        let first = live.is_none();
        let live = live.unwrap_or_else(|| {
            units::live_dicts(compiled.iter().map(|(module, report)| (&**module, report)))
        });
        if first && !live.is_empty() {
            let lacking = live.iter();
            let units = lacking.map(|(m, dicts)| (m.clone(), Step::Complete(dicts.clone())));
            let units = units.collect();
            let closing = Closing::Compiled {
                program,
                whole,
                live: Some(live),
            };
            return Ok(Conclusion::More(plan::emission(units, &closing)));
        }
        let concluded = units::conclude(&whole, compiled, &live)
            .ok_or_else(|| refused("the modules do not make one program"))?;
        let go = (request.toolchains.iter().find(|t| t.id == "go"))
            .ok_or_else(|| refused("the go target needs the host tool `go`"))?;
        let mut result = BuildResult {
            artifacts: vec![],
            steps: vec![],
            runtime_dependencies: vec![],
            launches: vec![],
            diagnostics: vec![],
        };
        let code = Code {
            files: concluded.files,
            packages: concluded.packages,
            go_imports: concluded.go_imports,
            runtime: concluded.runtime,
        };
        add(&mut result, &data, Some(go), &program, code);
        Ok(Conclusion::Finished(result))
    }
}

/// Compiles `module` with the dictionaries `live`, which it may leave out.
fn compile(
    data: &Data,
    module: &Module,
    is_own: bool,
    facts: Facts,
    live: &[String],
    inputs: &mut dyn Inputs,
) -> Result<EmittedUnit, Vec<Diagnostic>> {
    let release = facts.single_fiber.map(|single_fiber| ReleaseUnit {
        single_fiber,
        live_dicts: live,
    });
    let mut lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
    let mut made;
    let elsewhere;
    let module = if release.is_some() {
        made = offers::earlier(inputs, &module.name, offers::SPECIALIZED)?;
        elsewhere = offers::source_of_lines(&mut made, lines.len());
        lines.push(&elsewhere);
        &made
    } else {
        module
    };
    let kept_facts = release.is_some().then(|| encode(&facts));
    let (program, items, before) = (facts.program.clone(), facts.items.clone(), facts.before);
    let packages = facts.packages.clone();
    let (others, builtins) = facts.modules()?;
    let mut own: Vec<&Module> = others.iter().collect();
    let mut builtins: Vec<&Module> = builtins.iter().collect();
    let side = if is_own { &mut own } else { &mut builtins };
    if before > side.len() || items.iter().any(|&i| i >= module.items.len()) {
        return Err(refused("the plan is not of this module"));
    }
    side.insert(before, module);
    let at = if is_own { before } else { own.len() + before };
    let mut paths: BTreeMap<String, String> = (data.facts.get(&module.name))
        .filter(|_| is_own)
        .map(|facts| (module.name.clone(), facts.line_path.clone()))
        .into_iter()
        .collect();
    if release.is_some() {
        let kept = offers::Kept::default();
        let others = offers::Offered::new(&module.name, false, inputs, &kept);
        let names = items.iter().flat_map(|&i| reach::defined(&module.items[i]));
        let homes: BTreeSet<String> = names
            .map(|name| home(&module.name, &name).to_owned())
            .filter(|home| *home != module.name)
            .collect();
        let found = homes.into_iter().filter_map(|home| {
            let path = others.line_path(&home)?.to_owned();
            Some((home, path))
        });
        paths.extend(found);
    }
    let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
    let input = Input {
        own: &own,
        builtins: &builtins,
        entry: "",
        suites: &[],
        test: false,
        paths: &paths,
        lines: &lines,
        sources: &sources,
        foreign: &data.foreign,
        bindings: &data.bindings,
        lang: &Known::of(&data.program.lang),
    };
    let emitted = units::emit(&input, at, &items, &packages, release.as_ref())
        .map_err(|unsupported| unsupported.into_iter().map(diagnostic).collect::<Vec<_>>())?;
    Ok(EmittedUnit {
        artifacts: (emitted.files.into_iter())
            .map(|(path, text)| source(&program, &path, text))
            .collect(),
        needs: vec![],
        offers: (kept_facts.into_iter())
            .filter(|_| live.is_empty() && emitted.report.lacks_dicts())
            .map(|value| Offer {
                name: offers::FACTS.into(),
                value,
            })
            .collect(),
        report: encode(&Reported::Compiled(Box::new(emitted.report))),
    })
}
