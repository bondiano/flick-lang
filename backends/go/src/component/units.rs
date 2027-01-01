//! Emission in units: one module at a time, from its own IR and the outlines
//! the plan hands it. Every part of the program an answer depends on reaches
//! the call as data, so equal calls give equal files and a host may keep them.
//!
//! Debug builds of one executable go this way. A release build reads the
//! bodies of other modules, and a test program has a runner of its own.

mod plan;
mod summary;

use std::collections::BTreeMap;

use flick_backend::units::{
    BackendUnits, Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, ModuleSummary, Remainder,
    UNITS_CAPABILITY, UnitReport,
};
use flick_backend::{
    BuildRequest, BuildResult, Capability, Diagnostic, Inputs, Mode, ModuleRole, Profile,
    check_unit_storage,
};
use flick_backend_support::Known;
use flick_ir::Module;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use super::data::{BuildKind, Command, Data};
use super::emit::{Code, add, diagnostic, source};
use super::{Go, failure};
use crate::codegen::Input;
use crate::codegen::units::{self, Whole};
use plan::Facts;
use summary::Summary;

/// The profiles emitted in units.
pub(super) fn capability() -> Capability {
    Capability {
        name: format!("{UNITS_CAPABILITY}debug"),
        version: "0.1.0".into(),
    }
}

/// Refuses a build that is no debug build of an application.
fn supported(request: &BuildRequest, data: &Data) -> Result<(), Vec<Diagnostic>> {
    let whole = request.target.profile != Profile::Debug
        || data.kind == BuildKind::Library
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

fn encode(value: &impl Serialize) -> Vec<u8> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes).expect("plain unit data encodes");
    bytes
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, Vec<Diagnostic>> {
    flick_ir::from_cbor_slice(bytes).map_err(|e| refused(format!("unit data: {e}")))
}

/// What the closing call makes the files of the program from.
#[derive(Serialize, Deserialize)]
struct Closing {
    /// The name of the program.
    program: String,
    whole: Whole,
}

impl BackendUnits for Go {
    fn summarize(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<ModuleOutline, Vec<Diagnostic>> {
        let mut data = Data::read_unbound(request, inputs)?;
        supported(request, &data)?;
        only(request, &data)?;
        let storage = flick_ir::PRIVATE_STORAGE_CAPABILITIES;
        check_unit_storage(request, &data.program, &storage)?;
        data.check_modules(request)?;
        Ok(ModuleOutline {
            summary: encode(&Summary::of(data.program.modules.remove(0))),
            offers: vec![],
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
        emit(&data, module, is_own, decode(facts)?)
    }

    fn conclude(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        reports: &[UnitReport],
        inputs: &mut dyn Inputs,
    ) -> Result<Conclusion, Vec<Diagnostic>> {
        let data = Data::read_unbound(request, inputs)?;
        supported(request, &data)?;
        let Closing { program, whole } = decode(facts)?;
        let reports = (reports.iter())
            .map(|given| Ok((given.module.clone(), decode(&given.report)?)))
            .collect::<Result<BTreeMap<_, _>, Vec<Diagnostic>>>()?;
        let concluded = units::conclude(&whole, reports)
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

fn emit(
    data: &Data,
    module: &Module,
    is_own: bool,
    facts: Facts,
) -> Result<EmittedUnit, Vec<Diagnostic>> {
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
    let paths = (data.facts.get(&module.name))
        .filter(|_| is_own)
        .map(|facts| (module.name.clone(), facts.line_path.clone()))
        .into_iter()
        .collect();
    let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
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
    let emitted = units::emit(&input, at, &items, &packages)
        .map_err(|unsupported| unsupported.into_iter().map(diagnostic).collect::<Vec<_>>())?;
    Ok(EmittedUnit {
        artifacts: (emitted.files.into_iter())
            .map(|(path, text)| source(&program, &path, text))
            .collect(),
        needs: vec![],
        report: encode(&emitted.report),
        offers: vec![],
    })
}

/// The remainder of a plan of `program`.
fn closing(program: String, whole: Whole) -> Remainder {
    Remainder::Closing(encode(&Closing { program, whole }))
}
