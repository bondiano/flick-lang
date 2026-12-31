//! Emission in units: one module at a time, from its own IR and the facts the
//! plan hands it. Every part of the program an answer depends on reaches the
//! call as data, so equal calls give equal files and a host may keep them.
//!
//! Debug builds of an application go this way. The others need the whole
//! program: a release build reads the bodies of other modules, and
//! TypeScript, declarations, libraries and ahead-of-time schemas its types,
//! exports or files.

mod plan;
mod summary;

use flick_backend::units::{
    BackendUnits, EmissionPlan, EmittedUnit, ModuleSummary, UNITS_CAPABILITY,
};
use flick_backend::{
    ArtifactKind, BuildRequest, Capability, Diagnostic, Inputs, Mode, ModuleRole, Profile,
    check_unit_storage,
};
use flick_ir::Module;
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::collections::{BTreeMap, HashMap, HashSet};

use super::Javascript;
use super::data::{BuildKind, Data, supported_storage};
use super::emit::{artifact, mapped};
use super::failure;
use crate::codegen::{self, Known, Options, RuntimeLayout};
use plan::Facts;
use summary::Summary;

/// The profiles emitted in units.
pub(super) fn capabilities() -> impl Iterator<Item = Capability> {
    ["debug"].into_iter().map(|profile| Capability {
        name: format!("{UNITS_CAPABILITY}{profile}"),
        version: "0.1.0".into(),
    })
}

/// Refuses a build whose files are not those of its modules one by one.
fn supported(request: &BuildRequest, data: &Data) -> Result<(), Vec<Diagnostic>> {
    let whole = data.typescript
        || data.declarations
        || data.schema_aot
        || data.inspect
        || data.check
        || data.kind == BuildKind::Library
        || request.target.profile != Profile::Debug
        || (request.modules.iter()).any(|m| m.role == ModuleRole::External);
    if whole {
        return Err(failure("this build needs the whole program at once"));
    }
    Ok(())
}

/// The module a unit request is about, with whether it is built in.
fn only<'a>(request: &BuildRequest, data: &'a Data) -> Result<(&'a Module, bool), Vec<Diagnostic>> {
    match (data.program.modules.as_slice(), request.modules.as_slice()) {
        ([module], [meta])
            if request.target.mode == Mode::PerModule
                && meta.name == module.name
                && request.module_root.as_deref() == Some(module.name.as_str()) =>
        {
            Ok((module, meta.role == ModuleRole::Builtin))
        }
        _ => Err(failure("a unit request holds one module, its root")),
    }
}

fn encode(value: &impl Serialize) -> Vec<u8> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes).expect("plain unit data encodes");
    bytes
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, Vec<Diagnostic>> {
    ciborium::from_reader(bytes).map_err(|e| failure(format!("unit data: {e}")))
}

impl BackendUnits for Javascript {
    fn summarize(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<Vec<u8>, Vec<Diagnostic>> {
        let data = Data::read(request, inputs)?;
        supported(request, &data)?;
        let (module, _) = only(request, &data)?;
        check_unit_storage(request, &data.program, &supported_storage())?;
        data.check_modules(request)?;
        Ok(encode(&Summary::of(module, &data)))
    }

    fn plan(
        &self,
        request: &BuildRequest,
        summaries: &[ModuleSummary],
        inputs: &mut dyn Inputs,
    ) -> Result<EmissionPlan, Vec<Diagnostic>> {
        plan::plan(request, summaries, inputs)
    }

    fn emit(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        inputs: &mut dyn Inputs,
    ) -> Result<EmittedUnit, Vec<Diagnostic>> {
        let mut data = Data::read(request, inputs)?;
        supported(request, &data)?;
        let facts: Facts = decode(facts)?;
        data.bridge = facts.bridge();
        data.paths = facts.files.iter().cloned().collect();
        data.packages = facts.packages.iter().cloned().collect();
        let (module, builtin) = only(request, &data)?;
        emit(request, &data, module, builtin, &facts)
    }
}

fn emit(
    request: &BuildRequest,
    data: &Data,
    module: &Module,
    builtin: bool,
    facts: &Facts,
) -> Result<EmittedUnit, Vec<Diagnostic>> {
    let sourced: Vec<_> = facts.sourced.iter().map(String::as_str).collect();
    let lang = Known::of_program(&data.program.lang, &sourced);
    let own_facts = (data.facts.get(&module.name))
        .ok_or_else(|| failure("missing JavaScript facts of a unit"))?;
    let builtins: Vec<&str> = (own_facts.builtin)
        .then_some(module.name.as_str())
        .into_iter()
        .collect();
    let stubs: HashMap<_, _> = (facts.stubs.iter())
        .map(|(name, message)| ((module.name.clone(), name.clone()), message.clone()))
        .collect();
    let sync_calls = (facts.sync.iter())
        .map(|(key, dicts, arity)| (key.clone(), (*dicts, *arity)))
        .collect();
    let options = Options {
        builtins: &builtins,
        paths: Some(&data.paths),
        packages: &data.packages,
        resolved: &data.foreign,
        typescript: None,
        release: false,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: data.labels,
        rt: data.rt,
        effect_bridge: data.bridge,
        lang: &lang,
        adapter_stubs: Some(&stubs),
        types: None,
        sync_calls: Some(&sync_calls),
    };
    let mut artifacts = Vec::new();
    let mut needs = Vec::new();
    if builtin {
        let kept = (facts.kept.iter())
            .map(|&i| module.items.get(i).cloned())
            .collect::<Option<_>>()
            .ok_or_else(|| failure("the plan keeps an item its module does not have"))?;
        let kept = Module {
            items: kept,
            ..module.clone()
        };
        let output = codegen::js(&kept, &options);
        let path = options.path(&module.name);
        artifacts.push(artifact(path, ArtifactKind::Source, output.code));
        needs.extend(output.imports);
    } else {
        let layout = RuntimeLayout::from_rows(&facts.layout);
        for (physical, output) in codegen::js_parts(module, &options, &layout) {
            let file = (own_facts.files.iter())
                .find(|f| f.module == physical)
                .ok_or_else(|| failure("missing physical JavaScript file projection"))?;
            mapped(request, data, file, &output, &mut artifacts);
            needs.extend(output.imports);
        }
    }
    known_paths(&needs, &data.paths)?;
    Ok(EmittedUnit {
        artifacts,
        needs,
        report: Vec::new(),
    })
}

/// The path of a module the facts leave out would be a guess.
fn known_paths(
    imports: &[String],
    paths: &BTreeMap<String, String>,
) -> Result<(), Vec<Diagnostic>> {
    match imports.iter().find(|module| !paths.contains_key(*module)) {
        Some(module) => Err(failure(format!("the plan gave no path of `{module}`"))),
        None => Ok(()),
    }
}
