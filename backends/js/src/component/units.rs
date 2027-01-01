//! Emission in units: one module at a time, from its own IR and the facts the
//! plan hands it. Every part of the program an answer depends on reaches the
//! call as data, so equal calls give equal files and a host may keep them.
//!
//! Builds of an application go this way. In release a module reads what the
//! others offer of their functions, and the library follows the program's
//! own modules. TypeScript, declarations, libraries and ahead-of-time schemas
//! need the types, exports or files of the whole program at once.

mod library;
mod offers;
mod plan;
mod summary;

use flick_backend::units::{
    BackendUnits, Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, ModuleSummary,
    UNITS_CAPABILITY, UnitReport,
};
use flick_backend::{
    ArtifactKind, BuildRequest, Capability, Diagnostic, Inputs, Mode, ModuleRole, Profile,
    check_unit_storage,
};
use flick_backend_support::reach::{self, Key};
use flick_ir::Module;
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use typed_arena::Arena;

use super::Javascript;
use super::data::{BuildKind, Data, supported_storage};
use super::emit::{artifact, mapped};
use super::spans::{self, Work};
use super::{failure, optimize};
use crate::codegen::{self, Known, Options, RuntimeLayout};
use library::Report;
use offers::{Offered, Program};
use plan::Facts;
use summary::{Release, Summary};

/// The profiles emitted in units.
pub(super) fn capabilities() -> impl Iterator<Item = Capability> {
    ["debug", "release"].into_iter().map(|profile| Capability {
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
        || (request.modules.iter()).any(|m| m.role == ModuleRole::External);
    if whole {
        return Err(failure("this build needs the whole program at once"));
    }
    Ok(())
}

fn release(request: &BuildRequest) -> bool {
    request.target.profile == Profile::Release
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
    ) -> Result<ModuleOutline, Vec<Diagnostic>> {
        let data = spans::read(inputs, |inputs| Data::read(request, inputs))?;
        supported(request, &data)?;
        let (module, _) = only(request, &data)?;
        check_unit_storage(request, &data.program, &supported_storage())?;
        data.check_modules(request)?;
        let summary = Summary {
            release: release(request).then(|| Release::of(module, &data)),
            ..Summary::of(module, &data)
        };
        Ok(ModuleOutline {
            summary: encode(&summary),
            offers: offers::offers(request, &data, module),
        })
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
        let mut data = spans::read(inputs, |inputs| Data::read(request, inputs))?;
        supported(request, &data)?;
        let facts: Facts = decode(facts)?;
        data.bridge = facts.bridge();
        emit(request, &data, &facts, inputs)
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
        library::conclude(request, &data, decode(facts)?, reports)
    }
}

fn emit(
    request: &BuildRequest,
    data: &Data,
    facts: &Facts,
    inputs: &mut dyn Inputs,
) -> Result<EmittedUnit, Vec<Diagnostic>> {
    let (module, builtin) = only(request, data)?;
    let layouts = facts.release.iter().flat_map(|release| &release.layouts);
    let layouts = layouts.cloned().collect();
    let declarations = Arena::new();
    let name = module.name.clone();
    let offered = Offered::new(inputs);
    let program = Program::new(
        &name,
        &offered,
        data.rt,
        data.bridge,
        layouts,
        &declarations,
    );
    let is_own = |module: &str| offered.sourced(module);
    let sourced: Vec<_> = facts.sourced.iter().map(String::as_str).collect();
    let table = data.program.lang.clone();
    let lang = Known::of_program(&table, &sourced).asking(&is_own);

    let kept = builtin.then(|| keeping(module, &facts.kept)).transpose()?;
    let given = kept.as_ref().unwrap_or(module);
    let optimized = facts.release.as_ref().map(|release| {
        let named = |name: &str| facts.named.contains(name);
        let primitives = &release.primitives;
        optimize::module_among(request, data, given, &lang, primitives, &named, &program)
    });
    let code = optimized.as_ref().unwrap_or(given);

    let places = offered.places(code);
    let own_facts =
        (data.facts.get(&name)).ok_or_else(|| failure("missing JavaScript facts of a unit"))?;
    let builtins: Vec<&str> = (own_facts.builtin)
        .then_some(name.as_str())
        .into_iter()
        .collect();
    let stubs: HashMap<_, _> = (facts.stubs.iter())
        .map(|(item, message)| ((name.clone(), item.clone()), message.clone()))
        .collect();
    let options = Options {
        builtins: &builtins,
        paths: Some(&places.paths),
        packages: &places.packages,
        resolved: &data.foreign,
        typescript: None,
        release: facts.release.is_some(),
        workers: &program,
        direct: &program,
        labels: data.labels,
        rt: data.rt,
        effect_bridge: data.bridge,
        lang: &lang,
        adapter_stubs: Some(&stubs),
        types: Some(&program),
        sync_calls: Some(&program),
    };
    let mut artifacts = Vec::new();
    let mut needs = Vec::new();
    if builtin {
        let output = spans::timed(data.spans, Work::Print, || codegen::js(code, &options));
        let path = options.path(&name);
        artifacts.push(artifact(path, ArtifactKind::Source, output.code));
        needs.extend(output.imports);
    } else {
        let layout = RuntimeLayout::from_rows(&places.layout);
        for (physical, output) in spans::timed(data.spans, Work::Print, || {
            codegen::js_parts(code, &options, &layout)
        }) {
            let file = (own_facts.files.iter())
                .find(|f| f.module == physical)
                .ok_or_else(|| failure("missing physical JavaScript file projection"))?;
            mapped(request, data, file, &output, &mut artifacts);
            needs.extend(output.imports);
        }
    }
    known_paths(&needs, &places.paths)?;
    let report = match &optimized {
        None => vec![],
        Some(code) if builtin => encode(&Report::Library(new_uses(code, given))),
        Some(code) => encode(&Report::Own(
            Box::new(Summary::of(code, data)),
            needs.clone(),
        )),
    };
    Ok(EmittedUnit {
        artifacts,
        needs,
        report,
    })
}

/// `module` with only the items `kept` names, by index.
fn keeping(module: &Module, kept: &[usize]) -> Result<Module, Vec<Diagnostic>> {
    let items = kept.iter().map(|&i| module.items.get(i).cloned());
    let items = items.collect::<Option<_>>();
    Ok(Module {
        items: items.ok_or_else(|| failure("the plan keeps an item its module does not have"))?,
        ..module.clone()
    })
}

/// What `optimized` uses and `given` did not.
fn new_uses(optimized: &Module, given: &Module) -> Vec<Key> {
    let uses = |module: &Module| {
        let mut uses = Vec::new();
        module
            .items
            .iter()
            .for_each(|item| reach::uses(item, &mut uses));
        uses.into_iter().collect::<BTreeSet<_>>()
    };
    uses(optimized).difference(&uses(given)).cloned().collect()
}

/// The path of a module the program does not have would be a guess.
fn known_paths(
    imports: &[String],
    paths: &BTreeMap<String, String>,
) -> Result<(), Vec<Diagnostic>> {
    match imports.iter().find(|module| !paths.contains_key(*module)) {
        Some(module) => Err(failure(format!("no module offers the path of `{module}`"))),
        None => Ok(()),
    }
}
