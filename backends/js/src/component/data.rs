//! Decode only declared plain inputs, without compiler objects or callbacks.

use super::options::runtime_options;
pub(super) use super::options::{BuildKind, LibraryFormat};
use super::{failure, value_abi};
use crate::codegen::{EffectBridge, Labels, Resolved, ts::Typed};
use crate::{exports, foreign_meta, inline};
use flick_backend::spans::Spans;
use flick_backend::{
    BuildRequest, Diagnostic, Inputs, JAVASCRIPT_SOURCE_PATHS, JavascriptProjection,
    JavascriptSourcePaths, ModuleRole, Severity, Span, TypescriptModuleProjection,
    validate_source_spans,
};
use flick_backend_support::bridge_select;
use flick_ir::{Expr, ExprKind, OpClass, Program};
use std::collections::{BTreeMap, BTreeSet};
use std::iter;

#[allow(
    clippy::struct_excessive_bools,
    reason = "one per declared JS backend option"
)]
pub(super) struct Data {
    pub program: Program,
    pub facts: BTreeMap<String, JavascriptProjection>,
    /// The source path tables the files of `facts` index.
    pub source_paths: Vec<Vec<String>>,
    pub paths: BTreeMap<String, String>,
    pub typed: BTreeMap<String, Typed>,
    typed_paths: BTreeMap<String, String>,
    pub sources: Vec<String>,
    pub packages: BTreeMap<String, String>,
    pub foreign: Vec<Resolved>,
    pub rt: bool,
    pub typescript: bool,
    pub declarations: bool,
    pub schema_aot: bool,
    pub inspect: bool,
    pub check: bool,
    pub devtools: Option<String>,
    pub labels: Labels,
    pub kind: BuildKind,
    pub format: LibraryFormat,
    pub global_name: Option<String>,
    pub bridge: EffectBridge,
    /// Told what the generation works on.
    pub spans: &'static dyn Spans,
}

/// The storage a program may demand of this backend.
pub(super) fn supported_storage() -> Vec<&'static str> {
    (flick_ir::PRIVATE_STORAGE_CAPABILITIES.into_iter())
        .chain([flick_ir::STORAGE_REUSE_CAPABILITY])
        .collect()
}

impl Data {
    pub fn read(request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<Self, Vec<Diagnostic>> {
        let program = Program::from_cbor(&request.program).map_err(|e| failure(e.to_string()))?;
        let mut facts: BTreeMap<String, JavascriptProjection> = BTreeMap::new();
        let mut typed = BTreeMap::new();
        let mut typed_paths = BTreeMap::new();
        for projection in &request.projections {
            let bytes = inputs
                .read(&projection.input)
                .map_err(|e| failure(format!("projection input: {e:?}")))?;
            match (
                projection.schema.name.as_str(),
                projection.schema.version.as_str(),
            ) {
                ("flick.javascript", "0.2.0") => {
                    let value = ciborium::from_reader(&bytes[..])
                        .map_err(|e| failure(format!("JS facts: {e}")))?;
                    if facts.insert(projection.module.clone(), value).is_some() {
                        return Err(failure("duplicate JavaScript projection"));
                    }
                }
                ("flick.typescript", "0.2.0") => {
                    let value: TypescriptModuleProjection = ciborium::from_reader(&bytes[..])
                        .map_err(|e| failure(format!("TS facts: {e}")))?;
                    for file in value.files {
                        typed_paths.insert(file.module.clone(), file.output);
                        let value = file.projection;
                        if typed
                            .insert(
                                file.module,
                                Typed {
                                    declarations: value.declarations,
                                    annotations: value
                                        .annotations
                                        .into_iter()
                                        .map(|v| (v.key, v.value))
                                        .collect(),
                                    imports: value.imports,
                                    modules: value.modules,
                                },
                            )
                            .is_some()
                        {
                            return Err(failure("duplicate physical TypeScript projection"));
                        }
                    }
                }
                _ => {
                    return Err(failure(format!(
                        "unsupported projection {}@{}",
                        projection.schema.name, projection.schema.version
                    )));
                }
            }
        }
        let source_paths = if facts.is_empty() {
            Vec::new()
        } else {
            source_path_tables(inputs)?
        };
        let paths = physical_paths(request, &facts)?;
        let sources = request
            .sources
            .iter()
            .map(|source| {
                let bytes = inputs
                    .read(&source.input)
                    .map_err(|e| failure(format!("source input: {e:?}")))?;
                String::from_utf8(bytes).map_err(|e| failure(format!("source encoding: {e}")))
            })
            .collect::<Result<_, _>>()?;
        let parsed = runtime_options(request)?;
        let bridge = select_bridge(request, &program, parsed.rt);
        let packages = request
            .modules
            .iter()
            .filter_map(|m| m.package.as_ref().map(|p| (m.name.clone(), p.clone())))
            .collect();
        Ok(Self {
            program,
            facts,
            source_paths,
            paths,
            typed,
            typed_paths,
            sources,
            packages,
            foreign: foreign_bindings(request)?,
            rt: parsed.rt,
            typescript: parsed.typescript,
            declarations: parsed.declarations,
            schema_aot: parsed.schema_aot,
            inspect: parsed.inspect,
            check: parsed.check,
            devtools: parsed.devtools,
            labels: parsed.labels,
            kind: parsed.kind,
            format: parsed.format,
            global_name: parsed.global_name,
            bridge,
            spans: &(),
        })
    }

    fn check_foreign(&self, request: &BuildRequest) -> Result<(), Vec<Diagnostic>> {
        let own_modules: BTreeSet<&str> = request
            .modules
            .iter()
            .filter(|m| m.role == ModuleRole::Own)
            .map(|m| m.name.as_str())
            .collect();
        let mut foreign_diagnostics: Vec<Diagnostic> =
            foreign_meta::validate_program(&self.program, &own_modules)
                .into_iter()
                .chain(inline::validate_program(
                    &self.program,
                    &self.sources,
                    &own_modules,
                ))
                .map(|d| Diagnostic {
                    code: d.code.into(),
                    severity: Severity::Error,
                    message: d.message,
                    span: Some(Span {
                        file: d.span.file.index(),
                        start: d.span.start,
                        end: d.span.end,
                    }),
                    notes: vec![],
                })
                .collect();
        if !foreign_diagnostics.is_empty() {
            foreign_diagnostics.sort_by_key(|d| {
                d.span
                    .as_ref()
                    .map_or((u32::MAX, u32::MAX, u32::MAX), |s| (s.file, s.start, s.end))
            });
            return Err(foreign_diagnostics);
        }
        Ok(())
    }

    pub fn check(&self, request: &BuildRequest) -> Result<(), Vec<Diagnostic>> {
        flick_backend::check_storage(request, &self.program, &supported_storage())?;
        self.check_modules(request)
    }

    /// [`Self::check`] without the storage the program demands.
    pub fn check_modules(&self, request: &BuildRequest) -> Result<(), Vec<Diagnostic>> {
        if request.sources.len() != self.program.files.len()
            || self.sources.len() != request.sources.len()
        {
            return Err(failure("source table disagrees with the portable program"));
        }
        for (source, text) in request.sources.iter().zip(&self.sources) {
            let starts = iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1));
            if !source.line_starts.iter().map(|&i| i as usize).eq(starts) {
                return Err(failure("source has an invalid line index"));
            }
        }
        validate_source_spans(
            &self.program,
            &self.sources.iter().map(String::as_str).collect::<Vec<_>>(),
        )
        .map_err(failure)?;
        self.check_foreign(request)?;
        self.check_exports(request)?;
        if self.check {
            return Ok(());
        }
        for module in &self.program.modules {
            let meta = request
                .modules
                .iter()
                .find(|m| m.name == module.name)
                .ok_or_else(|| failure("IR module has no metadata"))?;
            let facts = self.facts.get(&module.name).ok_or_else(|| {
                failure(format!(
                    "missing flick.javascript@0.2.0 for {}",
                    module.name
                ))
            })?;
            let mut names = BTreeSet::new();
            for file in &facts.files {
                let table = self.source_paths.get(file.source_paths as usize);
                if !names.insert(&file.module)
                    || table.is_none_or(|paths| paths.len() != self.sources.len())
                {
                    return Err(failure(
                        "inconsistent JavaScript file layout or source map paths",
                    ));
                }
                if self.typescript && self.typed_paths.get(&file.module) != Some(&file.output) {
                    return Err(failure(format!(
                        "missing TypeScript projection for {}",
                        file.module
                    )));
                }
            }
            if !facts
                .files
                .iter()
                .any(|f| f.module == module.name && f.output == meta.output)
            {
                return Err(failure(
                    "module output disagrees with JavaScript projection",
                ));
            }
            if !self.rt && meta.role == ModuleRole::Own {
                let mut diagnostics = Vec::new();
                for item in &module.items {
                    item.each_body(&mut |e| control(e, &mut diagnostics));
                }
                if !diagnostics.is_empty() {
                    return Err(diagnostics);
                }
            }
        }
        self.check_entries(request)
    }

    pub fn check_exports(&self, request: &BuildRequest) -> Result<(), Vec<Diagnostic>> {
        let diagnostics = exports::validate_request(&self.program, &request.exports);
        if diagnostics.is_empty() {
            Ok(())
        } else {
            Err(diagnostics)
        }
    }

    pub fn check_entries(&self, request: &BuildRequest) -> Result<(), Vec<Diagnostic>> {
        for entry in &request.entries {
            let facts = self
                .facts
                .get(&entry.symbol.module)
                .and_then(|f| f.entries.iter().find(|e| e.name == entry.name))
                .ok_or_else(|| failure("missing entry classification"))?;
            if !request.modules.iter().any(|m| m.name == facts.module) {
                return Err(failure("entry defining module is outside the graph"));
            }
        }
        Ok(())
    }
}

fn control(expr: &Expr, diagnostics: &mut Vec<Diagnostic>) {
    if let ExprKind::Handle(handler) = &expr.kind
        && handler
            .effects
            .iter()
            .any(|h| h.operations.iter().any(|o| o.class == OpClass::Control))
    {
        let mut diagnostic = failure(
            "the Effect adapter (`[target.js] runtime = \"effect\"`) does not run handlers of `control` \
             operations; Flick's own runtime (`[target.js] runtime = \"rt\"`) and Go do",
        )
        .remove(0);
        diagnostic.span = Some(flick_backend::Span {
            file: expr.span.file.index(),
            start: expr.span.start,
            end: expr.span.end,
        });
        diagnostics.push(diagnostic);
    }
    expr.each_child(&mut |e| control(e, diagnostics));
}

fn select_bridge(request: &BuildRequest, program: &Program, rt: bool) -> EffectBridge {
    if !rt {
        return EffectBridge::Absent;
    }
    let available = match request.declared_dependencies.as_deref() {
        None => EffectBridge::Available,
        Some(deps) if deps.iter().any(|d| d == "@flick-lang/effect-ts") => EffectBridge::Available,
        Some(_) => EffectBridge::Absent,
    };
    let own_names: BTreeSet<&str> = request
        .modules
        .iter()
        .filter(|m| m.role == ModuleRole::Own)
        .map(|m| m.name.as_str())
        .collect();
    let own = program
        .modules
        .iter()
        .filter(|m| own_names.contains(m.name.as_str()));
    let builtins = program
        .modules
        .iter()
        .filter(|m| !own_names.contains(m.name.as_str()));
    let roots = request
        .entries
        .iter()
        .filter_map(|e| Some((e.runner.clone()?, "run".to_owned())))
        .collect();
    bridge_select::select(own, builtins, available, roots)
}

fn foreign_bindings(request: &BuildRequest) -> Result<Vec<Resolved>, Vec<Diagnostic>> {
    let mut foreign = Vec::new();
    for binding in &request.foreign {
        if binding.abi.name != value_abi::ABI_NAME || binding.abi.version != value_abi::ABI_VERSION
        {
            return Err(vec![Diagnostic {
                code: "F014".into(),
                severity: Severity::Error,
                message: format!(
                    "foreign binding ABI mismatch for `{}` in `{}`: expected `{}@{}`, got `{}@{}`",
                    binding.specifier,
                    binding.module,
                    value_abi::ABI_NAME,
                    value_abi::ABI_VERSION,
                    binding.abi.name,
                    binding.abi.version
                ),
                span: None,
                notes: vec![],
            }]);
        }
        foreign.push(Resolved {
            module: binding.module.clone(),
            spec: binding.specifier.clone(),
            specifier: binding.resolved.clone(),
        });
    }
    Ok(foreign)
}

/// The shared source path tables of `flick.javascript@0.2.0`.
fn source_path_tables(inputs: &mut dyn Inputs) -> Result<Vec<Vec<String>>, Vec<Diagnostic>> {
    let bytes = inputs
        .read(JAVASCRIPT_SOURCE_PATHS)
        .map_err(|e| failure(format!("JS source paths input: {e:?}")))?;
    let read: JavascriptSourcePaths =
        ciborium::from_reader(&bytes[..]).map_err(|e| failure(format!("JS source paths: {e}")))?;
    Ok(read.tables)
}

fn physical_paths(
    request: &BuildRequest,
    facts: &BTreeMap<String, JavascriptProjection>,
) -> Result<BTreeMap<String, String>, Vec<Diagnostic>> {
    let mut paths = BTreeMap::new();
    for module in &request.modules {
        paths.insert(module.name.clone(), module.output.clone());
    }
    for facts in facts.values() {
        for file in &facts.files {
            if paths
                .insert(file.module.clone(), file.output.clone())
                .is_some_and(|old| old != file.output)
            {
                return Err(failure("conflicting physical JavaScript output paths"));
            }
        }
    }
    Ok(paths)
}
