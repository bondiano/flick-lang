//! One request for each module of a program, with nothing of the others: a
//! change elsewhere leaves it, and its key, as they were.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::str;
use std::sync::OnceLock;

use serde::Serialize;
use serde::de::DeserializeOwned;

use flick_ir::{FileId, FileMap, ModuleView, ProgramView};

use crate::storage::unit_capabilities;
use crate::{
    BuildRequest, DeclaredInputs, ForeignBinding, HostExport, InlineForeign, Input, InputKind,
    JAVASCRIPT_SOURCE_PATHS, JavascriptProjection, JavascriptSourcePaths, Mode, Projection, Source,
    Span, cache_key, sha256,
};

/// The request of one module.
pub(super) struct Unit {
    pub name: String,
    /// The place of the module in the program.
    pub module: usize,
    /// Without its program, which [`Self::call`] adds.
    pub request: BuildRequest,
    pub key: String,
    called: OnceLock<BuildRequest>,
    files: FileMap,
    contents: BTreeMap<String, Content>,
}

/// Where the bytes of a unit's input are.
enum Content {
    /// In the program's input of this id.
    Shared(String),
    Own(Vec<u8>),
}

impl Unit {
    /// The request with its program, a part of `whole`, for the calls. A unit
    /// whose answers are kept never needs it.
    pub fn call(&self, whole: &ProgramView<'_>) -> &BuildRequest {
        self.called.get_or_init(|| BuildRequest {
            program: self.program(whole).to_cbor(),
            ..self.request.clone()
        })
    }

    /// The program of the unit's request, a part of `whole`.
    pub fn program<'a>(&self, whole: &ProgramView<'a>) -> ProgramView<'a> {
        let view = &whole.modules[self.module];
        ProgramView {
            ir_version: whole.ir_version.clone(),
            compiler: whole.compiler.clone(),
            files: self
                .request
                .sources
                .iter()
                .map(|s| s.name.clone())
                .collect(),
            modules: vec![ModuleView {
                files: self.files.clone(),
                ..view.clone()
            }],
            lang: whole.lang.clone(),
        }
    }

    /// The texts of the unit's files.
    pub fn texts<'a>(&self, inputs: &'a DeclaredInputs) -> Result<Vec<&'a str>, String> {
        let text = |source: &Source| str::from_utf8(inputs.slice(&source.input)?).ok();
        let texts: Option<_> = self.request.sources.iter().map(text).collect();
        texts.ok_or_else(|| "a unit's source is unavailable or not UTF-8".into())
    }
}

/// What a request says of one module.
#[derive(Default)]
struct Said<'a> {
    foreign: Vec<&'a ForeignBinding>,
    inline: Vec<&'a InlineForeign>,
    projections: Vec<&'a Projection>,
    exports: Vec<&'a HostExport>,
}

pub(super) struct Split<'a> {
    request: &'a BuildRequest,
    program: &'a ProgramView<'a>,
    contents: &'a DeclaredInputs,
    manifest: HashMap<&'a str, &'a Input>,
    modules: HashMap<&'a str, usize>,
    said: HashMap<&'a str, Said<'a>>,
    source_paths: JavascriptSourcePaths,
    /// A digest of what the programs of all units share.
    shared_program: String,
    /// The inputs no module names: they belong to the whole program, and
    /// every call has them.
    shared: Vec<&'a Input>,
}

impl<'a> Split<'a> {
    pub fn new(
        request: &'a BuildRequest,
        program: &'a ProgramView<'a>,
        contents: &'a DeclaredInputs,
    ) -> Result<Self, String> {
        let mut said: HashMap<&str, Said<'_>> = HashMap::new();
        for foreign in &request.foreign {
            said.entry(&foreign.module)
                .or_default()
                .foreign
                .push(foreign);
        }
        for inline in &request.inline_foreign {
            said.entry(&inline.module).or_default().inline.push(inline);
        }
        for projection in &request.projections {
            (said.entry(&projection.module).or_default().projections).push(projection);
        }
        for export in &request.exports {
            said.entry(&export.symbol.module)
                .or_default()
                .exports
                .push(export);
        }
        let source_paths = match contents.slice(JAVASCRIPT_SOURCE_PATHS) {
            Some(bytes) => decode(bytes)?,
            None => JavascriptSourcePaths { tables: vec![] },
        };
        let named: HashSet<&str> = (request.sources.iter().map(|s| &s.input))
            .chain(request.modules.iter().filter_map(|m| m.interface.as_ref()))
            .chain(request.foreign.iter().flat_map(|f| &f.inputs))
            .chain(request.projections.iter().map(|p| &p.input))
            .map(String::as_str)
            .chain([JAVASCRIPT_SOURCE_PATHS])
            .collect();
        Ok(Self {
            request,
            program,
            contents,
            shared: (request.inputs.iter())
                .filter(|input| !named.contains(input.id.as_str()))
                .collect(),
            manifest: request.inputs.iter().map(|i| (i.id.as_str(), i)).collect(),
            modules: (program.modules.iter().enumerate())
                .map(|(at, view)| (view.module.name(), at))
                .collect(),
            said,
            source_paths,
            shared_program: sha256(&without_code(program).to_cbor()),
        })
    }

    pub fn len(&self) -> usize {
        self.request.modules.len()
    }

    /// The unit of the module at `at` of the request, or `None` when the
    /// program has no code of it.
    pub fn unit(&self, at: usize) -> Result<Option<Unit>, String> {
        let meta = &self.request.modules[at];
        let Some(&module) = self.modules.get(meta.name.as_str()) else {
            return Ok(None);
        };
        let view = &self.program.modules[module];
        let (files, sources) = self.files(view)?;
        let mut target = self.request.target.clone();
        target.mode = Mode::PerModule;
        target.required_capabilities = unit_capabilities(view.module);
        let mut unit = Unit {
            name: meta.name.clone(),
            module,
            request: BuildRequest {
                target,
                backend: self.request.backend.clone(),
                program: vec![],
                module_root: Some(meta.name.clone()),
                modules: vec![meta.clone()],
                sources: vec![],
                entries: vec![],
                test_roots: vec![],
                foreign: vec![],
                inline_foreign: vec![],
                projections: vec![],
                package_targets: vec![],
                root_handlers: vec![],
                inputs: vec![],
                toolchains: vec![],
                runtime_dependencies: vec![],
                declared_dependencies: None,
                exports: vec![],
                headers: None,
            },
            key: String::new(),
            called: OnceLock::new(),
            files,
            contents: BTreeMap::new(),
        };
        for (local, &file) in sources.iter().enumerate() {
            let source = &self.request.sources[file as usize];
            let input = format!("source/{local}");
            self.share(&mut unit, &source.input, input.clone())?;
            unit.request.sources.push(Source {
                name: source.name.clone(),
                input,
                line_starts: source.line_starts.clone(),
            });
        }
        if let Some(interface) = &meta.interface {
            self.share(&mut unit, interface, interface.clone())?;
        }
        for input in &self.shared {
            self.share(&mut unit, &input.id, input.id.clone())?;
        }
        if let Some(said) = self.said.get(meta.name.as_str()) {
            self.add(&mut unit, said, &sources)?;
        }
        unit.key = self.key(&unit);
        Ok(Some(unit))
    }

    /// The key of all the calls for `unit` are given. A digest of the code
    /// that came with it stands for the program, which is not made then: its
    /// spans are all in the one source the request names.
    fn key(&self, unit: &Unit) -> String {
        let view = &self.program.modules[unit.module];
        let own = !matches!(unit.files, FileMap::Map(_));
        let Some(code) = view.module.digest().filter(|_| own) else {
            return cache_key(unit.call(self.program));
        };
        let mut key = format!(
            "{}\n{}\n{}\n",
            cache_key(&unit.request),
            self.shared_program,
            view.builtin
        )
        .into_bytes();
        key.extend(code);
        sha256(&key)
    }

    /// The files the spans of a module name, numbered anew: the map of its
    /// spans and the program's number of each file.
    fn files(&self, view: &ModuleView<'_>) -> Result<(FileMap, Vec<u32>), String> {
        if let FileMap::Constant(file) = &view.files {
            return Ok((FileMap::Constant(FileId::new(0)), vec![file.index()]));
        }
        if view.module.facts().is_some_and(|facts| !facts.spans) {
            return Ok((FileMap::Identity, vec![]));
        }
        let mut named = BTreeSet::new();
        view.module.read().each_span(&mut |span| {
            named.insert(span.file);
        });
        let mut files: Vec<_> = named.iter().map(|&f| view.files.map(f).index()).collect();
        // their numbers in the program depend on the other modules
        let name = |file: &u32| self.request.sources.get(*file as usize).map(|s| &s.name);
        if files.iter().any(|file| name(file).is_none()) {
            return Err("backend IR span is outside its source or splits UTF-8".into());
        }
        files.sort_by(|a, b| name(a).cmp(&name(b)).then(a.cmp(b)));
        files.dedup();
        let local = named.into_iter().map(|file| {
            let at = files
                .iter()
                .position(|&f| f == view.files.map(file).index());
            (file, FileId::new(narrow(at.unwrap_or_default())))
        });
        Ok((FileMap::Map(local.collect()), files))
    }

    fn add(&self, unit: &mut Unit, said: &Said<'_>, sources: &[u32]) -> Result<(), String> {
        let local = |span: Span| {
            let file = sources.iter().position(|&file| file == span.file);
            let file = file.ok_or("a span is outside the files of its module")?;
            Ok::<_, String>(Span {
                file: narrow(file),
                ..span
            })
        };
        for foreign in &said.foreign {
            for input in &foreign.inputs {
                self.share(unit, input, input.clone())?;
            }
            unit.request.foreign.push((*foreign).clone());
        }
        for inline in &said.inline {
            unit.request.inline_foreign.push(InlineForeign {
                span: local(inline.span)?,
                ..(*inline).clone()
            });
        }
        for export in &said.exports {
            unit.request.exports.push(HostExport {
                span: local(export.span)?,
                ..(*export).clone()
            });
        }
        for projection in &said.projections {
            unit.request.projections.push((*projection).clone());
            if projection.schema.name == "flick.javascript" {
                let (facts, paths) = self.javascript(projection, sources)?;
                own(unit, projection.input.clone(), encode(&facts));
                own(unit, JAVASCRIPT_SOURCE_PATHS.into(), encode(&paths));
            } else {
                self.share(unit, &projection.input, projection.input.clone())?;
            }
        }
        Ok(())
    }

    /// The JavaScript facts of a module with the source paths of its files
    /// alone.
    fn javascript(
        &self,
        projection: &Projection,
        sources: &[u32],
    ) -> Result<(JavascriptProjection, JavascriptSourcePaths), String> {
        let bytes = (self.contents.slice(&projection.input)).ok_or("missing JavaScript facts")?;
        let mut facts: JavascriptProjection = decode(bytes)?;
        let mut used = Vec::new();
        for file in &mut facts.files {
            let at = used.iter().position(|&table| table == file.source_paths);
            file.source_paths = narrow(at.unwrap_or_else(|| {
                used.push(file.source_paths);
                used.len() - 1
            }));
        }
        let table = |&table: &u32| {
            let paths = self.source_paths.tables.get(table as usize)?;
            (sources.iter())
                .map(|&file| paths.get(file as usize).cloned())
                .collect()
        };
        let tables: Option<_> = used.iter().map(table).collect();
        let tables = tables.ok_or("inconsistent JavaScript source paths")?;
        Ok((facts, JavascriptSourcePaths { tables }))
    }

    /// Gives `unit` the program's input `shared` as `id`.
    fn share(&self, unit: &mut Unit, shared: &str, id: String) -> Result<(), String> {
        let input = (self.manifest.get(shared)).ok_or("a unit names an undeclared input")?;
        let content = Content::Shared(shared.to_owned());
        if unit.contents.insert(id.clone(), content).is_none() {
            unit.request.inputs.push(Input {
                id,
                ..(*input).clone()
            });
        }
        Ok(())
    }

    /// The inputs of `unit`, for its calls.
    pub fn inputs(&self, unit: &Unit) -> Result<DeclaredInputs, String> {
        DeclaredInputs::new(&unit.request.inputs, |id| match unit.contents.get(id)? {
            Content::Shared(id) => self.contents.slice(id).map(<[u8]>::to_vec),
            Content::Own(bytes) => Some(bytes.clone()),
        })
    }

    /// The inputs of a call for the whole program, of [`Self::plan`]'s request.
    pub fn shared_inputs(&self, request: &BuildRequest) -> Result<DeclaredInputs, String> {
        DeclaredInputs::new(&request.inputs, |id| {
            self.contents.slice(id).map(<[u8]>::to_vec)
        })
    }

    /// The request of the plan: the program's without any code, or anything
    /// that names a place in it.
    pub fn plan(&self) -> BuildRequest {
        let nowhere = Span {
            file: 0,
            start: 0,
            end: 0,
        };
        let mut modules = self.request.modules.clone();
        for module in &mut modules {
            module.interface = None;
        }
        let mut exports = self.request.exports.clone();
        for export in &mut exports {
            export.span = nowhere;
        }
        BuildRequest {
            target: self.request.target.clone(),
            backend: self.request.backend.clone(),
            program: without_code(self.program).to_cbor(),
            module_root: self.request.module_root.clone(),
            modules,
            sources: vec![],
            entries: self.request.entries.clone(),
            test_roots: self.request.test_roots.clone(),
            foreign: vec![],
            inline_foreign: vec![],
            projections: vec![],
            package_targets: self.request.package_targets.clone(),
            root_handlers: self.request.root_handlers.clone(),
            inputs: self.shared.iter().copied().cloned().collect(),
            toolchains: self.request.toolchains.clone(),
            runtime_dependencies: self.request.runtime_dependencies.clone(),
            declared_dependencies: self.request.declared_dependencies.clone(),
            exports,
            headers: self.request.headers.clone(),
        }
    }
}

fn without_code<'a>(program: &ProgramView<'a>) -> ProgramView<'a> {
    ProgramView {
        ir_version: program.ir_version.clone(),
        compiler: program.compiler.clone(),
        files: vec![],
        modules: vec![],
        lang: program.lang.clone(),
    }
}

/// Gives `unit` target facts of its own as `id`.
fn own(unit: &mut Unit, id: String, bytes: Vec<u8>) {
    unit.request.inputs.push(Input {
        id: id.clone(),
        kind: InputKind::TargetFacts,
        sha256: sha256(&bytes),
        size: bytes.len() as u64,
    });
    unit.contents.insert(id, Content::Own(bytes));
}

fn narrow(n: usize) -> u32 {
    u32::try_from(n).expect("the files of a module fit u32")
}

fn encode(value: &impl Serialize) -> Vec<u8> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes).expect("plain facts encode");
    bytes
}

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    ciborium::from_reader(bytes).map_err(|e| format!("JavaScript facts: {e}"))
}
