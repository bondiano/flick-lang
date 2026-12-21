//! Tests for post-check `TargetFacts` projection (`Plugin::project_facts`):
//! - Collecting projections from blocks + watched calls onto `Compiled.projections`
//! - Preserving projections across `ModuleCache` and `ModuleStore` warm reuse
//! - Rejecting invalid schema names, reserved schemas, undeclared schemas,
//!   invalid `SemVer` versions, duplicate schemas, cross-plugin collisions, and panics

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use flick_plugin::{
    Arena, Block, Builder, Compiler, Diagnostic as PluginDiagnostic, Expr, HeadSpec, ModuleFacts,
    Plugin, PluginMetadata, ProjectionFact,
};

use super::super::{ModuleCache, ModuleStore, SavedModule, compile_with};
use crate::diagnostics::{Severity, codes};
use crate::plugin::{Expander, Native};
use crate::project::{self, Host};
use crate::source::SourceMap;

const APP_TOML: &str = "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[dependencies]\nproj = { path = \"../proj\" }\n";
const LIB_TOML: &str = "schema-version = 1\n[package]\nname = \"proj\"\nversion = \"0.1.0\"\nplugin = \"proj.wasm\"\n[project]\nkind = \"lib\"\n";
const PROJ_MOD: &str = "module Proj exposing (mark)\n\nmark : Int -> Int\nlet mark n = n\n";

type EmitFn = Box<dyn Fn(&ModuleFacts) -> Vec<ProjectionFact> + Send + Sync>;
type SavedModulesMap = Arc<Mutex<HashMap<String, Vec<u8>>>>;
type SavedInputsMap = Arc<Mutex<HashMap<String, Vec<(String, String)>>>>;

struct ProjPlugin {
    declared: Vec<String>,
    emit: EmitFn,
    calls: AtomicUsize,
}

struct RefPlugin(Arc<ProjPlugin>);

impl Plugin for RefPlugin {
    fn metadata(&self) -> PluginMetadata {
        self.0.metadata()
    }
    fn collect(&self, blocks: &[Block], compiler: &mut dyn Compiler) -> Vec<u8> {
        self.0.collect(blocks, compiler)
    }
    fn expand(
        &self,
        block: &Block,
        state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<PluginDiagnostic>> {
        self.0.expand(block, state, compiler)
    }
    fn project_facts(&self, facts: &ModuleFacts) -> Vec<ProjectionFact> {
        self.0.project_facts(facts)
    }
}

fn memory_store(saved_modules: &SavedModulesMap, saved_inputs: &SavedInputsMap) -> ModuleStore {
    let mods_load = Arc::clone(saved_modules);
    let mods_save = Arc::clone(saved_modules);
    let in_load = Arc::clone(saved_inputs);
    let in_save = Arc::clone(saved_inputs);
    ModuleStore {
        salt: "test-salt".into(),
        load: Box::new(move |k| {
            let bytes = mods_load.lock().expect("lock").get(k).cloned()?;
            ciborium::from_reader(&bytes[..]).ok()
        }),
        save: Box::new(move |k, m: &SavedModule| {
            let mut buf = Vec::new();
            ciborium::into_writer(m, &mut buf).expect("serialize");
            mods_save.lock().expect("lock").insert(k.to_owned(), buf);
        }),
        inputs: Box::new(move |k| in_load.lock().expect("lock").get(k).cloned()),
        keep_inputs: Box::new(move |k, v| {
            in_save
                .lock()
                .expect("lock")
                .insert(k.to_owned(), v.to_vec());
        }),
    }
}

impl Plugin for ProjPlugin {
    fn metadata(&self) -> PluginMetadata {
        PluginMetadata {
            heads: vec![HeadSpec {
                head: "tag".into(),
                module: "Proj".into(),
                ..HeadSpec::default()
            }],
            watch: vec!["Proj.mark".into()],
            projections: self.declared.clone(),
            ..PluginMetadata::default()
        }
    }

    fn collect(&self, blocks: &[Block], _: &mut dyn Compiler) -> Vec<u8> {
        format!("n={}", blocks.len()).into_bytes()
    }

    fn expand(
        &self,
        block: &Block,
        _: &[u8],
        _: &mut dyn Compiler,
    ) -> Result<Arena, Vec<PluginDiagnostic>> {
        let mut b = Builder::new(block.whole());
        let hole_ty = b.ty(flick_plugin::Ty::Wildcard);
        let n = b.expr(Expr::Number(7.0));
        let root = b.expr(Expr::Annot {
            expr: n,
            ty: hole_ty,
        });
        Ok(b.finish(root))
    }

    fn project_facts(&self, facts: &ModuleFacts) -> Vec<ProjectionFact> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        (self.emit)(facts)
    }
}

struct ProjHost {
    files: BTreeMap<PathBuf, String>,
    plugins: BTreeMap<String, Arc<dyn Expander>>,
}

impl ProjHost {
    fn new(main: &str, plugin: Arc<dyn Expander>) -> Self {
        Self {
            files: BTreeMap::from([
                (PathBuf::from("/p/flick.toml"), APP_TOML.to_owned()),
                (PathBuf::from("/p/src/App/Main.fl"), main.to_owned()),
                (PathBuf::from("/proj/flick.toml"), LIB_TOML.to_owned()),
                (PathBuf::from("/proj/src/Proj.fl"), PROJ_MOD.to_owned()),
            ]),
            plugins: BTreeMap::from([("proj".into(), plugin)]),
        }
    }
}

impl Host for ProjHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .map(|s| s.as_bytes().to_vec())
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn plugin(&self, package: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        self.plugins
            .get(package)
            .cloned()
            .ok_or_else(|| format!("no plugin `{package}`"))
    }
}

#[test]
fn project_facts_collects_blocks_and_watched_calls_and_survives_caching() {
    let main = concat!(
        "module App.Main exposing (main, a, b, c)\n\n",
        "import Proj exposing (mark, plugin tag)\n\n",
        "a : Int\nlet a = tag {}\n\n",
        "b : Int\nlet b = tag {}\n\n",
        "c : Int\nlet c = mark 1\n\n",
        "main : Unit -> Unit\nlet main () = ()\n",
    );
    let plugin = Arc::new(ProjPlugin {
        declared: vec!["proj.summary".into()],
        emit: Box::new(|facts| {
            let state = String::from_utf8_lossy(&facts.state);
            let fact_types: Vec<&str> = facts
                .blocks
                .iter()
                .flat_map(|b| b.facts.iter().map(|f| f.ty.shown.as_str()))
                .collect();
            let payload = format!(
                "{};blocks={};types={};state={state};calls={}",
                facts.module,
                facts.blocks.len(),
                fact_types.join(","),
                facts.calls.len()
            );
            vec![ProjectionFact {
                schema: "proj.summary".into(),
                version: "0.1.0".into(),
                payload: payload.into_bytes(),
            }]
        }),
        calls: AtomicUsize::new(0),
    });

    let expander: Arc<dyn Expander> =
        Arc::new(Native::new("proj-v1", RefPlugin(Arc::clone(&plugin))));
    let host = ProjHost::new(main, expander);
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, Path::new("/p"), None)
        .expect("discover")
        .expect("project");
    let roots = [PathBuf::from("/p/src/App/Main.fl")];

    // 1. Cold compile with in-memory ModuleCache
    let mut cache = ModuleCache::default();
    let (diags, cold, _) = compile_with(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        None,
        None,
        Some(&mut cache),
    );
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "{diags:?}"
    );
    assert_eq!(plugin.calls.load(Ordering::Relaxed), 1);
    let main_mod = cold
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("App.Main");
    assert_eq!(main_mod.projections.len(), 1);
    assert_eq!(main_mod.projections[0].schema, "proj.summary");
    assert_eq!(main_mod.projections[0].version, "0.1.0");
    let text = String::from_utf8(main_mod.projections[0].payload.clone()).expect("utf8");
    assert!(
        text.starts_with("App.Main;blocks=2;types=Int,Int;state=n=2;calls="),
        "{text}"
    );
    assert!(!text.ends_with("calls=0"), "watched calls present: {text}");

    // 2. Warm reuse from in-memory ModuleCache keeps projections without re-running plugin
    let (diags2, warm, _) = compile_with(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        None,
        None,
        Some(&mut cache),
    );
    assert!(diags2.is_empty(), "{diags2:?}");
    assert_eq!(plugin.calls.load(Ordering::Relaxed), 1);
    let warm_main = warm
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("warm App.Main");
    assert_eq!(warm_main.projections, main_mod.projections);

    // 3. Persistent ModuleStore saves and restores projections across fresh runs
    assert_module_store_persists_projections(&host, &mut sources, &project, &roots, &plugin);
}

fn assert_module_store_persists_projections(
    host: &ProjHost,
    sources: &mut SourceMap,
    project: &project::Project,
    roots: &[PathBuf],
    plugin: &ProjPlugin,
) {
    let saved_modules: SavedModulesMap = Arc::default();
    let saved_inputs: SavedInputsMap = Arc::default();
    let mut disk_cache1 = ModuleCache::stored(memory_store(&saved_modules, &saved_inputs));
    let (diags3, stored1, _) = compile_with(
        host,
        sources,
        Some(project),
        roots,
        None,
        None,
        Some(&mut disk_cache1),
    );
    assert!(diags3.is_empty(), "{diags3:?}");
    assert_eq!(plugin.calls.load(Ordering::Relaxed), 2);
    let mut disk_cache2 = ModuleCache::stored(memory_store(&saved_modules, &saved_inputs));
    let (diags4, stored2, _) = compile_with(
        host,
        sources,
        Some(project),
        roots,
        None,
        None,
        Some(&mut disk_cache2),
    );
    assert!(diags4.is_empty(), "{diags4:?}");
    assert_eq!(plugin.calls.load(Ordering::Relaxed), 2);
    let stored1_main = stored1
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("stored1");
    let stored2_main = stored2
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("stored2");
    assert_eq!(stored2_main.projections, stored1_main.projections);
}

#[test]
fn project_facts_runs_for_watch_only_modules_without_blocks() {
    let main = concat!(
        "module App.Main exposing (main, x)\n\n",
        "import Proj exposing (mark)\n\n",
        "x : Int\nlet x = mark 9\n\n",
        "main : Unit -> Unit\nlet main () = ()\n",
    );
    let plugin = Native::new(
        "proj-watch",
        ProjPlugin {
            declared: vec!["proj.calls".into()],
            emit: Box::new(|facts| {
                assert!(facts.blocks.is_empty());
                assert!(!facts.calls.is_empty());
                vec![ProjectionFact {
                    schema: "proj.calls".into(),
                    version: "1.0.0".into(),
                    payload: format!("calls={}", facts.calls.len()).into_bytes(),
                }]
            }),
            calls: AtomicUsize::new(0),
        },
    );
    let host = ProjHost::new(main, Arc::new(plugin));
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, Path::new("/p"), None)
        .expect("discover")
        .expect("project");
    let (diags, compilation) = super::compile(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    );
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "{diags:?}"
    );
    let main_mod = compilation
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("App.Main");
    assert_eq!(main_mod.projections.len(), 1);
    assert_eq!(main_mod.projections[0].schema, "proj.calls");
    assert_eq!(main_mod.projections[0].version, "1.0.0");
}

fn fact(schema: &str, version: &str, payload: Vec<u8>) -> ProjectionFact {
    ProjectionFact {
        schema: schema.into(),
        version: version.into(),
        payload,
    }
}

#[test]
fn project_facts_rejects_malformed_undeclared_duplicate_and_panicking_outputs() {
    let main = concat!(
        "module App.Main exposing (main, a)\n\n",
        "import Proj exposing (plugin tag)\n\n",
        "a : Int\nlet a = tag {}\n\n",
        "main : Unit -> Unit\nlet main () = ()\n",
    );
    let run = |emit: EmitFn| {
        let plugin = Native::new(
            "proj-bad",
            ProjPlugin {
                declared: vec!["proj.ok".into()],
                emit,
                calls: AtomicUsize::new(0),
            },
        );
        let host = ProjHost::new(main, Arc::new(plugin));
        let mut sources = SourceMap::default();
        let project = project::discover(&host, &mut sources, Path::new("/p"), None)
            .expect("discover")
            .expect("project");
        super::compile(
            &host,
            &mut sources,
            Some(&project),
            &[PathBuf::from("/p/src/App/Main.fl")],
        )
    };
    let cases: [(&str, EmitFn, &str); 6] = [
        (
            "invalid schema",
            Box::new(|_| vec![fact("bad", "0.1.0", vec![])]),
            "invalid schema",
        ),
        (
            "reserved schema",
            Box::new(|_| vec![fact("flick.javascript", "0.2.0", vec![])]),
            "reserved compiler schema",
        ),
        (
            "undeclared schema",
            Box::new(|_| vec![fact("proj.other", "0.1.0", vec![])]),
            "undeclared schema",
        ),
        (
            "invalid version",
            Box::new(|_| vec![fact("proj.ok", "v1", vec![])]),
            "invalid version",
        ),
        (
            "duplicate schema",
            Box::new(|_| {
                vec![
                    fact("proj.ok", "0.1.0", vec![1]),
                    fact("proj.ok", "0.1.0", vec![2]),
                ]
            }),
            "duplicate projection schema",
        ),
        (
            "panic",
            Box::new(|_| panic!("boom in project_facts")),
            "panicked: boom in project_facts",
        ),
    ];
    for (label, emit, expected_msg) in cases {
        let (diags, compilation) = run(emit);
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::P036 && d.message.contains(expected_msg)),
            "{label}: expected P036 with `{expected_msg}`, got {diags:?}"
        );
        assert!(
            compilation.modules.is_empty(),
            "{label}: failed projection must stop lowering"
        );
    }
}
