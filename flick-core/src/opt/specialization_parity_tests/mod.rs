//! Specialization telemetry, IR-shape, and debug/release parity tests across
//! JS and Go (#809, #869).

mod eval_and_inline_hints;
mod formula_and_callbacks;
mod inline_baseline;
mod inline_cache;
mod inline_hints;
mod semantics_and_boundaries;
mod std_inline_parity;

use std::collections::BTreeMap;
use std::io;
use std::iter;
use std::path::{Path, PathBuf};

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};
use flick_backend_support::opt::{
    InlineCost, IrShapeCounts, NoInlineCost, OptimizeTelemetryReport, count_expr_ir_shape,
};
use flick_ir::{ItemKind, Module};

use crate::build::go::bindings;
use crate::build::{self, Artifact, Settings, builtin_modules};
use crate::codegen::go::GoInlineCost;
use crate::codegen::go::fixture_tests::run_emitted_go_with_args as run_emitted_go;
use crate::codegen::{Known, Labels};
use crate::diagnostics::Severity;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::opt;
use crate::project::config::Config;
use crate::project::{self, Host, Project};
use crate::source::{FileId, SourceMap};
use crate::types::{self, ShortFunctions, Thresholds};

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

/// The project of the files under `src`. Its functions may be longer than
/// they need: the tests are about how the optimizer takes them.
pub(super) fn project_of(sources: &mut SourceMap) -> Project {
    Project {
        root: PathBuf::new(),
        config_file: sources.add("flick.toml", ""),
        workspace: None,
        config: Config {
            thresholds: Thresholds {
                short_functions: ShortFunctions::Off,
                ..Thresholds::default()
            },
            ..Config::default()
        },
    }
}

pub(super) fn build_project(
    entry_module: &str,
    entry_path: &str,
    files: &[(&str, &str)],
    release: bool,
) -> (Vec<Artifact>, Vec<Artifact>) {
    let mut map = BTreeMap::new();
    for (path, content) in files {
        map.insert(PathBuf::from(path), content.as_bytes().to_vec());
    }
    let host = MemHost { files: map };
    let mut sources = SourceMap::default();
    let project = project_of(&mut sources);
    let root = PathBuf::from(entry_path);
    let (diags, compilation) = project::compile(&host, &mut sources, Some(&project), &[root]);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");

    let entries = [("main".to_owned(), entry_module.to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("src"));
    let settings = Settings {
        package: None,
        entries: &entries,
        typescript: false,
        release,
        extras: build::Extras {
            dts: false,
            promise_facade: false,
            rt: false,
            schema_aot: false,
            labels: Labels::None,
        },
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir: Path::new("dist"),
        root: None,
        backend: build::Backend::Rt,
        effect_bridge: EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };

    let (js_out, js_diags) = build::emit(&compilation, &sources, &settings);
    assert!(js_diags.is_empty(), "js diagnostics: {js_diags:#?}");
    let (go_out, go_diags) =
        build::go::emit(&compilation, &sources, &settings, &[], false, &|_| None);
    assert!(go_diags.is_empty(), "go diagnostics: {go_diags:#?}");
    (js_out, go_out)
}

pub(super) fn find_artifact<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let names: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {names:?}");
        })
}

fn builtin_generic(owner: &str, name: &str) -> Option<opt::Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    let iface = types::builtins().iter().find(|i| i.module == owner)?;
    opt::names_only(ir, name, &|n| iface.exports_value(n))
}

fn builtin_definition(owner: &str, name: &str) -> Option<opt::Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    opt::names_only(ir, name, &|_| true)
}

fn builtin_arity(owner: &str, name: &str) -> Option<usize> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    (ir.items.iter().filter_map(opt::arity)).find_map(|(n, a)| (n == name).then_some(a))
}

pub(super) fn optimize_with_telemetry_for(
    mod_name: &str,
    src: &str,
    use_go_cost: bool,
    eval_config: &EvalConfig,
) -> (Module, OptimizeTelemetryReport) {
    let (raw_ir, iface) = check_text(mod_name, src).expect("module checks and lowers");
    let mut ir = raw_ir.clone();
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let table = lang_items();
    let lang = Known::of(&table);
    let is_builtin = |owner: &str| owner != mod_name;
    let all_modules: Vec<Module> = iter::once(raw_ir.clone())
        .chain(builtins.iter().copied().cloned())
        .collect();
    let go_bindings = bindings();
    let go_cost = GoInlineCost::new(&lang, &[&raw_ir], &builtins, go_bindings);
    let (primitives, cost_ref): (ReviewedPrimitives, &dyn InlineCost) = if use_go_cost {
        (
            ReviewedPrimitives::build(&all_modules, &is_builtin, &lang, &|m, f, p| {
                go_bindings.allows_primitive(m, f, p)
            }),
            &go_cost,
        )
    } else {
        (
            ReviewedPrimitives::for_js(
                &all_modules,
                &is_builtin,
                &lang,
                true,
                EffectBridge::Absent,
                &|_, _| None,
            ),
            &NoInlineCost,
        )
    };
    let exported = |name: &str| iface.exports_value(name);
    let report = opt::optimize_with_telemetry(
        &mut ir,
        &[],
        &exported,
        &builtin_generic,
        &builtin_definition,
        &builtin_arity,
        eval_config,
        &primitives,
        cost_ref,
    );
    (ir, report)
}

pub(super) fn item_shape(module: &Module, item_name: &str) -> IrShapeCounts {
    let body = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if name == item_name => Some(body),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing item `{item_name}` in module `{}`", module.name));
    count_expr_ir_shape(body)
}
