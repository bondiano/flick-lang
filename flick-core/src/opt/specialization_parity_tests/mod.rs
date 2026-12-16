//! Specialization telemetry, IR-shape, and debug/release parity tests across
//! JS and Go (#809, #869).

mod formula_and_callbacks;
mod semantics_and_boundaries;

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::iter;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};
use flick_backend_support::opt::{
    InlineCost, IrShapeCounts, NoInlineCost, OptimizeTelemetryReport, count_expr_ir_shape,
};
use flick_ir::{ItemKind, Module};

use crate::build::go::bindings;
use crate::build::{self, Artifact, Settings, builtin_modules};
use crate::codegen::go::GoInlineCost;
use crate::codegen::{Known, Labels};
use crate::diagnostics::Severity;
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::opt;
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};
use crate::types;

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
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
    let root = PathBuf::from(entry_path);
    let (diags, compilation) = project::compile(&host, &mut sources, None, &[root]);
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

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn run_emitted_go(artifacts: &[Artifact], args: &[&str]) -> String {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-opt-parity-{}-{id}", process::id()));
    let _guard = TempDir(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let mut cmd = Command::new("go");
    cmd.args(["run", "."]);
    if !args.is_empty() {
        cmd.args(args);
    }
    let out = cmd
        .current_dir(dir.join("go/main"))
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .output()
        .expect("run emitted go");
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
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
