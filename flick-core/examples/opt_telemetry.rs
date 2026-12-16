//! Prints deterministic release-optimizer telemetry, IR shape counts, evaluator
//! wall time, and per-body invocation counts for a `.fl` source file as JSON (#809, #869).
//!
//! Usage:
//! ```text
//! FLICK_STD_PATH=packages/std cargo run --release -p flick-core --example opt_telemetry -- <file.fl> [js|go]
//! ```

use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;
use std::slice;

use flick_backend_support::EffectBridge;
use flick_backend_support::opt::eval::{EvalConfig, ReviewedPrimitives};
use flick_backend_support::opt::{InlineCost, NoInlineCost};
use flick_core::build::builtin_modules;
use flick_core::build::go::bindings;
use flick_core::codegen::Known;
use flick_core::codegen::go::GoInlineCost;
use flick_core::diagnostics::Severity;
use flick_core::ir::{ItemKind, Module, lang_items};
use flick_core::opt;
use flick_core::project::{self, Compilation, Compiled, Host};
use flick_core::source::SourceMap;
use flick_core::types;
use serde_json::{Map, Value, json};

struct DiskHost;

impl Host for DiskHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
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

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: opt_telemetry <file.fl> [js|go]");
        process::exit(2);
    }
    let file = PathBuf::from(&args[0]);
    let target = args.get(1).map_or("go", String::as_str);
    let use_go = match target {
        "go" => true,
        "js" => false,
        other => {
            eprintln!("unknown target `{other}` (expected `js` or `go`)");
            process::exit(2);
        }
    };

    let mut sources = SourceMap::default();
    let (diags, compilation) =
        project::compile(&DiskHost, &mut sources, None, slice::from_ref(&file));
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    if !errors.is_empty() {
        eprintln!("compile errors for {}:\n{errors:#?}", file.display());
        process::exit(1);
    }

    let modules_json = collect_modules(&compilation, use_go);
    let out = json!({
        "file": file.display().to_string(),
        "target": target,
        "modules": modules_json,
    });
    println!("{}", serde_json::to_string_pretty(&out).expect("json"));
}

fn collect_modules(compilation: &Compilation, use_go: bool) -> Map<String, Value> {
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let table = lang_items();
    let own_names: Vec<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let lang = Known::of_program(&table, &own_names);
    let own_raw: Vec<&Module> = compilation.modules.iter().map(|m| m.ir.as_ref()).collect();
    let all_modules: Vec<Module> = own_raw
        .iter()
        .copied()
        .chain(builtins.iter().copied())
        .cloned()
        .collect();
    let is_builtin = |owner: &str| !own_names.contains(&owner);
    let go_bindings = bindings();
    let go_cost = GoInlineCost::new(&lang, &own_raw, &builtins, go_bindings);
    let (primitives, cost_ref): (ReviewedPrimitives, &dyn InlineCost) = if use_go {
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

    let mut modules_json = Map::new();
    for compiled in &compilation.modules {
        let entry = collect_one_module(compilation, compiled, &own_names, &primitives, cost_ref);
        modules_json.insert(compiled.name.clone(), entry);
    }
    modules_json
}

fn collect_one_module(
    compilation: &Compilation,
    compiled: &Compiled,
    own_names: &[&str],
    primitives: &ReviewedPrimitives,
    cost_ref: &dyn InlineCost,
) -> Value {
    let mut ir = (*compiled.ir).clone();
    let exported = |name: &str| {
        compiled.interface.exports_value(name)
            || compiled.ir.exports.host.iter().any(|h| h.name == name)
            || compiled
                .ir
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let generics = |m: &str, n: &str| {
        if let Some(other) = compilation.modules.iter().find(|c| c.name == m) {
            opt::names_only(&other.ir, n, &|k| other.interface.exports_value(k))
        } else {
            builtin_generic(m, n)
        }
    };
    let definitions = |m: &str, n: &str| {
        if let Some(other) = compilation.modules.iter().find(|c| c.name == m) {
            opt::names_only(&other.ir, n, &|_| true)
        } else {
            builtin_definition(m, n)
        }
    };
    let arity = |m: &str, n: &str| {
        if let Some(other) = compilation.modules.iter().find(|c| c.name == m) {
            other
                .ir
                .items
                .iter()
                .filter_map(opt::arity)
                .find_map(|(k, a)| (k == n).then_some(a))
        } else {
            builtin_arity(m, n)
        }
    };
    let report = opt::optimize_with_telemetry(
        &mut ir,
        own_names,
        &exported,
        &generics,
        &definitions,
        &arity,
        &EvalConfig::default(),
        primitives,
        cost_ref,
    );
    let mut item_shapes = Map::new();
    for item in &ir.items {
        if let ItemKind::Value { name, body, .. } = &item.kind {
            item_shapes.insert(name.clone(), opt::count_expr_ir_shape(body).to_json());
        }
    }
    let mut entry = report.to_json();
    if let Some(obj) = entry.as_object_mut() {
        obj.insert("item_shapes".to_owned(), json!(item_shapes));
    }
    entry
}
