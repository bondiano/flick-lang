//! End-to-end test exercising all `flick:plugin@0.7.0` AST arena constructs
//! through `Builder` -> `render` -> `flick-core` parser, resolver, and typechecker.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_plugin::{
    Arena, Block, Builder, Compiler, Decl, Diagnostic, Expr, Fundep, HeadSpec, OpModifier,
    Operation, Pat, Plugin, PluginMetadata, Ty,
};

use super::field;
use crate::diagnostics::Severity;
use crate::plugin::{Expander, Native};
use crate::project::{self, Host};
use crate::source::SourceMap;

/// Miniature plugin exercising all 0.7.0 AST arena constructs end-to-end:
/// - `Decl::Service` (`CounterStore` with default and `tail` operations)
/// - `Decl::Error` (`StoreError` with field + `deriving Eq`)
/// - `Decl::Class` (`HasCount` with fundep + method signature)
/// - `Ty::Function` with `->{CounterStore; StoreError}` and open row `{CounterStore | r}`
/// - `Ty::Captured` (`(Unit -> Int)^c`)
/// - `Expr::Provide` with `Expr::Block` body
/// - `Expr::RecordSpread` (`{ ...s; count = next }`)
struct MiniStore;

impl Plugin for MiniStore {
    fn metadata(&self) -> PluginMetadata {
        PluginMetadata {
            heads: vec![HeadSpec {
                head: "ministore".into(),
                module: "MiniStore".into(),
                ..HeadSpec::default()
            }],
            ..PluginMetadata::default()
        }
    }

    fn collect(&self, _: &[Block], _: &mut dyn Compiler) -> Vec<u8> {
        Vec::new()
    }

    fn expand(
        &self,
        block: &Block,
        _: &[u8],
        _: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        let mut b = Builder::new(block.whole());
        let unit = b.ty(Ty::Name("Unit".into()));
        let int = b.ty(Ty::Name("Int".into()));
        let str_ty = b.ty(Ty::Name("String".into()));
        let state_ty = b.ty(Ty::Name("State".into()));
        let mut decls = build_store_types(&mut b, unit, int, str_ty, state_ty);
        decls.extend(build_store_functions(&mut b, unit, int, state_ty));
        decls.extend(build_keep_thunk(&mut b, unit, int));
        decls.extend(build_run_demo(&mut b, int));
        let root = b.group(decls);
        Ok(b.finish(root))
    }
}

fn build_store_types(b: &mut Builder, unit: u32, int: u32, str_ty: u32, state_ty: u32) -> Vec<u32> {
    let state_rec = b.ty(Ty::Record(vec![
        field("count", int),
        field("label", str_ty),
    ]));
    let state_alias = b.decl(Decl::Alias {
        name: "State".into(),
        params: vec![],
        ty: state_rec,
    });
    let get_ty = b.arrow(unit, state_ty);
    let set_ty = b.arrow(state_ty, unit);
    let service = b.service(
        "CounterStore",
        vec![],
        vec![
            Operation {
                modifier: None,
                name: "get".into(),
                ty: get_ty,
            },
            Operation {
                modifier: Some(OpModifier::Tail),
                name: "set".into(),
                ty: set_ty,
            },
        ],
    );
    let error_decl = b.error_decl("StoreError", vec![], vec![str_ty], vec!["Eq".into()]);
    let s_var = b.ty(Ty::Name("s".into()));
    let a_var = b.ty(Ty::Name("a".into()));
    let read_count_ty = b.arrow(s_var, a_var);
    let read_count_sig = b.decl(Decl::Signature {
        name: "read_count".into(),
        ty: read_count_ty,
    });
    let class_decl = b.class_decl(
        vec![],
        "HasCount",
        vec!["s".into(), "a".into()],
        vec![Fundep {
            from: vec!["s".into()],
            to: vec!["a".into()],
        }],
        vec![read_count_sig],
    );
    let hc = b.ty(Ty::Name("HasCount".into()));
    let hc_head = b.ty(Ty::Apply {
        function: hc,
        arguments: vec![state_ty, int],
    });
    let state_pat = b.pat(Pat::Var("s".into()));
    let state_expr = b.expr(Expr::Name("s".into()));
    let s_count = b.expr(Expr::Get {
        record: state_expr,
        label: "count".into(),
    });
    let read_count_let = b.decl(Decl::Let {
        name: "read_count".into(),
        params: vec![state_pat],
        ty: None,
        body: s_count,
        rec: false,
    });
    let instance_decl = b.decl(Decl::Instance {
        context: vec![],
        head: hc_head,
        members: vec![read_count_let],
    });
    vec![state_alias, service, error_decl, class_decl, instance_decl]
}

fn build_store_functions(b: &mut Builder, unit: u32, int: u32, state_ty: u32) -> Vec<u32> {
    let bump_inner = b.arrow(int, state_ty);
    let bump_ty = b.arrow(state_ty, bump_inner);
    let bump_sig = b.decl(Decl::Signature {
        name: "bump_state".into(),
        ty: bump_ty,
    });
    let state_pat = b.pat(Pat::Var("s".into()));
    let next_pat = b.pat(Pat::Var("next".into()));
    let state_expr = b.expr(Expr::Name("s".into()));
    let next_expr = b.expr(Expr::Name("next".into()));
    let spread = b.record_spread(state_expr, vec![field("count", next_expr)]);
    let bump_let = b.decl(Decl::Let {
        name: "bump_state".into(),
        params: vec![state_pat, next_pat],
        ty: None,
        body: spread,
        rec: false,
    });

    let svc_ty = b.ty(Ty::Name("CounterStore".into()));
    let tail_ty = b.ty(Ty::Name("r".into()));
    let open_svc = b.open_row(vec![svc_ty], tail_ty);
    let read_open_inner = b.effect_arrow(unit, Some(open_svc), None, int);
    let read_open_ty = b.ty(Ty::Forall {
        vars: vec!["r".into()],
        body: read_open_inner,
    });
    let read_open_sig = b.decl(Decl::Signature {
        name: "read_open".into(),
        ty: read_open_ty,
    });
    let open_wild = b.pat(Pat::Wildcard);
    let get_fn = b.expr(Expr::Name("CounterStore.get".into()));
    let u_val = b.expr(Expr::Unit);
    let cur_state = b.expr(Expr::Apply {
        function: get_fn,
        arguments: vec![u_val],
    });
    let read_count_fn = b.expr(Expr::Name("read_count".into()));
    let read_open_body = b.expr(Expr::Apply {
        function: read_count_fn,
        arguments: vec![cur_state],
    });
    let read_open_let = b.decl(Decl::Let {
        name: "read_open".into(),
        params: vec![open_wild],
        ty: None,
        body: read_open_body,
        rec: false,
    });

    let err_ty = b.ty(Ty::Name("StoreError".into()));
    let err_row = b.row(vec![err_ty]);
    let fallible_ty = b.effect_arrow(unit, Some(svc_ty), Some(err_row), state_ty);
    let fallible_sig = b.decl(Decl::Signature {
        name: "fallible_step".into(),
        ty: fallible_ty,
    });
    let step_wild = b.pat(Pat::Wildcard);
    let get_fn2 = b.expr(Expr::Name("CounterStore.get".into()));
    let u_val2 = b.expr(Expr::Unit);
    let cur2 = b.expr(Expr::Apply {
        function: get_fn2,
        arguments: vec![u_val2],
    });
    let bump_fn = b.expr(Expr::Name("bump_state".into()));
    let ten = b.expr(Expr::Number(10.0));
    let updated = b.expr(Expr::Apply {
        function: bump_fn,
        arguments: vec![cur2, ten],
    });
    let fallible_let = b.decl(Decl::Let {
        name: "fallible_step".into(),
        params: vec![step_wild],
        ty: None,
        body: updated,
        rec: false,
    });

    vec![
        bump_sig,
        bump_let,
        read_open_sig,
        read_open_let,
        fallible_sig,
        fallible_let,
    ]
}

fn build_keep_thunk(b: &mut Builder, unit: u32, int: u32) -> Vec<u32> {
    let cap_ty = b.ty(Ty::Name("c".into()));
    let thunk_ty = b.arrow(unit, int);
    let captured_thunk = b.captured(thunk_ty, cap_ty);
    let keep_arrow = b.arrow(captured_thunk, captured_thunk);
    let keep_ty = b.ty(Ty::Forall {
        vars: vec!["c".into()],
        body: keep_arrow,
    });
    let keep_sig = b.decl(Decl::Signature {
        name: "keep_thunk".into(),
        ty: keep_ty,
    });
    let thunk_pat = b.pat(Pat::Var("f".into()));
    let thunk_expr = b.expr(Expr::Name("f".into()));
    let keep_let = b.decl(Decl::Let {
        name: "keep_thunk".into(),
        params: vec![thunk_pat],
        ty: None,
        body: thunk_expr,
        rec: false,
    });
    vec![keep_sig, keep_let]
}

fn build_run_demo(b: &mut Builder, int: u32) -> Vec<u32> {
    let run_ty = b.arrow(int, int);
    let run_sig = b.decl(Decl::Signature {
        name: "run_demo".into(),
        ty: run_ty,
    });
    let count_pat = b.pat(Pat::Var("n".into()));
    let count_expr = b.expr(Expr::Name("n".into()));
    let lbl = b.expr(Expr::Text("ok".into()));
    let init_rec = b.expr(Expr::Record(vec![
        field("count", count_expr),
        field("label", lbl),
    ]));
    let let_init = b.decl(Decl::Let {
        name: "initial".into(),
        params: vec![],
        ty: None,
        body: init_rec,
        rec: false,
    });
    let get_wild = b.pat(Pat::Wildcard);
    let init_expr = b.expr(Expr::Name("initial".into()));
    let get_lam = b.expr(Expr::Lambda {
        params: vec![get_wild],
        body: init_expr,
    });
    let set_wild = b.pat(Pat::Wildcard);
    let u_body = b.expr(Expr::Unit);
    let set_lam = b.expr(Expr::Lambda {
        params: vec![set_wild],
        body: u_body,
    });
    let impl_rec = b.expr(Expr::Record(vec![
        field("get", get_lam),
        field("set", set_lam),
    ]));
    let tag = b.expr(Expr::Name("CounterStore".into()));
    let layer_succeed = b.expr(Expr::Name("Layer.succeed".into()));
    let layer_expr = b.expr(Expr::Apply {
        function: layer_succeed,
        arguments: vec![tag, impl_rec],
    });
    let let_layer = b.decl(Decl::Let {
        name: "layer".into(),
        params: vec![],
        ty: None,
        body: layer_expr,
        rec: false,
    });
    let read_open_fn = b.expr(Expr::Name("read_open".into()));
    let u_arg = b.expr(Expr::Unit);
    let read_open_call = b.expr(Expr::Apply {
        function: read_open_fn,
        arguments: vec![u_arg],
    });
    let let_cur = b.decl(Decl::Let {
        name: "cur".into(),
        params: vec![],
        ty: None,
        body: read_open_call,
        rec: false,
    });
    let cur_expr = b.expr(Expr::Name("cur".into()));
    let prov_body = b.expr(Expr::Block {
        statements: vec![let_cur],
        result: cur_expr,
    });
    let layer_ref = b.expr(Expr::Name("layer".into()));
    let provided = b.provide(vec![layer_ref], prov_body);
    let run_body = b.expr(Expr::Block {
        statements: vec![let_init, let_layer],
        result: provided,
    });
    let run_let = b.decl(Decl::Let {
        name: "run_demo".into(),
        params: vec![count_pat],
        ty: None,
        body: run_body,
        rec: false,
    });
    vec![run_sig, run_let]
}

struct MiniHost {
    files: BTreeMap<PathBuf, String>,
    plugin: Arc<dyn Expander>,
}

impl Host for MiniHost {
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
        if package == "ministore" {
            Ok(Arc::clone(&self.plugin))
        } else {
            Err(format!("no plugin {package}"))
        }
    }
}

#[test]
fn v07_ast_constructs_round_trip_through_parser_and_typechecker() {
    let app_toml = "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[dependencies]\nministore = { path = \"../ministore\" }\n";
    let lib_toml = "schema-version = 1\n[package]\nname = \"ministore\"\nversion = \"0.1.0\"\nplugin = \"ministore.wasm\"\n[project]\nkind = \"lib\"\n";
    let main_fl = concat!(
        "module App.Main exposing (main, result_val)\n\n",
        "import MiniStore exposing (plugin ministore)\n\n",
        "ministore {}\n\n",
        "result_val : Int\n",
        "let result_val = run_demo 42\n\n",
        "main : Unit -> Unit\n",
        "let main () = ()\n",
    );
    let host = MiniHost {
        files: BTreeMap::from([
            (PathBuf::from("/p/flick.toml"), app_toml.to_owned()),
            (PathBuf::from("/p/src/App/Main.fl"), main_fl.to_owned()),
            (PathBuf::from("/ministore/flick.toml"), lib_toml.to_owned()),
            (
                PathBuf::from("/ministore/src/MiniStore.fl"),
                "module MiniStore exposing ()\n".to_owned(),
            ),
        ]),
        plugin: Arc::new(Native::new("ministore", MiniStore)),
    };
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, Path::new("/p"), None)
        .expect("discover")
        .expect("project");
    let (diags, compilation) = project::compile(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    );
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    assert!(
        compilation.modules.iter().any(|m| m.name == "App.Main"),
        "App.Main compiled cleanly"
    );
}
