use std::collections::{BTreeMap, HashMap, HashSet};

use flick_backend_support::{EffectBridge, Known};
use flick_ir::{
    Adapter, Binding, Exports, Expr, ExprKind, FileId, Foreign, ForeignMode, Initialization, Item,
    ItemKind, Lit, Module, Param, Pat, Span, Stage,
};

use crate::codegen::{Labels, Options, Worker, collect_adapter_stubs, js};

fn span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn expr(kind: ExprKind) -> Expr {
    Expr {
        kind,
        ty: None,
        span: span(),
    }
}

fn foreign_node_of() -> Item {
    Item {
        span: span(),
        kind: ItemKind::Foreign(Foreign {
            name: "node_of".to_owned(),
            source_name: None,
            binding: Binding::Module {
                from: "flick:PubSub".to_owned(),
                name: "flickUnbounded".to_owned(),
            },
            mode: ForeignMode::Pure,
            arity: 1,
            dicts: 0,
            stages: vec![false],
            catch: None,
            adapter: Adapter::default(),
            type_params: Vec::new(),
            ty: None,
        }),
    }
}

fn fs_module() -> Module {
    Module {
        builtin: false,
        name: "FileSystem".to_owned(),
        package: None,
        types: Vec::new(),
        records: BTreeMap::new(),
        preambles: Vec::new(),
        items: vec![
            Item {
                span: span(),
                kind: ItemKind::Service {
                    name: "FileSystem".to_owned(),
                    key: "FileSystem.FileSystem".to_owned(),
                },
            },
            foreign_node_of(),
            Item {
                span: span(),
                kind: ItemKind::Value {
                    name: "node".to_owned(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    inline: None,
                    optimize: None,
                    body: expr(ExprKind::App {
                        func: Box::new(expr(ExprKind::Global {
                            module: "FileSystem".to_owned(),
                            name: "node_of".to_owned(),
                            type_args: Vec::new(),
                        })),
                        arg: Box::new(expr(ExprKind::ServiceTag(
                            "FileSystem.FileSystem".to_owned(),
                        ))),
                        arg_first: false,
                        stage: Stage::Pure,
                    }),
                    ty: None,
                },
            },
        ],
        exports: Exports::default(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
    }
}

fn migrate_module() -> Module {
    Module {
        builtin: false,
        name: "Database.Migrate".to_owned(),
        package: None,
        types: Vec::new(),
        records: BTreeMap::new(),
        preambles: Vec::new(),
        items: vec![
            Item {
                span: span(),
                kind: ItemKind::Value {
                    name: "statement".to_owned(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    inline: None,
                    optimize: None,
                    body: expr(ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Bind("text".to_owned()),
                            ty: None,
                            stage: Stage::Pure,
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(expr(ExprKind::App {
                            func: Box::new(expr(ExprKind::Global {
                                module: "FileSystem".to_owned(),
                                name: "node_of".to_owned(),
                                type_args: Vec::new(),
                            })),
                            arg: Box::new(expr(ExprKind::Local("text".to_owned()))),
                            arg_first: false,
                            stage: Stage::Pure,
                        })),
                    }),
                    ty: None,
                },
            },
            Item {
                span: span(),
                kind: ItemKind::Value {
                    name: "lock".to_owned(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    inline: None,
                    optimize: None,
                    body: expr(ExprKind::App {
                        func: Box::new(expr(ExprKind::Global {
                            module: "Database.Migrate".to_owned(),
                            name: "statement".to_owned(),
                            type_args: Vec::new(),
                        })),
                        arg: Box::new(expr(ExprKind::Lit(Lit::String("select 1".to_owned())))),
                        arg_first: false,
                        stage: Stage::Pure,
                    }),
                    ty: None,
                },
            },
        ],
        exports: Exports::default(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
    }
}

fn options_for<'a>(
    builtins: &'a [&'a str],
    packages: &'a BTreeMap<String, String>,
    workers: &'a HashMap<(String, String), Worker>,
    direct: &'a HashSet<(String, String, String)>,
    lang: &'a Known<'a>,
    effect_bridge: EffectBridge,
    adapter_stubs: Option<&'a HashMap<(String, String), String>>,
) -> Options<'a> {
    Options {
        builtins,
        paths: None,
        packages,
        resolved: &[],
        typescript: None,
        release: false,
        workers,
        direct,
        labels: Labels::None,
        rt: true,
        effect_bridge,
        lang,
        adapter_stubs,
        types: None,
        sync_foreigns: None,
    }
}

#[test]
fn adapter_only_top_level_initializer_does_not_execute_at_load_time() {
    let module = fs_module();
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let lang = Known::of(&[]);
    let builtins = ["FileSystem"];
    let opts = options_for(
        &builtins,
        &packages,
        &workers,
        &direct,
        &lang,
        EffectBridge::Absent,
        None,
    );
    let out = js(&module, &opts);
    assert!(
        !out.code.contains("node_of($s_FileSystem)"),
        "top-level `node` must not call `node_of` at module load time:\n{}",
        out.code
    );
    assert!(
        out.code
            .contains("export const node = /*#__PURE__*/ (() =>"),
        "stub must stay tree-shakeable with /*#__PURE__*/:\n{}",
        out.code
    );
    assert!(
        out.code.contains("@flick-lang/effect-ts"),
        "stub must preserve adapter diagnostic:\n{}",
        out.code
    );
}

#[test]
fn cross_module_builtin_initializer_defers_when_reaching_adapter_stub() {
    let modules = vec![fs_module(), migrate_module()];
    let stubs = collect_adapter_stubs(&modules, &[], true, EffectBridge::Absent);
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let lang = Known::of(&[]);
    let builtins = ["FileSystem", "Database.Migrate"];
    let opts = options_for(
        &builtins,
        &packages,
        &workers,
        &direct,
        &lang,
        EffectBridge::Absent,
        Some(&stubs),
    );
    let out = js(&modules[1], &opts);
    assert!(
        !out.code.contains("statement(\"select 1\")"),
        "cross-module top-level initializer must not run at module load time:\n{}",
        out.code
    );
    assert!(
        out.code.contains("export const statement = (text) =>"),
        "lambda function definition stays a normal function:\n{}",
        out.code
    );
    assert!(
        out.code
            .contains("export const lock = /*#__PURE__*/ (() =>"),
        "cross-module top-level value becomes a pure lazy stub:\n{}",
        out.code
    );
}

#[test]
fn top_level_initializer_stays_eager_when_effect_adapter_is_available() {
    let module = fs_module();
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let lang = Known::of(&[]);
    let builtins = ["FileSystem"];
    let opts = options_for(
        &builtins,
        &packages,
        &workers,
        &direct,
        &lang,
        EffectBridge::Available,
        None,
    );
    let out = js(&module, &opts);
    assert!(
        out.code
            .contains("export const node = /*#__PURE__*/ node_of($s_FileSystem);"),
        "with adapter available, `node` must initialize normally:\n{}",
        out.code
    );
}
