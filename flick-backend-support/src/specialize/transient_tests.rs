//! Unit tests for specialized transient-session materialization and marker
//! preservation across [`super::specialize`] (`#2563`).

use std::collections::BTreeMap;

use flick_ir::{
    Adapter, Binding, Exports, Expr, ExprKind, FileId, Foreign, ForeignMode, Initialization,
    IrType, Item, ItemKind, Lit, Module, Param, Pat, Program, Span, Stage, TypeRef,
    VERSION as IR_VERSION,
};

use crate::layout::PrimitiveTable;
use crate::opt::transient::{
    CollectionKind, SessionMarker, SessionOp, TransientCaps, materialize_module,
};

use super::transient::materialize_specialized_transients;
use super::{SpecExpr, SpecExprKind, SpecStmt, SpecializeConfig, specialize};

fn s() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: Vec::new(),
    })
}

fn map_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "HashMap".into(),
        name: "HashMap".into(),
        args: vec![int_ty(), int_ty()],
    })
}

fn fun_ty(params: &[TypeRef], ret: TypeRef) -> TypeRef {
    params.iter().rev().fold(ret, |acc, p| {
        TypeRef::new(IrType::Fun {
            param: p.clone(),
            stage: Stage::Pure,
            result: acc,
        })
    })
}

fn foreign_item(name: &str, from: &str, bind: &str, arity: usize, ty: TypeRef) -> Item {
    Item {
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: from.into(),
                name: bind.into(),
            },
            stages: vec![false; arity],
            dicts: 0,
            arity,
            adapter: Adapter::default(),
            catch: None,
            type_params: Vec::new(),
            ty: Some(ty),
        }),
        span: s(),
    }
}

fn collect_spec_markers(e: &SpecExpr, out: &mut Vec<SessionMarker>) {
    match &e.kind {
        SpecExprKind::CallForeign { module, name, .. } => {
            if let Some(m) = SessionMarker::parse(module, name) {
                out.push(m);
            }
        }
        SpecExprKind::App { func, arg, .. } => {
            collect_spec_markers(func, out);
            collect_spec_markers(arg, out);
        }
        SpecExprKind::Block(stmts, res) => {
            for st in stmts {
                match st {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => collect_spec_markers(value, out),
                }
            }
            collect_spec_markers(res, out);
        }
        SpecExprKind::Lambda { body, .. }
        | SpecExprKind::Each { body, .. }
        | SpecExprKind::Box { expr: body, .. }
        | SpecExprKind::Unbox { expr: body, .. } => {
            collect_spec_markers(body, out);
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "IR fixture builder for transient tests"
)]
fn sample_hm_program() -> Program {
    let i = int_ty();
    let m = map_ty();
    let ins_ty = fun_ty(&[i.clone(), i.clone(), m.clone()], m.clone());
    let hm_mod = Module {
        name: "HashMap".into(),
        items: vec![
            foreign_item("empty", "flick:rt", "hashMapEmpty", 0, m.clone()),
            foreign_item("insert", "flick:rt", "hashMapInsert", 3, ins_ty.clone()),
        ],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };

    let ins = |k: i32, v: i32, target: Expr| {
        Expr::with_ty(
            ExprKind::App {
                func: Box::new(Expr::new(
                    ExprKind::App {
                        func: Box::new(Expr::new(
                            ExprKind::App {
                                func: Box::new(Expr::with_ty(
                                    ExprKind::Global {
                                        module: "HashMap".into(),
                                        name: "insert".into(),
                                        type_args: Vec::new(),
                                    },
                                    s(),
                                    Some(ins_ty.clone()),
                                )),
                                arg: Box::new(Expr::with_ty(
                                    ExprKind::Lit(Lit::Int(k)),
                                    s(),
                                    Some(i.clone()),
                                )),
                                stage: Stage::Pure,
                                arg_first: false,
                            },
                            s(),
                        )),
                        arg: Box::new(Expr::with_ty(
                            ExprKind::Lit(Lit::Int(v)),
                            s(),
                            Some(i.clone()),
                        )),
                        stage: Stage::Pure,
                        arg_first: false,
                    },
                    s(),
                )),
                arg: Box::new(target),
                stage: Stage::Pure,
                arg_first: false,
            },
            s(),
            Some(m.clone()),
        )
    };
    let empty_hm = Expr::with_ty(
        ExprKind::Global {
            module: "HashMap".into(),
            name: "empty".into(),
            type_args: Vec::new(),
        },
        s(),
        Some(m.clone()),
    );
    let build_fn = Expr::with_ty(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Bind("x".into()),
                stage: Stage::Pure,
                ty: Some(i.clone()),
                binder_types: vec![("x".into(), i.clone())],
            }],
            body: Box::new(ins(2, 20, ins(1, 10, empty_hm))),
        },
        s(),
        Some(fun_ty(&[i], m)),
    );
    let app_mod = Module {
        name: "App".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "build".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: build_fn.ty.clone(),
                inline: None,
                optimize: None,
                body: build_fn,
            },
            span: s(),
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    Program {
        ir_version: IR_VERSION.into(),
        compiler: "0.5.0".into(),
        files: vec!["app.fl".into()],
        modules: vec![hm_mod, app_mod],
        lang: Vec::new(),
    }
}

#[test]
fn pre_materialized_markers_survive_specialization() {
    let mut prog = sample_hm_program();
    let lang = crate::Known::of(&prog.lang);
    let mut fresh = 0usize;
    let res = materialize_module(
        &mut prog.modules[1],
        &[],
        &lang,
        TransientCaps::ALL_NATIVE,
        &mut fresh,
    );
    assert!(res.changed);
    assert_eq!(res.stats.pipeline_sessions, 1);

    let spec = specialize(
        &prog,
        &[("App".into(), "build".into())],
        &PrimitiveTable::target_64(),
        &SpecializeConfig::default(),
    )
    .expect("specialize pre-materialized markers");
    let root = &spec.roots[&("App".into(), "build".into())];
    let mut markers = Vec::new();
    collect_spec_markers(&spec.definitions[root].body, &mut markers);
    assert_eq!(
        markers,
        vec![
            SessionMarker::begin(CollectionKind::HashMap),
            SessionMarker {
                collection: CollectionKind::HashMap,
                op: SessionOp::InsertMut,
            },
            SessionMarker {
                collection: CollectionKind::HashMap,
                op: SessionOp::InsertMut,
            },
            SessionMarker::freeze(CollectionKind::HashMap),
        ]
    );
}

#[test]
fn post_specialization_transient_pass_materializes_pipeline() {
    let prog = sample_hm_program();
    let mut spec = specialize(
        &prog,
        &[("App".into(), "build".into())],
        &PrimitiveTable::target_64(),
        &SpecializeConfig::default(),
    )
    .expect("specialize");
    let stats =
        materialize_specialized_transients(&mut spec, &prog.lang, TransientCaps::ALL_NATIVE);
    assert_eq!(stats.pipeline_sessions, 1);

    let root = &spec.roots[&("App".into(), "build".into())];
    let mut markers = Vec::new();
    collect_spec_markers(&spec.definitions[root].body, &mut markers);
    assert_eq!(
        markers,
        vec![
            SessionMarker::begin(CollectionKind::HashMap),
            SessionMarker {
                collection: CollectionKind::HashMap,
                op: SessionOp::InsertMut,
            },
            SessionMarker {
                collection: CollectionKind::HashMap,
                op: SessionOp::InsertMut,
            },
            SessionMarker::freeze(CollectionKind::HashMap),
        ]
    );
}
